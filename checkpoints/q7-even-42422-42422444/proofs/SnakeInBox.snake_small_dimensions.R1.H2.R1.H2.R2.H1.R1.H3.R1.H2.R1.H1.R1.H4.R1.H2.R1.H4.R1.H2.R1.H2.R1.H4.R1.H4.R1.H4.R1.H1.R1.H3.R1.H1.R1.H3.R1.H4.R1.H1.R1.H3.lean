import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s23399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080980466318344216) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 9150639012831959007304) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342678) (lf 5682263784414951669772) (lf 135254360342678) (lf 135254360342678)) (lf 3375413)) (node (node (lf 614411) (lf 131949851967516) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 1130507969201946632) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108016365720846502) (lf 6494019607249497178132) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547)) (node (node (lf 118209782145171) (lf 136353669906516) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 137999044771866) (lf 13624713411) (lf 13624713411)) (node (lf 7584210993) (lf 91266445000742) (lf 7584210993) (lf 7584210993)) (lf 16644137080)) (node (node (lf 810742502000967812) (lf 1080962875072053300) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 134703328591940) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1941693) (lf 126452897923174))) (node (node (node (lf 1335431) (lf 12214255644) (lf 1335431) (lf 1335431)) (node (lf 1369121227842879504) (lf 8855401042256591503444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 137453652033738) (lf 6272568601973985820684) (lf 137453652033738) (lf 137453652033738)) (lf 3277119)) (node (node (lf 385041) (lf 112162266251316) (lf 385041) (lf 385041)) (node (lf 66524279119897) (lf 1103472078054785036) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282196222757368004680) (lf 693636812966674454) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 102263909990424)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1130500274633703462) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007219) (lf 8781505964177399201848) (lf 2007219) (lf 2007219)) (lf 1035926879670681652)) (node (node (lf 1035927981531652230) (lf 9150548930943806783542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695947) (lf 134706147213416) (lf 1695947) (lf 1695947)) (lf 3178761) (lf 136347495137304))) (node (node (node (lf 9463472261) (lf 954857684640038940) (lf 9463472261) (lf 9463472261)) (node (lf 12148170915) (lf 1053959969005453398) (lf 12148170915) (lf 12148170915)) (node (lf 15772459235) (lf 7010528436916257636364) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 1130496974890811412) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906726061) (lf 909809594007109654) (lf 15906726061) (lf 15906726061)) (lf 116557292929052)) (node (node (lf 156132597514252) (lf 8633913990591875072044) (lf 156132597514252) (lf 156132597514252)) (node (lf 98531217821732469624815622) (lf 138000118366250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023543) (lf 6980091974) (lf 2023543) (lf 2023543)) (lf 1035930177937129530)) (node (node (lf 8633859947400709554314) (lf 954865384040333370) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 6124994647185017716744) (lf 14698586323) (lf 14698586323)) (lf 3162391) (lf 1032216))) (node (node (node (lf 1122439) (lf 1080976068271767580) (lf 1122439) (lf 1122439)) (node (lf 103916265447573) (lf 9150639029324633423974) (lf 103916265447573) (lf 103916265447573)) (node (lf 130307497435301) (lf 76971720097804) (lf 130307497435301) (lf 130307497435301)) (lf 3391845)) (node (node (lf 46732801187861) (lf 119860189937736) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 1130504671606538262) (lf 12819292335) (lf 12819292335)) (node (lf 110621361578709332299202606) (lf 84669375381530) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13422878792)) (node (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 138000521297968) (lf 13490487432) (lf 13490487432)) (lf 1117028512710705334) (lf 1080980468130512980)) (node (node (lf 97318390243469) (lf 8486421118188385828936) (lf 97318390243469) (lf 97318390243469)) (node (lf 134154714497220) (lf 828737102924939272) (lf 134154714497220) (lf 134154714497220)) (lf 3211559) (lf 1080966172666970136)))) (node (node (node (node (lf 548875) (lf 1117010363385823256) (lf 548875) (lf 548875)) (node (lf 11879702699) (lf 1117002667207360584) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 6493920523659648335884) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 1663115) (lf 102266124582956) (lf 1663115) (lf 1663115)) (node (lf 135802505322663) (lf 137997836664840) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108016365720846502) (lf 7453313349478921994260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 117659959222406) (lf 131955757547606) (lf 117659959222406) (lf 117659959222406)) (node (lf 1017928978064244931) (lf 1130494776941264932) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 132507124990128) (lf 7010591503803715354666) (lf 132507124990128) (lf 132507124990128)) (lf 837764092583575559)) (node (node (lf 8412526040113556504708) (lf 9150422830154240180278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 16845094982) (lf 13758980237) (lf 13758980237)) (lf 8523604031) (lf 1117024658043895920))) (node (node (node (lf 1597579) (lf 14227767324) (lf 1597579) (lf 1597579)) (node (lf 1369155862660497424) (lf 9150611997831264501844) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909938767) (lf 675616915825278988) (lf 52232909938767) (lf 52232909938767)) (lf 3178821)) (node (node (lf 81605370723245044590002182) (lf 125356405981236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 1130500272888872972) (lf 16711622839) (lf 16711622839)) (node (lf 1630363545429098570) (lf 747680007421476886) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116557561364504)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907571875973) (lf 134701315047462) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 101161378709560) (lf 2023603) (lf 2023603)) (lf 900819990092513334)) (node (node (lf 32438747488291) (lf 9150611981338590085174) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695945) (lf 6051162634893771505672) (lf 1695945) (lf 1695945)) (lf 3178765) (lf 12214255640))) (node (node (node (lf 10000375941) (lf 1026919677798285340) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 8634112174264247173210) (lf 12282388627) (lf 12282388627)) (node (lf 15504007363) (lf 6789194529629104635916) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 1130507970007253012) (lf 12685107373) (lf 12685107373)) (node (lf 15906676941) (lf 6493992588950267789338) (lf 15906676941) (lf 15906676941)) (lf 128652189450268)) (node (node (lf 4228112411) (lf 9150485875051465343020) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 134701583761450) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147447) (lf 130849266532440) (lf 8121147447) (lf 8121147447)) (lf 1116994971498381370)) (node (node (lf 1417261) (lf 8486484160886587736122) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 675614717875765256) (lf 14430134467) (lf 14430134467)) (lf 3293463) (lf 963864884028997656))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344220) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002857884217955877012) (lf 1080992561886003306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074083391570215076) (lf 6124994653782087483412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408231)) (node (node (lf 98966046916740) (lf 136352864600136) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 137998776336406) (lf 1564861) (lf 1564861)) (node (lf 132507192058063) (lf 792723701350400036) (lf 132507192058063) (lf 132507192058063)) (lf 14630871130)) (node (node (lf 12013887651) (lf 9150422829054728552500) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 134702523285560) (lf 58829979639883) (lf 58829979639883)) (lf 13872496543862660726840) (lf 1053959969877868630)) (node (node (lf 8707709976289488486564) (lf 954873080621727816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 882780298453483528) (lf 1761367) (lf 1761367)) (lf 3326247) (lf 1026930672914726936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352782102552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 9150548943038434689100) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 666609715362562060) (lf 48933972287513) (lf 48933972287513)) (lf 3277113)) (node (node (lf 81000833945388945089052676) (lf 125355869110316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925142) (lf 137997836861448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642343) (lf 855765298966937620) (lf 66528037642343) (lf 66528037642343)) (lf 3187075)) (node (node (lf 31337759301641) (lf 126458467762266) (lf 31337759301641) (lf 31337759301641)) (node (lf 55531042054213) (lf 1130504672546062372) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 882798992432857130) (lf 811091) (lf 811091)) (lf 94567329153068)) (node (node (lf 10847144907794593103878) (lf 9150503894947532996662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 138002266046538) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 991345) (lf 136348502573176))) (node (node (node (lf 7158066364012550996100) (lf 15435874332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686381) (lf 9150666041026793046100) (lf 16174686381) (lf 16174686381)) (node (lf 12913148743045081579550) (lf 6272586616372495335436) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629418) (lf 137998105100300) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129207851638955) (lf 7453250300183650320406) (lf 129207851638955) (lf 129207851638955)) (lf 131950455947288)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (node (lf 7822338331541218279556) (lf 134701315325990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859795) (lf 107759119417412) (lf 1859795) (lf 1859795)) (lf 1116992772475125814)) (node (node (lf 102816082665643) (lf 9150666024534118629430) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974477) (lf 630578719320277000) (lf 1974477) (lf 1974477)) (lf 3293453) (lf 14227767320))) (node (node (node (lf 13221666949) (lf 1035927976698888220) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 8855491117547673960538) (lf 31339638464533) (lf 31339638464533)) (node (lf 8634112179769926238370) (lf 7453313345080875483148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 137998642118676) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 747682207518474266) (lf 1957999) (lf 1957999)) (lf 9329164316)) (node (node (lf 6375858207) (lf 9150548925446248644652) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1130507971886301232) (lf 48933166964745) (lf 48933166964745)) (lf 7986798647) (lf 963880280480464968)) (node (node (lf 26941055082509) (lf 8634112156672061128762) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 6272640657369000624136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195163) (lf 1080962874132037656))) (node (node (node (lf 9195012228) (lf 1117010363385823260) (lf 9195012228) (lf 9195012228)) (node (lf 34638441930775) (lf 1130484879457419272) (lf 34638441930775) (lf 34638441930775)) (node (lf 61029942616103) (lf 675621314945531924) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 116560313360516) (lf 119860458373196) (lf 116560313360516) (lf 116560313360516)) (node (lf 12685090993) (lf 1130494776270176282) (lf 12685090993) (lf 12685090993)) (node (lf 1080995317913796814) (lf 90166933372964) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15435874315)) (node (node (lf 55528894341157) (lf 9150503893848021368884) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 1130514569895690302) (lf 129207314784459) (lf 129207314784459)) (lf 16712106168) (lf 1053962168901124186)) (node (node (lf 8707709976289488437388) (lf 8486484168583169130568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 74773099495432) (lf 52232641372183) (lf 52232641372183)) (lf 3309867) (lf 109959619084312)))) (node (node (node (node (lf 1335429) (lf 131949851967512) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 1053954471447314508) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 666609717644263436) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 112159649513604) (lf 136350985551916) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515577) (lf 1103463281961631756) (lf 1515577) (lf 1515577)) (node (lf 62129454227529) (lf 81370840498196) (lf 62129454227529) (lf 62129454227529)) (lf 9328361496)) (node (node (lf 48929945329673) (lf 14630764634) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853827) (lf 137999715860516) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023669) (lf 8781478938181588418608) (lf 2023669) (lf 2023669)) (lf 954862086377865268)) (node (node (lf 127005875364007) (lf 9150539923744552026166) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 16442523736) (lf 7449731147) (lf 7449731147)) (lf 3227907) (lf 109955994845208))) (node (node (node (lf 2483101701) (lf 1032220) (lf 2483101701) (lf 2483101701)) (node (lf 3959857203) (lf 981902374967394390) (lf 3959857203) (lf 3959857203)) (node (lf 7181475939) (lf 6789140486433576091660) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1130485979774369812) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224444022773874507946) (lf 8781478923887937257494) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98965375057948)) (node (node (lf 981886983751221386) (lf 9150395803058917769260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412670172896167501956) (lf 1130500274902138922) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040053) (lf 111056580591686) (lf 2040053) (lf 2040053)) (lf 963872583899070522)) (node (node (lf 102816082649251) (lf 8486421110491804434490) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 666607517547266056) (lf 5839167571) (lf 5839167571)) (lf 3260687) (lf 15435874328))) (node (node (node (lf 73735) (lf 1116994970222805020) (lf 73735) (lf 73735)) (node (lf 1387139475112755220) (lf 8855473108646722584676) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1603338648727339044) (lf 8781478918390379118604) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277151)) (node (node (lf 1220629) (lf 12483280954) (lf 1220629) (lf 1220629)) (node (lf 11732696719070564040734) (lf 1130493676490096662) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69826572574823) (lf 882790195266093082) (lf 69826572574823) (lf 69826572574823)) (lf 12214919222)) (node (node (lf 2886000675) (lf 9150638997438796218412) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1130514568956166192) (lf 57729259970569) (lf 57729259970569)) (lf 16712130743) (lf 1117004867103031372)) (node (node (lf 97318390292621) (lf 9150666026733141884986) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 747672311913824264) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3490077) (lf 963870381587218456))) (node (node (node (lf 13422895236) (lf 1117019159478976540) (lf 13422895236) (lf 13422895236)) (node (lf 93696104703966975552176150) (lf 1130494775062216712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 13691240524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466222612656) (lf 1130507970409906202) (lf 104466222612656) (lf 104466222612656)) (node (lf 1076488969238724782) (lf 765703203097755686) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 16107233392)) (node (node (lf 125906229436579) (lf 9150539922645040398388) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058123378647646346) (lf 1130534361105285182) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056429) (lf 119856096591962)) (node (node (lf 4228259887) (lf 9150611991234194735176) (lf 4228259887) (lf 4228259887)) (node (lf 16510542034) (lf 74773770731528) (lf 16510542034) (lf 16510542034)) (lf 3211569) (lf 1117004865827602456))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179096) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1053952272424058952) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 6051198665889813790732) (lf 48934106603593) (lf 48934106603593)) (lf 3391797)) (node (node (lf 1155211) (lf 136347898544156) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 1103489669972656136) (lf 101717107859607) (lf 101717107859607)) (node (lf 130857387704486) (lf 6789167512429386874900) (lf 130857387704486) (lf 130857387704486)) (lf 3252619)) (node (node (lf 100065692762246) (lf 14228111444) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161584323) (lf 137999044821018) (lf 14161584323) (lf 14161584323)) (node (lf 16175194349) (lf 91266445148198) (lf 16175194349) (lf 16175194349)) (lf 1106046)) (node (node (lf 1026919682631049378) (lf 1116991672091082804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 182524098150412) (lf 1130534361507938372) (lf 182524098150412) (lf 182524098150412)) (lf 137455329968316) (lf 126452293746699))) (node (node (node (lf 1597575) (lf 12482723868) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497452) (lf 9150548947436481200212) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 137453652033690) (lf 6493929530858903093260) (lf 137453652033690) (lf 137453652033690)) (lf 3309887)) (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (node (lf 1405154423445291032) (lf 1130493675819008012) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 13282196226605860028488) (lf 6272631657866327261206) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 109960223064088)) (node (node (lf 50029725442067) (lf 15301853284) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840344261) (lf 1130504672680280102) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056439) (lf 882806689014251576) (lf 2056439) (lf 2056439)) (lf 1080962875944468532)) (node (node (lf 8486322024707295297670) (lf 963870384271835190) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1958095) (lf 138004682096744) (lf 1958095) (lf 1958095)) (lf 3227913) (lf 8455946264))) (node (node (node (lf 10000343173) (lf 1116987273641295900) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 9150666042126304673878) (lf 12148170899) (lf 12148170899)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1130500273425743892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175177957) (lf 82470352125974) (lf 16175177957) (lf 16175177957)) (lf 116557561364508)) (node (node (lf 1279038238836817932) (lf 837764097147093036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821735768226848774) (lf 1130514568553513002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523817079) (lf 130849266532422) (lf 8523817079) (lf 8523817079)) (lf 1035930178205564986)) (node (node (lf 8633913991695816810634) (lf 8043744288718243676218) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 6789077433839769534472) (lf 14295916739) (lf 14295916739)) (lf 3211543) (lf 810742494416699416))) (node (node (node (lf 1237127) (lf 1117004865827602460) (lf 1237127) (lf 1237127)) (node (lf 101716973625493) (lf 9150666050922397696102) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099008066820260036) (lf 76972122898444) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457381)) (node (node (lf 83418980732527781374738436) (lf 125357748158536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015844192430) (lf 1130507970141470742) (lf 105015844192430) (lf 105015844192430)) (node (lf 132507192090855) (lf 765702102512386084) (lf 132507192090855) (lf 132507192090855)) (lf 13691347020)) (node (node (lf 11476983971) (lf 8855256909476329340980) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130534360165761072) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 1117009265149542484)) (node (node (lf 130304007577765) (lf 9150503904843137646664) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 828737104132898824) (lf 134154714497172) (lf 134154714497172)) (lf 3227943) (lf 918844280247222296)))) (node (node (node (node (lf 286739) (lf 117656200593432) (lf 286739) (lf 286739)) (node (lf 11879702695) (lf 8855392030659290234956) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 6789068428839538032652) (lf 48934106505241) (lf 48934106505241)) (lf 3522869)) (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 1130514566271811592) (lf 135801968320663) (lf 135801968320663)) (node (lf 62129454243941) (lf 828743701202665492) (lf 62129454243941) (lf 62129454243941)) (lf 3473785)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1130496975964553252) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 828755796904312874) (lf 974947) (lf 974947)) (lf 1035922481624170540)) (node (node (lf 1026919682631049348) (lf 7896107283534492270646) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 112713566560397) (lf 16442523718) (lf 112713566560397) (lf 112713566560397)) (lf 69826438225983) (lf 1117024658312331376))) (node (node (node (lf 1335443) (lf 14362001436) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 1026937271729553492) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451415) (lf 675616916899020812) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 1433739) (lf 126455917625396) (lf 1433739) (lf 1433739)) (node (lf 16711622837) (lf 1130504670935449612) (lf 16711622837) (lf 16711622837)) (node (lf 1630363545429098538) (lf 8781397859094644441110) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 117656804573208)) (node (node (lf 85231410240267290920763402) (lf 15436071014) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377247941) (lf 137999849930790) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056419) (lf 101162049798200) (lf 2056419) (lf 2056419)) (lf 954863185889493046)) (node (node (lf 90067113590792198824411146) (lf 9150620988537844842550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174932169) (lf 6272523563778688778248) (lf 16174932169) (lf 16174932169)) (lf 3195149) (lf 12482723864))) (node (node (node (lf 11074117765) (lf 1080962874132037660) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 8855473103149164445786) (lf 12550824099) (lf 12550824099)) (node (lf 15504007331) (lf 792710506137124876) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 14161191059) (lf 12214845494) (lf 14161191059) (lf 14161191059)) (node (lf 1548469) (lf 137998641971220) (lf 1548469) (lf 1548469)) (node (lf 15906676909) (lf 738675008263716890) (lf 15906676909) (lf 15906676909)) (lf 131950724382748)) (node (node (lf 6375596059) (lf 900814491930394668) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 138000118644778) (lf 57729259987013) (lf 57729259987013)) (lf 8523800663) (lf 102263642112058)) (node (node (lf 26941055131685) (lf 8634058113476532584506) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 693629114103578632) (lf 14430134419) (lf 14430134419)) (lf 3326231) (lf 1116987273641295896))) (node (node (node (lf 9740205138888510980100) (lf 1117009263874179100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857885867424645268) (lf 1117021358905032810) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1099008066820014244) (lf 6272568606372032331796) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309929)) (node (node (lf 116558232961156) (lf 13422805064) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819308721) (lf 137998776385558) (lf 12819308721) (lf 12819308721)) (node (lf 132507192058031) (lf 828752497295687716) (lf 132507192058031) (lf 132507192058031)) (lf 15301927012)) (node (node (lf 15235113123) (lf 9150485879449511854132) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130534360702631992) (lf 58829979607107) (lf 58829979607107)) (lf 16712122612) (lf 117656200593419)) (node (node (lf 8707655931444491223180) (lf 8855401035659521736776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 882780299661443080) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 1035937872303685656)))) (node (node (node (node (lf 1106053) (lf 1080992560946429976) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 963882478899740748) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 7453151215494289850380) (lf 66526426865689) (lf 66526426865689)) (lf 3359035)) (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 134699302060040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62129454243913) (lf 882786896731209748) (lf 62129454243913) (lf 62129454243913)) (lf 3219847)) (node (node (lf 48929945346057) (lf 128657491050586) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 1130507971080994852) (lf 55531042086981) (lf 55531042086981)) (node (lf 811059) (lf 93465468403754) (lf 811059) (lf 811059)) (lf 819754097556504628)) (node (node (lf 10847144912193109417990) (lf 918834387998048310) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 134703731245130) (lf 1695823) (lf 1695823)) (lf 3187075) (lf 136348771008632))) (node (node (node (lf 1089541) (lf 15704342556) (lf 1089541) (lf 1089541)) (node (lf 131953275027628) (lf 1080980467258097748) (lf 131953275027628) (lf 131953275027628)) (node (lf 12913288357382577569822) (lf 6493947545257412608012) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293511)) (node (node (lf 1695919) (lf 12080627764) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629402) (lf 1130514566540247052) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224444023324234498250) (lf 792716003695263766) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 131950724382744)) (node (node (lf 102264984453258) (lf 16107159664) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412634141899923931268) (lf 137999850209318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859763) (lf 909834883848290372) (lf 1859763) (lf 1859763)) (lf 100064887291958)) (node (node (lf 129204361732267) (lf 1080963974583681078) (lf 129204361732267) (lf 129204361732267)) (node (lf 1974473) (lf 5534689829625983565832) (lf 1974473) (lf 1974473)) (lf 3162383) (lf 14362001432))) (node (node (node (lf 13221798021) (lf 1080963973643681820) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112869924) (lf 1053962168028708954) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1876069) (lf 828739303156154380) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 137998642167828) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129856929895) (lf 6789167515727921758234) (lf 62129856929895) (lf 62129856929895)) (lf 11543863340)) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1130511270421233712) (lf 57729259986953) (lf 57729259986953)) (lf 7986667575) (lf 981894678989979720)) (node (node (lf 1351106279510458404) (lf 9150620990736868098106) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 747672309632122888) (lf 1744981) (lf 1744981)) (lf 3277083) (lf 1116991671687872536))) (node (node (node (lf 109960357789828) (lf 1080983764853276700) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 1130485978969063432) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 3457387)) (node (node (lf 1237015) (lf 125358016593996) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 1130496975293464602) (lf 1548473) (lf 1548473)) (node (lf 1080995317913796782) (lf 90166933520420) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15436177510)) (node (node (lf 10773132750418740527108) (lf 918833288486420532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 138001460740158) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056427) (lf 1117012563684425818)) (node (node (lf 1433647) (lf 9150566955237920948296) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 74773770584072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457325) (lf 963882476215304216)))) (node (node (node (node (lf 1597573) (lf 136347898544152) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 9150666036628746534988) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 8781316788803793485836) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491)) (node (node (lf 918828891447050372) (lf 11543756844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772813337) (lf 1130484879725854732) (lf 31339772813337) (lf 31339772813337)) (node (lf 66527500738633) (lf 6272586621870053474326) (lf 66527500738633) (lf 66527500738633)) (lf 1138712)) (node (node (lf 48932092846101) (lf 126459138850916) (lf 48932092846101) (lf 48932092846101)) (node (lf 125907571876035) (lf 134701181108260) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056437) (lf 96762929397808) (lf 2056437) (lf 2056437)) (lf 963869285632622644)) (node (node (lf 819750800901554310) (lf 954863185017077814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 16442523742) (lf 6375989319) (lf 6375989319)) (lf 3252619) (lf 117653515763736))) (node (node (node (lf 4630585349) (lf 810742494416699420) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 9150611998930776129622) (lf 3959873587) (lf 3959873587)) (node (lf 6778806339) (lf 738667310608580620) (lf 6778806339) (lf 6778806339)) (lf 3457357)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 9224227824150620029098) (lf 1130488178797658132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175177963) (lf 8781505945485701529622) (lf 16175177963) (lf 16175177963)) (lf 100064886702108)) (node (node (lf 981886983751221386) (lf 810742499382820908) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687899719) (lf 1130504672948715562) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007269) (lf 111057654333510) (lf 2007269) (lf 2007269)) (lf 963872584167505978)) (node (node (lf 129205167055019) (lf 9150503897146556252218) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 666607517949919240) (lf 6107603027) (lf 6107603027)) (lf 3293455) (lf 15704342552))) (node (node (node (lf 188423) (lf 963880277192015900) (lf 188423) (lf 188423)) (node (lf 101716973740197) (lf 9150621013826612281444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1603336999258325028) (lf 7231979437793722482700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 29139004497941) (lf 112163608428616) (lf 29139004497941) (lf 29139004497941)) (node (lf 96114251522628260181950494) (lf 1130494776001740822) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69826438324327) (lf 84668704145434) (lf 69826438324327) (lf 69826438324327)) (lf 12214951990)) (node (node (lf 11208532131) (lf 9150666019036560490540) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 138000521166896) (lf 57730333745161) (lf 57730333745161)) (lf 16577781975) (lf 112159515197516)) (node (node (lf 130304007577771) (lf 1080966173606936634) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 8781397851398063046664) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522845) (lf 1080963973643681816))) (node (node (node (lf 106507) (lf 1080992560946429980) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 1130496974085505032) (lf 101717107957927) (lf 101717107957927)) (node (lf 131407143526567) (lf 6789140490831622602772) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 84023517438318590189256710) (lf 117661971955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 855775195645329446) (lf 1974385) (lf 1974385)) (lf 16107266160)) (node (node (lf 99517413499013) (lf 954862085505450036) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478159274122) (lf 134703328313412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056381) (lf 1117018061242564708)) (node (node (lf 7449485359) (lf 8855473093253559795784) (lf 7449485359) (lf 7449485359)) (node (lf 14430126230) (lf 74773770780680) (lf 14430126230) (lf 14430126230)) (lf 3244337) (lf 112158642372632))))) (node (node (node (node (node (lf 548869) (lf 116556688949272) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 9150666034429723279432) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 6124985642184786214924) (lf 66526426882133) (lf 66526426882133)) (lf 3424565)) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 1130511267736879112) (lf 135802102669479) (lf 135802102669479)) (node (lf 135255434215590) (lf 792714904183635988) (lf 135255434215590) (lf 135255434215590)) (lf 3375481)) (node (node (lf 117657878806662) (lf 125358687682646) (lf 117657878806662) (lf 117657878806662)) (node (lf 15235326147) (lf 137999044902938) (lf 15235326147) (lf 15235326147)) (node (lf 16175194289) (lf 792726998811541546) (lf 16175194289) (lf 16175194289)) (lf 1032203)) (node (node (lf 1026915284114751620) (lf 8486340043499488362550) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 138002265882694) (lf 13758980293) (lf 13758980293)) (lf 8523735135) (lf 1117021359777448042))) (node (node (node (lf 1204363) (lf 13422362652) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795126800) (lf 963886876946251860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 137453651968154) (lf 6789077436038792790028) (lf 137453651968154) (lf 137453651968154)) (lf 3350935)) (node (node (lf 385055) (lf 117659824472116) (lf 385055) (lf 385055)) (node (lf 12416639157) (lf 1130494775330652172) (lf 12416639157) (lf 12416639157)) (node (lf 1925227) (lf 6493992586751244533782) (lf 1925227) (lf 1925227)) (lf 109960491499544)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 1130507971215212582) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023651) (lf 101160975908920) (lf 2023651) (lf 2023651)) (lf 1116991672963498036)) (node (node (lf 1400875) (lf 981884782781349942) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (lf 3293449) (lf 11543085080))) (node (node (node (lf 11074084997) (lf 94566456066076) (lf 11074084997) (lf 11074084997)) (node (lf 12550856883) (lf 1080981566769725526) (lf 12550856883) (lf 12550856883)) (node (lf 15369789603) (lf 765688908372852748) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 10134659219) (lf 128655075131446) (lf 10134659219) (lf 10134659219)) (node (lf 1548475) (lf 1103483073708097556) (lf 1548475) (lf 1548475)) (node (lf 16175177933) (lf 1071939182068957206) (lf 16175177933) (lf 16175177933)) (lf 117656804573212)) (node (node (lf 156132597465100) (lf 7822320301741961707564) (lf 156132597465100) (lf 156132597465100)) (node (lf 98531217821735768159698950) (lf 138000118513706) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 111057654448202) (lf 8121147495) (lf 8121147495)) (lf 1053944576715079738)) (node (node (lf 8633913990596238000266) (lf 9150548933142830039098) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 675614715594063880) (lf 14295916691) (lf 14295916691)) (lf 3227927) (lf 900814488306286616))) (node (node (node (lf 1368199) (lf 112158642372636) (lf 1368199) (lf 1368199)) (node (lf 9002857885867424759972) (lf 1117019159881777254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099008066820260004) (lf 76972793987084) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506533)) (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341497) (lf 137998776188950) (lf 12819341497) (lf 12819341497)) (node (lf 132507192090831) (lf 765702103586127908) (lf 132507192090831) (lf 132507192090831)) (lf 14228185172)) (node (node (lf 12013854883) (lf 9150404814656219037748) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 138001058037816) (lf 50032947060803) (lf 50032947060803)) (lf 8120901689) (lf 981902375571374166)) (node (node (lf 130304007577741) (lf 7896161336625625464904) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098995421161226388) (lf 828737104535552008) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260711) (lf 954873077803057176)))) (node (node (node (node (lf 548883) (lf 1080983764853276696) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 9150539935839179931724) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 7010429357724455305228) (lf 66526426882073) (lf 66526426882073)) (lf 3359031)) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 134699301928968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66527500755045) (lf 828743701605318676) (lf 66527500755045) (lf 66527500755045)) (lf 3506553)) (node (node (lf 31337759301653) (lf 14362329174) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412161093) (lf 1130500274499485732) (lf 46734412161093) (lf 46734412161093)) (node (lf 974931) (lf 7453340383171314171946) (lf 974931) (lf 974931)) (lf 1053936880133685292)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 15906480325) (lf 134706147213382) (lf 15906480325) (lf 15906480325)) (lf 1040505) (lf 131950456062064))) (node (node (node (lf 1597587) (lf 14630469660) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 8855491114249139077204) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451407) (lf 6051225687487578062860) (lf 69825364451407) (lf 69825364451407)) (lf 3162439)) (node (node (lf 1695883) (lf 128654940913716) (lf 1695883) (lf 1695883)) (node (lf 136351858475188) (lf 1130507969470382092) (lf 136351858475188) (lf 136351858475188)) (node (lf 1630361895557480490) (lf 6494019608349008805910) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 119856096296984)) (node (node (lf 85232590831888008332066826) (lf 136355146301546) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 1130514568285077542) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056403) (lf 104460584681534) (lf 2056403) (lf 2056403)) (lf 963870385144250422)) (node (node (lf 90068884478223274941366282) (lf 1035927978309894198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974479) (lf 6493884492663606050824) (lf 1974479) (lf 1974479)) (lf 3244301) (lf 13422362648))) (node (node (node (lf 13221601413) (lf 1116991671687872540) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 9150621008329054142554) (lf 12550824083) (lf 12550824083)) (node (lf 15772442819) (lf 792710507210866700) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (node (lf 1548461) (lf 1130514567077117972) (lf 1548461) (lf 1548461)) (node (lf 15906480301) (lf 6272640667264605274138) (lf 15906480301) (lf 15906480301)) (lf 136347495137287)) (node (node (lf 4228112407) (lf 918828890439909420) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1130534359763107882) (lf 40136939708425) (lf 40136939708425)) (lf 8523800631) (lf 102263910547514)) (node (node (lf 26941055131661) (lf 981886981804605498) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (lf 3408153) (lf 94566456066072))) (node (node (node (lf 9740205143286557491204) (lf 116556688949276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 1117024657439916144) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455)) (lf 3342697)) (node (node (lf 116560313360530) (lf 116561923440716) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564857) (lf 1130534358420930582) (lf 1564857) (lf 1564857)) (node (lf 131407411994831) (lf 828752498369429540) (lf 131407411994831) (lf 131407411994831)) (lf 15301959780)) (node (node (lf 8338730055520019054755) (lf 900818889976905780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1130511271360757822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905708437688) (lf 1035947770123173978)) (node (node (lf 8707709976289488486540) (lf 9150548940839411433544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 882780300735184904) (lf 52232775720983) (lf 52232775720983)) (lf 3244331) (lf 1080973869248479256)))) (node (node (node (node (lf 1138821) (lf 1117021358502264856) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 9150621000632472748108) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 666609716570521612) (lf 66526426767385) (lf 66526426767385)) (lf 3391803)) (node (node (lf 81000834017453136398098442) (lf 128654404042796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651826838) (lf 137997836943368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66527500755017) (lf 81369766608916) (lf 66527500755017) (lf 66527500755017)) (lf 3416479)) (node (node (lf 48932092846103) (lf 131956025983066) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681079912863791333380) (lf 1130514568150859812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 679987) (lf 828759094365454384) (lf 679987) (lf 679987)) (lf 900818890580885556)) (node (node (lf 88859811120685952352403462) (lf 7896161326730020814902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 138002266128458) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 229400))) (node (node (node (lf 872488965) (lf 16107044892) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 1117009264277127252) (lf 1466419) (lf 1466419)) (node (lf 105785658223678075989245982) (lf 6789095450437302304780) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342663)) (node (node (lf 113261375733894) (lf 102266795671606) (lf 113261375733894) (lf 113261375733894)) (node (lf 1414162721943142426) (lf 137998105296908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224444023324234498218) (lf 828744799506333718) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 9060728856)) (node (node (lf 119857170497674) (lf 16644030584) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670170696942895236) (lf 1103512761730449446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1728691) (lf 107759119564868) (lf 1728691) (lf 1728691)) (lf 918836587893719098)) (node (node (lf 102815948431523) (lf 1116992771602710582) (lf 102815948431523) (lf 102815948431523)) (node (lf 131955221430472) (lf 6789068426640514777096) (lf 131955221430472) (lf 131955221430472)) (lf 3211535) (lf 14630469656))) (node (node (node (lf 7231862348606289805445) (lf 1116992771199516700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1387139475112869908) (lf 9150666044325327929434) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 57731139018789) (lf 828739303558807564) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (node (lf 11732412989545260630046) (lf 1130534358286712852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69826572574827) (lf 7010528444612839030810) (lf 69826572574827) (lf 69826572574827)) (lf 12080701492)) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 134701986136112) (lf 57730333745221) (lf 57730333745221)) (lf 16712130791) (lf 1080973871060746312)) (node (node (lf 1351104630041640972) (lf 1035930177333149754) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 7453232278088559411208) (lf 48933972254741) (lf 48933972254741)) (lf 3293467) (lf 98964502642712))) (node (node (node (lf 109960357789828) (lf 1117018059967332380) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307581975) (lf 1130488177992351752) (lf 34638307581975) (lf 34638307581975)) (node (lf 56631493189671) (lf 6789095454835348815892) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 47830836387863) (lf 126457528238156) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548465) (lf 1130500273828397082) (lf 1548465) (lf 1548465)) (node (lf 1080995317913600174) (lf 7010528451209908797478) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 15704580202)) (node (node (lf 99517413499043) (lf 8412670159695316156468) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634004080183119200394) (lf 134702925938750) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056411) (lf 119855223881735)) (node (node (lf 3288719403) (lf 8486529204579442917448) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 909801898499457032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522861) (lf 1053954470104891416)))) (node (node (node (node (lf 1138823) (lf 11543085084) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 1080976069211586636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275482) (lf 5682272791614206427148) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211583)) (node (node (lf 112161729912970) (lf 100067638165556) (lf 112161729912970) (lf 112161729912970)) (node (lf 66524279136309) (lf 1130485979237498892) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642313) (lf 693636811892932630) (lf 66528037642313) (lf 66528037642313)) (lf 98965375057944)) (node (node (lf 48932092846089) (lf 128658162139236) (lf 48932092846089) (lf 48932092846089)) (node (lf 117111747289283) (lf 1130534359360454692) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007267) (lf 96764003139632) (lf 2007267) (lf 2007267)) (lf 981883684142137396)) (node (node (lf 1035923583015338118) (lf 8486466144289054965814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 16845176926) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 125351036682264))) (node (node (node (lf 1409392645) (lf 837764092583575580) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 8634112172065223917654) (lf 12282405043) (lf 12282405043)) (node (lf 7181492323) (lf 738667311682322444) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1103472078591655956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726117) (lf 82469278236694) (lf 15906726117) (lf 15906726117)) (lf 102263909990428)) (node (node (lf 15944730714125) (lf 9150404810258172526636) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 1130507971483648042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007253) (lf 6308954182) (lf 2007253) (lf 2007253)) (lf 981886982408585274)) (node (node (lf 129205167022243) (lf 8043735281518988918842) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 666607518621007880) (lf 6107619411) (lf 6107619411)) (lf 3326223) (lf 16107044888))) (node (node (node (lf 319495) (lf 1117002666804314140) (lf 319495) (lf 319495)) (node (lf 101716973740181) (lf 9150666049822886068324) (lf 101716973740181) (lf 101716973740181)) (node (lf 1603338648727093284) (lf 855760901323079692) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3514795)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 1130496975025029142) (lf 12819325111) (lf 12819325111)) (node (lf 61030076833871) (lf 909811794104107034) (lf 61030076833871) (lf 61030076833871)) (lf 12482723847)) (node (node (lf 11476967587) (lf 1080958477025542188) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123534404) (lf 138000521216048) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16577781943) (lf 963886877550231636)) (node (node (lf 95119232770189) (lf 1116994970625966138) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 6494019600652427411464) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195173) (lf 1116992771199516696))) (node (node (node (lf 221195) (lf 128651317035036) (lf 221195) (lf 221195)) (node (lf 101717107957911) (lf 1130500272620437512) (lf 101717107957911) (lf 101717107957911)) (node (lf 135805726941351) (lf 738671708655091732) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)) (node (node (lf 84023517546408279848181766) (lf 125358553464916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 137999044624410) (lf 4765294659) (lf 4765294659)) (node (lf 7584211049) (lf 8781505954281794551846) (lf 7584211049) (lf 7584211049)) (lf 16644104312)) (node (node (lf 125906229502117) (lf 9150548929844295155764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 134703328460868) (lf 1679437) (lf 1679437)) (lf 2007277) (lf 1080990363735162982)) (node (node (lf 3154468903) (lf 9150620998433449492552) (lf 3154468903) (lf 3154468903)) (node (lf 135254360342678) (lf 1071931485487693832) (lf 135254360342678) (lf 135254360342678)) (lf 3260721) (lf 963886874261880856))))) (node (node (node (node (node (lf 286731) (lf 1080981565829988376) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 1080973870188331080) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 6272559594774731063308) (lf 48934106603545) (lf 48934106603545)) (lf 3473717)) (node (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 105015642742935) (lf 134699301781512) (lf 105015642742935) (lf 105015642742935)) (node (lf 135255904018598) (lf 7010591491709087449108) (lf 135255904018598) (lf 135255904018598)) (lf 3408249)) (node (node (lf 963870385950048390) (lf 126458199326806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (node (lf 16175177905) (lf 792726999885283370) (lf 16175177905) (lf 16175177905)) (lf 1138814)) (node (node (lf 1026919682161262724) (lf 8633913996089433210934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480331) (lf 16442392646) (lf 15906480331) (lf 15906480331)) (lf 8523735103) (lf 128652189614186))) (node (node (node (lf 1335435) (lf 13690830876) (lf 1335435) (lf 1335435)) (node (lf 11216124826914795126800) (lf 8855419056655101018196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1126020317460381850) (lf 7231799293808627335180) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 647215) (lf 119858847760436) (lf 647215) (lf 647215)) (node (lf 136901614297269) (lf 1130496974353940492) (lf 136901614297269) (lf 136901614297269)) (node (lf 61030076604459) (lf 738672808166719510) (lf 61030076604459) (lf 61030076604459)) (lf 112159514787864)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853765) (lf 1130511269750145062) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023635) (lf 101162049650744) (lf 2023635) (lf 2023635)) (lf 837769595577647158)) (node (node (lf 58827831877675) (lf 8634103147273783115830) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695949) (lf 5534653800828964536328) (lf 1695949) (lf 1695949)) (lf 3326217) (lf 12080021528))) (node (node (node (lf 13221568645) (lf 918833285130780700) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 1117010363788755030) (lf 12282388643) (lf 12282388643)) (node (lf 15772475619) (lf 765688909446594572) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 1130504671472320532) (lf 12685107381) (lf 12685107381)) (node (lf 16175177901) (lf 6272631660065350516762) (lf 16175177901) (lf 16175177901)) (lf 117657073008668)) (node (node (lf 2080595991) (lf 7896107278036934131756) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 138000118562858) (lf 1646665) (lf 1646665)) (node (lf 8121147479) (lf 6980091992) (lf 8121147479) (lf 8121147479)) (lf 1080966174479351866)) (node (node (lf 8633913991695749628042) (lf 963872583295090746) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 675614716802023432) (lf 14698602707) (lf 14698602707)) (lf 3277079) (lf 954857684640038936))) (node (node (node (lf 1122313) (lf 1026937269984591900) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759956) (lf 9150666053121420951658) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099004218327990436) (lf 5682272796012252938260) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539301)) (node (node (lf 117110136283269) (lf 131954818023496) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819341489) (lf 1130514567211335702) (lf 12819341489) (lf 12819341489)) (node (lf 132507192090799) (lf 792723700276658212) (lf 132507192090799) (lf 132507192090799)) (lf 14362402902)) (node (node (lf 15235080355) (lf 819754096684089396) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 138001058086968) (lf 58829979623499) (lf 58829979623499)) (lf 66527500640313) (lf 981902375839809622)) (node (node (lf 6936768500368374268044) (lf 9150539933640156676168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154714382484) (lf 828737105206640648) (lf 134154714382484) (lf 134154714382484)) (lf 3309863) (lf 963880277192015896)))) (node (node (node (node (lf 548899) (lf 1117018059967332376) (lf 548899) (lf 548899)) (node (lf 16040468655) (lf 954875279644983372) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 7231790286609372577804) (lf 66526426865737) (lf 66526426865737)) (lf 3178809)) (node (node (lf 80999653353768227677749252) (lf 119858310889516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 137997836812296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273498697) (lf 828743702276407316) (lf 57731273498697) (lf 57731273498697)) (lf 3539321)) (node (node (lf 48929945346069) (lf 125358956118106) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 1103483074781839396) (lf 55530505183301) (lf 55530505183301)) (node (lf 974899) (lf 8781505956480817807402) (lf 974899) (lf 974899)) (lf 1116987274916986924)) (node (node (lf 10846928735012479320070) (lf 900819989488533558) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758931085) (lf 138004682096710) (lf 13758931085) (lf 13758931085)) (lf 1040497) (lf 131950724497520))) (node (node (node (lf 1597603) (lf 15301640220) (lf 1597603) (lf 1597603)) (node (lf 16174686383) (lf 1053958869493825620) (lf 16174686383) (lf 16174686383)) (node (lf 69825364451359) (lf 6125012663782550487052) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 1433735) (lf 131953475846196) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 134699570216972) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407411765419) (lf 7010528442413815775254) (lf 131407411765419) (lf 131407411765419)) (lf 128652189450264)) (node (node (lf 85232590957989897410068490) (lf 15704506474) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167502018) (lf 137999850127398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056371) (lf 107758045675588) (lf 2056371) (lf 2056371)) (lf 981884783653765174)) (node (node (lf 90068884532267569981440010) (lf 9150639002936354357302) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679561) (lf 6789032397843495747592) (lf 1679561) (lf 1679561)) (lf 3260685) (lf 13690830872))) (node (node (node (lf 11074183301) (lf 98964502642716) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1035947769519194202) (lf 1482805) (lf 1482805)) (node (lf 15772442787) (lf 828739301948194828) (lf 15772442787) (lf 15772442787)) (lf 3359067)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 134700107235348) (lf 12685058221) (lf 12685058221)) (node (lf 8855504637150434525356) (lf 747682206847385626) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 136348770959388)) (node (node (lf 6375596055) (lf 9150539918246993887276) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 1130504673351368752) (lf 57730333745223) (lf 57730333745223)) (lf 7986798679) (lf 954873081225707592)) (node (node (lf 24741897609229) (lf 9150611983537613340730) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (lf 3522841) (lf 1026919677798285336))) (node (node (node (lf 9740205143287027277830) (lf 1080981565829988380) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34638441930791) (lf 1130480481410842632) (lf 34638441930791) (lf 34638441930791)) (node (lf 61029942616135) (lf 675621313871790100) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 954862087049461892) (lf 117661435084876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564849) (lf 1130493676758532122) (lf 1564849) (lf 1564849)) (node (lf 131407411994799) (lf 8781478931584518651940) (lf 131407411994799) (lf 131407411994799)) (lf 15436144742)) (node (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 138001460543550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905708437688) (lf 1035947770391609434)) (node (node (lf 8707709974640019669132) (lf 963880279876485192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 74772696842248) (lf 48934106488855) (lf 48934106488855)) (lf 3260715) (lf 1117002666804314136)))) (node (node (node (node (lf 1204357) (lf 1117024657037197336) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 1035940072937799756) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 666609716973174796) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 94567463469188) (lf 131952938975276) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653868811560468630) (lf 1130534357481406472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642341) (lf 81370169262100) (lf 66528037642341) (lf 66528037642341)) (lf 3383707)) (node (node (lf 31337759285257) (lf 136354072559706) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 134701180977188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1666396739890462770) (lf 828759095439196208) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900818890849321012)) (node (node (lf 127005875298467) (lf 8855392018564662329398) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1130534361910591562) (lf 6375989323) (lf 6375989323)) (lf 3219847) (lf 94560953008152))) (node (node (node (lf 1409359877) (lf 16643981340) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 8855419057754612645974) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 1140957193) (lf 109963377180726) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276715) (lf 1130534357749841932) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224435015574619766954) (lf 828744800714293270) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1138716)) (node (node (lf 119859250946186) (lf 7822230229749414133804) (lf 119859250946186) (lf 119859250946186)) (node (lf 8412670172895966150788) (lf 1130534359494672422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224480056518695862450) (lf 1071964470836527172) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954865384644313146)) (node (node (lf 129205167038635) (lf 9150485882748046737466) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 666607516339306504) (lf 1728595) (lf 1728595)) (lf 3244303) (lf 15301640216))) (node (node (node (lf 1105927) (lf 1080966172666970140) (lf 1105927) (lf 1105927)) (node (lf 1387137825643986964) (lf 1080983765792981082) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1603338648727339076) (lf 828739304229896204) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139)) (node (node (lf 7748434236364146507923) (lf 136351925076026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732696719070832476190) (lf 1130488178931875862) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 62129856929871) (lf 828747000140202010) (lf 62129856929871) (lf 62129856929871)) (lf 12080734260)) (node (node (lf 2885984291) (lf 1035922480751755308) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 138000521019440) (lf 48933166948361) (lf 48933166948361)) (lf 16712130775) (lf 1117002668079775816)) (node (node (lf 97318390292645) (lf 1053944575842664506) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 747672311242735624) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3440925) (lf 954863182198259736))) (node (node (node (lf 13422895238) (lf 1053968763756265500) (lf 13422895238) (lf 13422895238)) (node (lf 93696104730989123407855638) (lf 1130493675550572552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 47832447000599) (lf 136353133035596) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515697) (lf 1130504671874973722) (lf 1515697) (lf 1515697)) (node (lf 1080995317645164718) (lf 7453250308979743342630) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15704612970)) (node (node (lf 125905692565667) (lf 8855392017465150701620) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478226456714) (lf 138001460822078) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056379) (lf 119855828156506)) (node (node (lf 3288719399) (lf 8855464086054305038408) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038389123694614) (lf 74773099642888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178801) (lf 1080976068271767576)))) (node (node (node (node (lf 1204359) (lf 12080021532) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 1117004866230616140) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 6051207673089068548108) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)) (node (node (lf 253969) (lf 109963242962996) (lf 253969) (lf 253969)) (node (lf 66524279136281) (lf 1130488178260787212) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282160193960349040712) (lf 693636812295585814) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 100064886702104)) (node (node (lf 10330573028832560988180) (lf 131956697071716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377182403) (lf 1130496976098770982) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007251) (lf 96764003287088) (lf 2007251) (lf 2007251)) (lf 1026919680415924276)) (node (node (lf 1035927981061849222) (lf 8634040096878999814198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 138004682096734) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 131948911755288))) (node (node (node (lf 4630683653) (lf 918828887084204060) (lf 4630683653) (lf 4630683653)) (node (lf 12550840499) (lf 9150621006130030886998) (lf 12550840499) (lf 12550840499)) (node (lf 15504023779) (lf 6789167508031340363788) (lf 15504023779) (lf 15504023779)) (lf 3539277)) (node (node (lf 1543675923) (lf 119858981978166) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 1130493676355878932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906726093) (lf 82470351978518) (lf 15906726093) (lf 15906726093)) (lf 109960491499548)) (node (node (lf 156132597514260) (lf 8043618180232095678508) (lf 156132597514260) (lf 156132597514260)) (node (lf 98531217785703672605851654) (lf 1130511270018580522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007221) (lf 6980042822) (lf 2007221) (lf 2007221)) (lf 981886982677020730)) (node (node (lf 6862972516324592599178) (lf 8855392020763685584954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 5682272789415183171592) (lf 14430150867) (lf 14430150867)) (lf 3178773) (lf 16643981336))) (node (node (node (lf 581639) (lf 109959619084316) (lf 581639) (lf 581639)) (node (lf 99517816152213) (lf 1080989263351119972) (lf 99517816152213) (lf 99517816152213)) (node (lf 125909316706469) (lf 882782498684698636) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 46732801155093) (lf 117661166649416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325103) (lf 1130500273559961622) (lf 12819325103) (lf 12819325103)) (node (lf 69826438324303) (lf 84668704292890) (lf 69826438324303) (lf 69826438324303)) (lf 12483387450)) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 134701986414640) (lf 13490495625) (lf 13490495625)) (lf 16577650871) (lf 981901276059746388)) (node (node (lf 130303739125925) (lf 7896125307828606435400) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 765686710423339016) (lf 117112149942421) (lf 117112149942421)) (lf 3162407) (lf 100064014286872))) (node (node (node (lf 352267) (lf 1117024657037197340) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 1130504670667014152) (lf 105015777091751) (lf 105015777091751)) (node (lf 135255904018658) (lf 747678907909849108) (lf 135255904018658) (lf 135255904018658)) (lf 3424627)) (node (node (lf 84023517546408279781031942) (lf 131955623329876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 1130514567479771162) (lf 5033746499) (lf 5033746499)) (node (lf 62129856913457) (lf 91265371258918) (lf 62129856913457) (lf 62129856913457)) (lf 16643981323)) (node (node (lf 125906229436549) (lf 9150666023434607001652) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 138001863393348) (lf 42336231399437) (lf 42336231399437)) (lf 2007229) (lf 1117019160754192486)) (node (node (lf 4228243499) (lf 1035937873914544200) (lf 4228243499) (lf 4228243499)) (node (lf 16510541974) (lf 5534689831825006821388) (lf 16510541974) (lf 16510541974)) (lf 3309873) (lf 1026937269984591896))))))
set_option maxRecDepth 524288 in
private def p23399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c2f54ab99572178a707c05d1539383626a8a4e844b2cb45458a9d01760892705c0a9012238262d986910b5122561d08894957f0e641ce8b848b3b177c2f385930b3a16843198abe9c0f166c702c5b70151374e05485b30b6e164c2cd85a10c5e2afe55f806a9b8f1a0c3174dbf8bce196c3194aab82a6071a54ec1590321225604185750ae6371a2e2c2ff07e20d122e1c02b038d0c2610981c6825b02146df40f9861237846e4821700ca07742bb82ed025a2ce45538b3b03f601ec05c82e304da0a1c56e8895153a03e46ee8dd281f3016c70180a914f616dc2cd85c30b8a03e254ec39f168d225605e80c31b3a2bca2e1c10d00e2010c560412d825a0774100807f06120bb46f0821700ca15dc171826d050e170c5558a9d112a072c551815b0af214ac28d8ab5073e053c7018a6f008a0d7c23181849c07016c05d8111015216cc2db85930b3616842e2889780d2000407c48958ae61b4c44a80b5094e0e845594227844e02a22e1c1cd0af215cc44a889b09aa142444b412d83ba0c2410b80650aee2aa4171826d050e2b7c100807f16ba0e7c0968ddd15e904b60a7805b0186170c2e2812d0b3604f42db8ac3015202dc53e8e01808601c22e1c14f00b603fc1f88b568b2f010c6ac412d8b86165c2e8812d08322d646ffc0891bfb0e8405a4dfb8d0617126fcc5c515731a0c2db4309842e2ae418442278b76089c6f9c59d0bfd2c4656c8b03029e2b5a56cc14702962baa55fc005067d2ae60ad8065111314ac291847f0339183e03e807f15e50c2610b8083111201940ee857b0af215dc297852d0a3607a46f982e304da09fc1438265016a37746db80d716222afc442860f04a22cec5708b4f15ee0804184460f8a5e14b406b8ac315722aec0fd8309828e01f41c980830a5a14ac02d80c31b7a02ec56c860f061229fa56cc0830a5a14ac538830980820e8404d8d63071e0c2255fcad9157d2c465888ad91ba6072c57a814715bd374e579814715b92b6656c814715dd2c462bd857903d236dc6e98b11157d374e57a8b0d15be2d3c56180c30c1d36de0418db68c1f016c128810d054603e42e0860e9623020c0e58af315ba2cec02d80c3012e00cc02480411582374c53d4abf8af615e40f48083161a2b645778b110186025c02d80330092010455f8a771ba704346e945c18d2217026fbc06500e136e603480a91b7216826fac21700ca09fc0cd45d38cea174a6f9c0190af615e410b8083111237a60f480969b6715dc0d388d909b62342444c5770ae637ca0eec57b0af215dc2b988891bd2020c0ee8db3042e0bbc0f48df382c6071a6f8c26d1bd936ce6d982ef16c537be0208d5c9b6707746f48083111215ec2bc85770ae614bc2968523043e07a410981c7004200ac17682e305260fe40824b6b83ee17ee02e8dbc83bb37a46ee8b070bf609b444481e116c637bc54b80bb00b207745a681f500fe020c0e482e105da37645b580b50b260e4c2ef8dbd1b82051c59b828715d92dae05d85f7044117ee6f4888903c22d8c6f78a97017601640ee8b4d03ea07242bb8db305c60bb410b8b6b166e056411085f70bf6164c2cd85df0b46063c1398aed0206031456a8037022e01a26f7cde9009635726f6c2211ada063a6f5c6910bbd37a64448de785de37826f2c6930ba137862bd85790aee15cc0f681f1010e084c6f04de383e237860ae81c6911337245a682ef16c622240e68ab70106072c6ea8b1c9bbf1a443164ddd8aee15d46edc085026d3766297852300c601941498db29baf03140814dd58096025a2e3c5c70cea17926e9c0bb1ba303e403485c10d2216826e7c04500e137361fc81089b971a5c33d4dc98aee15cc0c5c0870315371e1c483769b8b16742f34d99808201c2338c6950ce122263698577111215d4447881d026e36626e1c5e7015216742dd4dbf8aee15d46df418b8426070a0c1c1830032062a6e0c159031d36fe066813a9b7b08840548dbb8bee36e634885b29b6f012404b4db587362e3a6d9c577015e0b8a6d8c8991b5f163444d4dad80ca085c6d5c15b033536a6032821702b606726d3c01b005e06026d2c04706bd368e4af858f12b53686296851b064a0f826cfc415111536762bb85751b37021409d4d99824a2c1a190c53d06420f826c7cd8f0c251a3629e856e82cf05940b385368b3f167c3464d97824a04fa301c6950c05365629f823d04cd364e2ac8539055215ba6c8cd610061183634b860c9b1f1a5c3004d8d87760f6233fc0f704ed191633f85168baf175c34486449b1714e42b64d89883a0acc6c3c6570cba186a327c6970c9d361629c856a9b071904325c6970c95360610d80b48c0b175c3448604845f08bc05a4d7f877a10726bec213037d35ee10881c09af314ec1f04d77802e00b41984d7582be05741604d73857a0b04043815d042607026b8c0c501d135be074802b030d08961128d6d8bbe1a442fb42c18aee0b026b5c2cd0b0535a63188d678cea171a6b2c2c7047e09926b1c0ad016200c26b0c15f02c214da6afc26301d1357603080709ab7031407545718a7215c26acc06100e90ffe1ff852707f5355e545841915210dce044830106e50d7e030835f00e50dce1c283a106e535560bf81790061354e0b181be8cc31a543304d51875202d26a7c0d5026935361e183c50061352e0b182110345) (q (ReplayFast.packedGroup 6 0x17fc32d85bb01520e6c5c24e9d8aea15cc7544e6b8ae615dc04381c7004216aa5b3c0891d39172604480b48b57021c05a41a9867a04a61f48104803b049c09481a9003a02bc10d85ab16e50076575807d0ae615dc00e8b7305c609b473582ef05da39545ae8b67168e02ec08881f50b92380c32d83930bfe13d4752c4fb045100762b98577055e16ac5a38021003a071a0d4c125024e01f402c81a91d4a07cc107821b042a39ec59e8e7316a202dc01a81cd1c12023a752c3a30aea15cc7528ea981123a0a752c3a30ae613e423684f50a0a06a420c8129024e01f45b88b59172a02ec70d8e5516862e140fa839b1cfd3a761d28e8386f6008c05a4695839615b20d4c4190aea15cc2bb82af1d3a008400e8023015e02c40e38e82825301642b9857700c604a42d58b7304360b8c1368287165e0e8c27a84f909f6141423681a916b916b61778b5c8b570abc5a38599810e0854719412980c63a740948ea716dd06a605d81f70d2904a60318e9d083204a4092812700fa01642ba857307363a941d18ea71cf62dc405b803501120ddc1bd837d05f602442d685ab0d061a4c2cc85b5002206a40544ea7874614ac29185730aee086c17184f9050e1212752c06307463a6c5a18b3d01123602751c2ef16b13a7620c82af1d3a2d045c28ea18aee021c2b98215038e00bc2ba83a506f53a7e2368dc29d3b0abc20c8125024e01f402c85750ae60e6c1d18e9b16863a340448377016e00d405a837d012207cc7044e9b87463a6629585230ae6021c6d582151d2f121427c4e958b6e168c0354e938ae613d42828b56947314b429184010aea2cf456e8b47169a0fc42c58a389d23225455a4e8f912a2ada4e3cb971722162c4e34e7b96e62ab420c8e7a9d1b2d1c5538419112a2d0a4e1c3f1138516162c28b709d132bb47448b789d172b945a08b6f1d13030c157812e8b7b16f40544e81855e15cc2bb8e809cbb399459e820116f12c0630785750aee39744e6812f01862c0272ece5d055e2b745a3858b07e210d2219c58b08653a1e1be837695a72bac5698ab5018604f409549c78a5a148c20085750aee27344e3841907e22b9a742c0f31c6e2c1a1b7c4a706dd39960ff8e64912f16dc341862f05f600bc02c834d112e0cfa741c37b16853a06253858713ad0dae0ff82af001a003c097836b035d39fe1a98dd380b2374a55fcabf171e0e545cb4e7d8b6602a273dc89516e139e673381f9167936ee6dd80a89cef183c57981591b8539d61cd8afc9b7736ec1144e7387362dba738ce71040a081c5924e71966e080c5bc4e6f8aea2cf45a1858b0832293a6e8c4771ba1370e6e181908b0b129c2c246958d2a064a736c4a716791a566b682288cfb1a5433e85169cd7386c5b94d5f809e357a734c2af05a9394e5a68e531639399e0ff81f516a139961038b4c9ba30d3419f489788da06722f3c0590b92196c2f3818f0016000c6e845c980b216942e488969b6b0e7c6da4ab99572064a731c58b05b1398633a86209cbf16ec0d585f18cb617c272ece5d160d394e0ae8e529cbb0abc5a64e5b82ba07b272cc209163d18d6312863483b3020c2b9857703b2070a704ce090151395e59c82af16a139560438daa9ca715cc2bb808703ae07126fac15b1be939462c68a5e9c9f013c0ad81809c9b018c0814e4b855e06aa309c0650c25392603f81aa9c4713a4295852308fd38062bd85790ae615dc0f881ef0412071a6d5c5730aee36aa30ac6950c2916c62f8865b0b61375e1778af49b57058c10881c696032bac2c58aec95c3082c0cd4abb80c2380237ac0631bad194628284f48b3f167c3234613841636aa2b7cddd15f104e60428138826f1a5432840f3826e03cc57c82ed15ee15bc2b986f50f7604440868aba826f15d42b986f70aee04da079c56f01e615cc2bb88d3125e14bc29182d105a6231472482908adf15cc2b788ad0a5e15ec28d861304ce09940278ae10dea388c03887bb14ea04745804ae38b7602a2309c5730ade22b42bb88d3125e184c1768af9025a2b8a309c2d3054a23122b7c5730aee234c11c86130ade0a6412a87bb01b620ca2b7cae10ae615ba309c5730c262b842b7c7bb0ae6146c29182a10ade24b2309c573125e15dc46986010d2e184c71c88c51c930aa47244abb9576380453a4ae195c204b457b46438d2a190a724c58d1259391e11c82549c8b08e41594e43953a39062368e3f845213ec2784e3d8b2229a271dc23904a504e606381389c7308ec16982b29c6f2bcc2538afe9c6b01146ae4d579aae29d2217c127085e2c0a2b6c2ed0a36148c2b68db09c670e8c05a4e3187362caa711c0c71b39387e131818096d7005c0384aa38472387a2cdce2315462a9a2c9c05d03f602a42db859b0bc616cc2c985f70ae62a745b5846d1b6624bc717c4d9045138b604382130aee15cc0e181c916d538ae2ba857306ee2ac41be8035012138a602e8dc1032611dc5a04e278d06178a712c0bb017229ba711c1d1039a2c2a2d1c6830b4501a602e80689c43129c5964df980b602a46fc80fe9c3f094c6c782b29c3b1a5c3094a3d87e228f2558c5750ae602241bb838915612a8e0e58aa280d300dc0344e1b8aee14bc29182ed05260b8a70ccb2d1c2f11dc5c24e15912a2a92709c26d1b81372e578847715f9294e28b8dcb0cbd16162c28a529c23) (ReplayFast.packedGroup 6 0x39547408b46802300740488b9f073201f40a48059040e02a42da86930bd62cbc0088b47094e0abc0ac81ae8023024400e8b9f073201f40a48059040e02a40088b5d0a02081c6dd4011810e16d434985950b661a442d4809100fa01642b98577041207640e181c7156a07240a980350b76023c1b281230021024600e82db012202542828877016e39ac73d48778122007416d80950a0a0c5410080891b6a052c03e80590aea15cc05485b30d2216a44e380f916a221dc73d45ed839a17b24e3c2db012a225e10586288a0b052c03e82af0c52082c2828629041607fc6da80590152225c2dc858b1b99225e6da81ff00b202a42d986910b522d8c04485750ae63a3c43bc1cd074217b674385ba812b024416d801d10ee02542f680b71cf6083428245ed803a0b6c0488877012a0c5404485750ae602cc1bd830105f607cc6da814b00fa016405485b30b6e1a4434185a10c5e17b410689c71d6211dc44b8b268bdb007418a805916de2c946e88b6c812b02242ba857301660dec18082fb03e6148c29584891b6a052c03e80590aee0abc04a80a9016e2ac4747858b13aa11dc70a40958aee17b404a49d788de2cca04ac5b70d0618bc6da8059171e2e0c04a834d08560cf24e3c3151656164c5ab487785b618a62b9857501120e8474140958aee2362048c01d0122025472a8e6b1679025600e8091062a0b6c0448db5029601f42ba8573012a18a405981f3042608241bd8b6f164a2d44180847701763a745b64629812a0b6c2ba8573011215dc4e34389824a21da18ac1dd16f1025604882db003a36d40a5807d00b22d3458f8b3d040a0c546fe8e0701290c5600e8b4d163e081416d80890aea15cc059837b06023aa204ac5e3040a15dc171826d1c51024616d8089003a36d40a5807d00b215ec2ba85790ae60e2405981f306ee0dec1be802f00360bec18080911caa082c5a08b3f167200ec1a680bb1d1a02a404585b303da1a442d4862901260c542cd84530309024616d80890aea15cc1c480b306f600bc0f98577012208240e280950a0b225475940958392007429185730aea0b6c295848901120dec18083771b6a052c03e80590aee02a42d986910b42385c2c58895012a275c4ea84d30762276a04ac07d00b202a42d986910b5215cc044857506ee0df409280951c562a9455484770a09385e02c8b8f1706225e01d834d00d5024600e8b4d012202dc746438985b6022400e8db5029601f402c85750ae637f41c480651caa2d0473280a906e60e8459f889706f537f604485730aee02dc74681c7004237f21c4c01d05a239c42b9857505b602246da814b00fa01642bb80a90b661a442d483890122271e0e3802f0e970e841bd45bb806a024a048c58b003a36d403e814b05a239c402c80a90b661a442d485230ae615d416d852b091202242bb8b41163e11dc4ea81251d1a0e8401a8e8701210e26044807d0aea15cc2bb8b4d0386071c0e4802f02ba0de458e837d071200e40498ab685b7106400e8db5029601f45cb82db0b762d0c3a58b71042e08344e38eb48e9710642dd8b4305b607cc00e8b971b6a052c03e8059055e162c3a5820b16b202ec05485b91b9b19d431082d68e97007420c8b970b1616ec5a182af1d5d17fe1f481088b7700746da807d02960b6c0f98059083208245ac80bb015636ac5968b9704262dc42c58e170a0b02a42dd865b0cee140427042db803a10645cb8db5029601f402c85ff1686080416d874b16e2271c05485b70b721a0c33a85e30c4239ac28249c781763a8a3a5cb430aee0abc2c5874d0e9602d216dc01d08322e5c2ff8b43040236d40a5807d00b215dc16d80a901762d641778b71055e17b62c588d885b7007420c8b970bfe2d0c10085770b6e1a0c2f182db16e20b8c13685ed1cd62cb216dc5b90cea18845c280b1172e08040a585230a5a0abc2c582db138e09b46e64eaf9d5e2e5a2ffc01d08322e5c6da814b00fa17fc05d80b716b207645594eb5965a164c5ac4eaf8a56148c2bb84891c322752735c2ef01f114161008577165a14145b882e304da17b22ffc0590ae615dc0438dab038e2cb40a982051c32370a2f6c0591b811416100814b055e162c16b401d80fa01642ba8573003a17fc2828089074a3a841bd8b89168e0c045bf803b069a225455a80b715b207cc107821916ba2cbc0e68159035601ac2d1c5a30bd92b6604483a50aea15cc74145058bfe01f402c8b910a0a07cc1078219043608545ae8b2f16e62d1c05d815902922e241ca8dc308e62e72282c3a30bfe2e4400e807d0ae615dc27a850516ba39ac5ce8b471d5e2b6403186df01693abe0fa857309f211b45c48eab81760e5473f4d6d845235b46e045ff80fa052c2ff81f3041e086410d8eab16de2d445928ead16ed3aae2ff82150432083c0f980b3015610640a5801d00fa15d42b98eaf06ee22541c2837b05f63aa475983b100b215cc278846d1d623aac5954eb180b20e6c7038eb09d6702ec05b8aa89d63016431785e3067e0d3454e8b269d53052c03e80591d1a2d0459f80b7006a0e6c7544eaf8432083c0f98b59165a2e545c28ead81760e6c2398e7e9d5705642b984f108da06446e185e3085a1a0c30f82d69d530d3474ace9501513a761a68dd28bff10640a5807d00b215cc1d184f509f614147358e9d16862d6405d81f50452))) (q (ReplayFast.packedGroup 6 0x15dc2d68b25167a0c5404384771492370c527815309aa07140e482268b5b004428285230a5612242ba89d70a0a254c03e80591ce202a42d986910bee003475285230a56122400885750ae616b423b8abf0edd16b603e800d173e3ab45d1450592a602442d689c71cce2dbc03e8059015216d434985eb0ba20e8c00680110aea15dc157873f025e002c0d581c9039a072c5528059015216cc34885f70ae6141471f49c78746271c74c8b3c938f254c1d1800d03f23a645258b4b06b62d122d6c5ad0122399c006801100fa01642ba8577015216d434985d10bd6271c59282af0e7e04bc00581ab039207340e58aa5954a375458449c78b6e1a0c2f185b30d2217dc1d180590ae6390a2d6c00d07463a6c4e38b3d0292292c1a98b4a801b0244008800d0b5a29465ab80f916422d8c2ba852b0a4611dc316c489122116b600680910746086c749821b15b22d641d1857309f211b42bb82e316c20164295852306a60bfc7538485067e2b7c13f862d169e1a4408885a100dd00360488b5701222d440a4807d00b200345b18207015216d434986390022294472a8b390b5a0d92006c09116ae02445a881491d362ce4006835116b52afe7068a4894a3148c29584890aea2d445908b6316ba04a62c58477149d003603e80590122399c05485b70d0618bc2da86930ba2069400885750aee395c39e812f017a0034061833d02522b7a525c07d00b202a42d986910bee15cc58f8e411b551dbe2ba857314ae294426d8a4a8b5b2d445558b6285b702cc05685730aee071c0e18153039237b210fc2af119d0246048821f0726082c3148651157d087e10f82ef12a5087e17782db0122082c72a8065043e004455c8e930b5a0c54314876f01692ae65a0843316de2e24555c5750aee0abc2c589cc88670e8c5c742db85de02441058e55002201f402c84330ca2397405485b50d2618e470a8ab900fa01640488e55041610cc3288e5d0152019400885750aee36ec16d44338122395403e805908660e8c72e80a916e616d4349863907462aaa219c09104163954008807d00b20e8c72e80a90b6a1a4c31c84331c2b2cf418a862906de2dc2219c07d00b202a400885750aee376416dc5b90cea1964008843305b51dbe3b78b708b5b395400885750ae615dc5c785ad16820abc4e58dfd894e2e1255cc5b50d2618e4555c0911caa0d96008807d173e2d1c1b28b9106df0bfc1b749538292052c5b9409185de02423bbcab9015108b60fe8dc0812300440488777072608b23bbc09116e60244008814b0eee08b6328822d16dd1dbe2ba8573010e39b43b8422d862a2c942ba852b0a4615cc2bb847709121db43b78a491392293c05a84d50412292c59e822d034e254a328c573041e19423bbc091164a01f402c83a107462dc45b78e71062a0bfc23b80a90b6e1a0c317833f06a62dda048c0110eee0e4c0488db5173e0e746e64091872602423bbc0110aea15dc55580911bfa2cbc59b858b139a1ddc3bc80b5055e39626fec14900fa016455580911ce202a400885750a56148c2bb84891b9a37f423b876d1392293c1578e078b1616ac5a34aab874639c45c180110aea14ac29184891556275e5978b370b16275c5274aab829201f402c80a90b6e1a0c2f180b3015a00442ba85730aee381c23b89c9149e0abc169858b168e2aac0ca4e07829201f402c80a91bfb00442ba8577173e0b6c6ecc2af0b1227326e8c6930c710dde04483769b9b15d42bb8b89171e162c4e68777055e2d042d5c2090b5536ee157873f016936ae02c80a90b661a442d0806b0006370a21ac58b08692e0e008857517122e3c5bfc58b12312de602c800500d52cce58f812315492c9e2398ba293ab2ab40918b3c938f14ac291857303e63a5a468c52b0a4615cc74b48978aea15cc43bc08906f51d066ec80b48b2b01942ca45bb969a048c55b45ad811215d42b9837b0046165610580b48a0b016474f401d829201f400e4501838a0724110442f80b2140216dc5b70d06178c5a680871b562cdc1688e7100b215cc2bb8e53041205540e3818f004200ac136827502062bb2093c2750bcd02560fc82031641024629585230ae6083c74b401d818609d46fc40118a56148c2bb801d01222e7c0088b89012a10bc1b28b7305b6049c17780f9165e122423b88d085b72e7c16d8201073a01f402c81590a0311dc6e14365885e01f40a482af06c910be05b8e9086cb2e7c10085730aea2e241ce808900b202a42d986910b520d945ae8895074217b455a436586ca2e7c5c4839d0402016405485b70d0618bc2f18897173e08045c4839d00b214ac2918577165e12240ac8477032a1d041a1826d04ea0fa40848aea812b00740488b9f00222e241ce808900fa2d1c6d58b2f040a11dc280809516e60524217450181222d1c00880bb1bfa08245ae442f86ca374c5c443658aea2e241a6837316fd004600e8091173e14ac29185730aee2e4400880bb016e2d7455a82ef16e6048c5a384a7055e2e2423f8b9d08de27420ecc47713a1048e10481d8802300740488b9f17220e640088b73012a2d1c253812305b739ac5974123803a02445cf8095168e01f409085730aee0bbc5ae892f0b2610bc469409580b215cc2bb80871b56084c6e48b2f038e0b8c0e4820502a609b40c785df0d2217dc11085ac802300740488b9f0022) (q (ReplayFast.packedGroup 6 0x178c70982e283530bbc048c00d0ade024400684330a02019472a836f0b7600442b98575011200342bb81a90b5a2bf20d4c1a91bba003402c8af515ae183c58380bb073a02a42db86830c5e0e8444b82fb06022bec1a6833d07e22c0a0d4c00d00b204b457a860f160e02ec1ce80a90b6e1a0c31783a1112e00b417d830115f60d340d445bb80ca0e9410c85c88a0300340088091012a15d42198089001a15dc2808b5715fa2cac05d812d0276031c2dd4501812210cc2b98575011215dc28085ad827600b43a54501812a00ec0068059160e2bd45788dcb073a02ec1d0889706022bec1a68dab0b3a001c0c8403b801a01641d28ea1112e00b41808d9d15f62bd457e8af115e600ec1a680bb00d6168434885df0a022a72219c5ad086617b472a8ddd085d16162c28aec8bff2d6459c84a716c517b62198ddd0a4614ac244800d160e2bc423b800d1606162c49545e7810a02d2219c4330b5916ee57285bb1595170e10c80b48867377421945bb84ea042c2f341238aea15dc042813b018e04b45608add02462c7a219c3a3012200342b98af515fe07e40408433043213e42368b0500223aaa219c091001a2bd40068af1010207e40088b031d5a2c121b7ce671cf22ce2091c10b00d1024600680f30aea15cc2bb80c102462be418a8085027600b404884a70e962dc2048c1230122082459e41238182048c2198e5504160dbc21780890b2910ce21985ad9bba16b2219c523018214ac2448e710246003402c85750ae60044219808906f600b417d83011b3a2bec5838b031b960d341ce858b067e1e0c31786830b6e02a405b8895153d10ce06081231bba148c2958489001a2c1c5788b03085e162c23b808704121e0405a436f8aea15dc1b7442f801a3a12091c123016602c40608e55085e15d42bb80ad027600ac444442f801a03cc58386291c6d048e00680b3015a03cc2ba85730aee048c2198afd027600ac0e38b41094e18a45c24123816618a40068011018239c46ee8393016602b400680f30ae615dc5838af115fe38dc0408123038e2a7c0a980b7085d16b60068afc8b0b129c56e4505969a11dc58f450188e62c121b7c0850276007c05a421f9bbe1682060c3a30ca1024600685750ae615dc57c8b3d010a170c09d4011829a0544575812d16050036008800d017602440608eb30106294410d83a305da1d02060c2ef01230304008800d016e02442ba8573043e2ab418a8b73112a16121b2cb25062a15d429585230ae612245b784771491087e2bb85750022087c060c011001a02ec048857501822d445b18b7f16b90306008800d016e02442ba85bb13aa030472a8b7f168d030600680b7166602442dd8011018237342ba852b0a4611dc244876d1c0e293a060c011012215d4295852309122e0c23b8a4f0182162c1a98b9c818315d42b98a49149e27c426a83ab0edd02461d18651001a02ec2bb85750022030410f8b50801b00440488505001a077407c836e801b14140068393012200442ba85730aee086c17184f504da13ec2808ad906ca029c2d685d11c622cba2e8c0591ad916b65ac839716b9140610d850115b22d0c1cb8b468a0b00342828e7316e5141628282af0aee00442ba88ce8b53073449f4505801a14146da8b9f073a2e22282c00d0a022d041cd8b468a030e4c74c40c19d322ce2006c091001a030407c81dd00220dbe2ba852b0a4615cc48c891309b618b216dc05905b5030600680110aea086c1d180c106cb019437480b4844f13ec1d184f48183003410d83a311a100360068091002201f402c8953044e395473c80a90b6a1a4c2e885eb0a0216b41b28b6f157239e44a9807d0aea15cc2bb82af13961cfc097800b018206ac0e481cd03962ac46fe850486cb16b4280895300fa01640068091044e395473c80a90b6a1a4c31c85b30d2216a400885750ae60d9418a836f16e2022444a83a10bda2ab21b2c5ad0a02254c03e8059001a02441138e551cf202a42da86930c7217ac2e880110aea15dc157873f025e002c06081ab039207340e5850515560d92282cad5156e141458e45ad8122089c72a85ff0b5a2d022ffc57b05f116b61138e55167a14045a6895300fa016400680911cf202a42dc86750cb216d434986390ba2019400881210b5a2c041b285ff086916b672a8283147114064a9807d001a02441138e551cf215cc10c85010b5a0e8c27c846d16de39fc5bb45ad8432019400885750aee0abc39f8e328a0b013c04b4501843239542b983a309f211b45a08e7f1695089e4a9800d00fa01642828e71015216cc2da85b70d221a4c34185f70ba217ac2f182270a022dbc00881a5157239c44a9807d0aea15cc2bb82af139604bc00581ab039a2ac42d68e21166d16b64a9807d00220abc09780bd0aee15d439e89cd00b2370454e826d1c5e040c7444501844e2cac113895300fa01642828e71015216cc34885f7001a00442ba85ad0a022e3c71789188b5b089c5a04501810e02a42d986910bee15cc2bb8dc302a61402113c95300fa01642828e71015216dc34185e30b6a1a4c2f585d10b661a442d0800d044e16b41578b25062a11dc54e45ad8a4614ac244801100fa15d42b985771396273439f812f1392002c06084db03562b5470b81c9039a014404b8ab6844f148c282852b091239c44a9800d002201f402c85750ae6) (ReplayFast.packedGroup 6 0x1d4236826d050639a430f86230c421a0c32d86750c5e17542f78ad301e62c540ab809081e705241b5839708320cfc745407381820abc04a80111caa01cc008857b05f204ec00c80f280e700340398a9681e7395407980830af615e409d815b1bd104ee0068a89043201942ba85230aee14b40cd828314e6355c5488401138503ce0068a7d0af615e40f681528183025400880651caa003453d8b43167215ec2bc8e3500e207a40218041008e2b04553859b167e02a61c8813d06fe20fa04ac0111caa01942bd8579018203cc09d8021812a00841058065015104ee0068a8b1d022a5a079c0111caa01940068a7b1b32004472a8aa7001a29ec5a1857b0a3614bc2bc82f71676025458582651bee010c0238ac1167e0e4409e825106fe211a054c2331bee006400a819d1c4602d2052c02f066d02560328dce80f3056c0c240758aee1b72010cd9903dd00460108aff010201e457c8af1012a2be40088af500ba2c0c73a800d14ea018471a8aef01e6366454f402180f200845b88b73083200345408e35014a2d44589857b0aea15e459e81e90396223a022c061008a01d2052c061010e15cc2bb8e3503b201c2039c00d14f6355c5558a908043008403c8095029201f4006807315162cb45ac8b9100c238d402e8db5162a03cc6cc8ab280e701e4010800d0aea01cc0d480a914f22cbc03084190b161dd46cc80a4815306a402e80a51bde00346ab8a910b1615d448c40a5873206ac0438095029201f42bd85790ae615dc09d80af015238d40f880a5038903ce0e880b91b7902a60068d57152238942c580a90b7219d4310865905b210d413683e9021203ca0d4c1ab012a052403e800d152e2e7c0308e351b6a06a46cc8ab683532c7405c81d1035106ae043800d0ae615dc53e8e350356076600c80411c0207120d5c00d1aba29f20d4c5fb166d04ee043857b0af215cc2bb8de3038503e6157807d0bd63a040d581cd156d00862b980f9010e08542bb81c7004238ca07cc079012a052403e800d00e62a2c5968b4300ba05641578def01232d0c5ac857b0aea15e42bb81ed1566073405c893f0356250c2f586930b6a02a42168b9080e701e409d807301f237bc0068091152103e61578079012a052403e857b0aea15e42b9857703da054c07c81cd017224fc384894108320da459780a902b2397a0a9c00d0aea15dc6ab85a914dd01ce1578575001a15ec2bc85770a5a29f45ae806108321cfc71a81e9161a24fc0e78aa90082026c6db807306be0c845618b5316b60f544de413b812a05240068a7b16722c7c5a3805d072e10646f78b4700fa2a9c05c80a90b7219d432c8431168a0fac5a0412d8b7202a207cc57b0af207b42ba857715522ad420c893f1c6a166a079c00d0aea29e45398a971aae2a4413a80f280f303e40068a81025a01e2094c59114ad03e6060857700f215cc0438209038e03e4291852b091200342ba8a79152e2a246ab8129152104b62bb8573010e08240e380f98042029600c807081273824049407980f2030474285230a5615cc2bb8489014a2dc45928b6f062a11dc25380f906c9029629180c10a56122403c8e850a5e029414b8577055e04b45968ae7172e386413a8984825b01e40608e850a5e148c0528297055e04b4291852b091204ec56d827105ee2c8a09dc5730aee09d45728aed0b0a0762096c5230a5612242b98577130e26142538b37164e2e3a091c0410133020c04c40f38b162692052c07901823a1407980630a5e148c05240f987122742079c00d0a56148c2b9857714f22a045458a97055e129c24481d91511029617b828f013f2dac0814091883200342ba85771bb22a0203ccaf301822d1c5a6852b0a462d0424485051cdd00ee0238078801b3774048800d0aee085c1718287162200ea006c0910aea15cc2bb80f901120034096813b005a0dec0598e1a801b03e404481a90076027c0528091001a15d42b9857715e22bd40798af304260b8c0e3826d005e0b6c1bd40f38352003457a8af101f20244079852b0a46048c0ee84891b9636cc44988951bc1048e01d809f014a02442b9857704360e9417184f504da13ec2e840f99bba06a401d809f014a024400680590ae615dc5788af501f2021c6e48213038e072417181531be103e6006803b013e029404885730aee10bc579821b05c609b411385d0807702440918225007606a42dd80f88077048c04485750ae615dc01d813b005a0dec05985008077048c0d48091001a0164295852315e22bf457a81f700760774244839d08ee39dc3788e2c8247048c72a82fb1bba02440068af303ea375a17dcddd0122048c2bb821705c60a1c13f826d1caa003457f860f15ee2b5c0d48af50866380a091c123044b377405d8091001a375a091c091024607cc112812d1c350896048800d15e207dc6eb4123812215d42b9857705f6021409d802b0612048c0d48091001a03cc02c80670aee15bc0ee85ff073a0e6426e84d709be2d0446c81a7044915be09183930aea15dc17d80850276007c6c0809082470bec04885010426048c03f80811685048e00680f30352024417d85010426086c2ff81dd00b202a42d986910b42048c2538593165914060968e1b01210bee0d4800d15ea2bfc57882fb08670e5c58142fb801a2bfc040809100b215dc0548e2d0b6e10bc57986830436)))) (q (q (ReplayFast.packedGroup 6 0x274624b86fa939b005401381849393272436d49cb8b1a1b42339c53f0ce5272614e86d68bbf177c13b49c78b1a1cca2cfc59f07b1270e2ab8d8a937b08440b1819c934f056c10581850466130c31049878416261a47ec04d013523b647e88ed061e23720b4c16902d614da4d2c07f03ea2b8a4c3c15b03390d0e23b8342930b02041cb85ba92a708240eb894182ba06fa49fc49b092e27ea468c491092a12344fb48cf8b22163450348a980c60ffa44ac43908b5222621b843d134d211e60a811317fd16c60e685b0907f013c07745b180f616c4724483d810e084c05a478380a600c23c0c4490eef157429b41ad83ea055c0e581ac8eeb0e74237808e8edf033408342a78ab20a9c6c5476d834e1354687474b85ba091415d4741915e22c424b88a88e7b10dc22c47098ab2362a078c3c7084503b6078801701d91bc6298842e8dd30f0419046dd87820f8219cc4bb0b0505de222817708990cbe197801b06710e2e026838b0d2f0c0419846939b0a149422646918b72094a346c53307cd1a261e083e28d0708fc16046818c86198422b851107ad19ee19583888cf3157c1484677864a0f92181c531089a10bc0298303066119d61df83e28ce70b2c2c1466f8596099a336c32b07cd19ae220836e8cc70c946bc465d888a110c018465b8782108232cc2c90b05195e11c82b48ca310e425646478776107a003c05d0c66371c6e28e05000e0642322c017030118f602680988c4b189464f463b85fe0d4c31cc08f0c6f087c03545c580b60fc42e28d6901fd18be29f853b030d18b6223836e8c5703347264629878e1082313c0c7026508b625e822c8c4b04cc6ed80d50841188e119844f81660ed20f2c53d0b0502a622780a883c30bd417b8db7009207940f085ed0a7a188617a85828c231724329841a8c1f08f4132460b804a39322ffc02b01d117ee25f84308beb005c6ae45f3888210ba283c5070b0517be21b845a8bdb03ac07880c904c917ae1df83208bcb139405a45c180a60cc20c9c26d032508b6220843083d707ac11645bf84720ac225cc02f066512866b08184867f14e42c140fb81f617042df4317832217842f484b90c6a140418b833f080a12822f1c3f101fd135e10d84f6854712cc30041eb8bca135c15141e783d616040f345a38b4601aa182c305060614da2efc60d0c010a56082855f051d0a361468529052917766df808e8bb701746e1459d80ba1dda02fc05f0b39176603f8e4a803b080c00e45c5872e17122e8c04f1add173e2bb8d728683013c70f406b80b201aa036c05900d901be02c806e825701f4095418f80ba063a0d6c07f035904be03e812e867f017c1a0408f80be0cfa03dc07b011d0db6040836c867b017c19e434580be0d121a1c05f0685065602e8194832301740c8419380ba064a07fc05b01fd03ee02d80fa81fb016c07e41af80fe06ba049c5390125172634486448b771a4473e45b98c4e182a2dbc6270be916d631385da8b67189c2e745ad8cba195a2d4c65d0c8d166e32e863c8b27197431b45858cba17622b7c6790ce515ae33c863a8a2f19e433144b38d2e12ca282c6970cdd1406312866c89bf196c33b44dd8cb619aa26bc6750c2112e6349862a896f1a4c2ee44b58d02145a259c67b0a2d08b602e822c88d7013c074446980ca2b82233c5570d1911960438d7a88c7021c6be409b8106026a226c53b08c909a629f8268833701940cd437581120dd21bcc08906f110d62b984b4834701940d1419f80ca067a0cec0650339068603281a0838f021c0e341bf810e06fa0e0c0870381070e04381c28867021c6a941c5810e071215ec57705790f8e29e83e2884715d421144318ae612da212c575084910862ba84208213018c084407780c201da04ec0830139041e0318106820b018c082442f8a76118a216c53b08d5109e29d846687cf14ec23443e58a7a0f9a1f0c53d07c10e2629e83e486f715cc25c436f8ae612ca133c53f04cd09ae29f826a84cb14fc13242c38aee0b0a15fc577057d0aee2bb82ba86d702146a74135810a04d2099c08502650da62ba842686cb0d8c038435f8aaa361218ac53f1ac90c260328d4a85f7003454b42db801a2a3a141c00d151509460068a88844f00345424225801a29fa0eec00d14f907660068a7a8357003453b41a9801a29ca0a9c00d14e104ee0068a6e8207003453a40f9801a2a02079c00d1529030610d8e3281531134018409f897e160a04bc6790be501a605d8068812b0b340f440938aae15aa03ac063013d01ce041809680e30bbc0084021805a0cda008cddd002201cc57f8afd00be0e540108af515f215ec17c800d14ea395457981ff0c1e019471a807115de005c0198041008e072c0488a9f15f62b5c05c837f029a024a010c073002200340108a7480e701cc008807516a200345408e55167a2dc4032857b0af238d40388b1303d2010c020804703962b2455680a916d901d60068a8100433954032857b0af20082039c07301820abc0088e55012a0dbc0a480650af615e42bb8e3500e207a400c8043008201d4079826d1cd2187434980f916b22b34559859b027a20f207cce8116c62c740ab80f881e70194295852308fe067a048c0650506040a03ac0730022019404a857b05f201c40208043003201dc1a38e551c6a0304157836f0292183c10c819d0336) (q (ReplayFast.packedGroup 6 0x2a260fe8e0e950b02c41c68975076917e669e835b1a81098600f801304c203a225bc4b70bf10d265f9834917d92a0653c8bee94ff018453f8be906aa2fca53fc06106920d3c5f64a7d8046004c29e853b06691a560308bf117ee0d3c5fd43658d2a0762141c365050529ee0118013066a13241984a7997d60d2c5fc4a7786b234fa527cc97149e0d4c1a88c98949f01845dd4a39869e2ef24fdc01f002619cc07449f7887e11324ebc5310a4a0ff2243c60304b1120e24385250905272e2668d6a938f271c1ad83511a4d271e69283531a5519ee1df867a92eb008c00984c509860cca31cc00f000618e2433c2730db12126261842e8fff10dc22b479d8996160a3bfc0df07b91dee2ab877a8d231a4439e477b80c60efc1fe476d8e06163c37c45f181be391c30485a914e51766265817d0d1a09922eac43f0909174e2bf89f68b63357400c819a8b5f07dc2ed405f80be0642095c2c9057903fe17e8349067901ee1028190808301046ac400b82ce066a000c2af039a01ec0958001001603fa03dc5d50ba617c42d785d9000601ea07fc1f50b61030e0a380c301fd1da617682f305751d8e0fe81948e9722a46a846558ade19523a3c5050c011d0e162874a8e771cec3a1879d01be219a3a1c0db01c21ffa39dc7cf109203744ba4733804a02d2305c08d0c151cb62bb82c50b051c9e1df870d8abe14da385c43908ad1436286850f149d1bee21f842e8de7166c3324697889a10bc02986968db7157c1fc46c984860394134462586360ca4018460b828a175c1ed4021802e00821bdc625084a09dc30580ad01561c3437d86db0de61b241bd82e309f21c1c38582d309b234841398cba8e1702ac312870b004e066c1718087010a33e466882af19f51bee39586fa8e1b109439586fb0b221c02385c4250e561bec385870d09221bca386c2770ae21c02385c625084a1cac166827701561b242aa82e30df61c0405680ab0112021c24b86db0dda1c1c11686bb05a61bdc27a89c909aa3482364c4250e561bec2c882771b161c02361c43908b21a4634886668d77020c04384cb02fa07ba312c4250e561d1c2c886250e91109621286de8c4b09dc4e1873b0d761c9c30580ad0156362c2aa837b0e8613e4171874d0e8a136c31280f70d41189665d8cb904de32aa212c2770c4a1b0c35d84251b160dec38684a50c1602b405585550e1613e4171871109b60b4c65d8d2104e633f2212c2770d76182c0558087084a1dec36481a705c61b441698732884b09dc35d89c30c1602ac0428425024a362c1bd82e30e5a1d8c0d3876908561e1a3b1c087010a334c666826f19a9109613b876d0ec6069c212877b9b160dee05680ab0112021c292855506f510960448085084a1dc23b6ca7513ad1d8e35d860b0156021c17187328eaf0374539473399ea32bc1398d088d8718944e382770d86182c05680ab010e1c3c367873307621e2c3ab87730d5227ec171879309ea1db43c247578e1e1b3c0558087004e021409287570f0a069c6698c9b04e6066c66647578e1e022400a8087004e021411684bf13f61dec218853d075e111c2c187570efe0b2c2478725031205c466547338c1602ac0448083010e02143ac808d0e66069c3c2822d0ec61dcc0928c35183a09c41718c368ec71dec3ac80ab010600a400a86a90ec60cdc171879306260b4c62d47338c1602ac0418087187e308413882e318811cc616582648e5f15546c5472d99ae327c1398cce8d7702ac013819a8c4b271c39882770c16022404286bb0e5e04944e1872d0e6610ac3128cdf07de336a397c089010a109439749c7938e28e44e582770c16022404284250b1a29e43bc875b024a29da53cc59107621bea53bc0ab0106009c042808d033629da4fdc089010e08b40418029002a12fc4fd476d85a61db253bcc35183a09cc61744b5896a16a41eb4a718b5212d227bc4c30b050dee218837b097613da51cc58d0e2127ee1c883af066927c622c87678a2e181a395c2cd0106021c11889f08e3b08dc06d82548e3708dc12a47198ab60ff213bc2770e271c042c687068d8f10e422c46c38156022417180108d7b020c0438085024a023451c8c33039630c235cc5910df51a7e21c81a7095509de13b86b705561a6c06d86d684ef009400a82ab01d20a643058087010a1a7c35d86bd0d321ae411d82550c02183413b80930d8d09de11d82768d53022404289fa8d3f1b7c36d869f004a005415580e90d121c6a34fc2ab05321a743b387270e261cac11c82550c1216142d486bb0d3e0224042813f024a1cbc31483690e5a0edc538469d8d861c6434e80e10d511c6606e80db0e311b0e34c86b901be1b0a13bc55301ee1c7413b47678d6e1b7c0128015055603a453a871b8c160a6415580ab004e066c53b80930476021c042871b04aa180453c871d01ee09d43b3812518e51c7663582af18cd1c6e042871d0e36049407b8c6694f308ec3068e1d056604943b3867f8aa619fa53bc23b010a1a743568255024a18046338c731c3a09d41594a75811202142124a73877229c620383d894df154c07b840701ba0fcc6c183d894a3069c1b38d0d196209d467b4a4f87b2292e12a8a498b72192251cc083010e02146168cc7039a33224fdc3c106d127de31781ee93e3131c0f649d78ef20b4c397463b872a18ea4eac0ab0465) (ReplayFast.packedGroup 6 0x173630185cc895319542544b4787b62a943854b45891e1cf25a1c17115bd2d06182833284c3037c1304b3f8432002a59ec42f00a6060259dc3c91aa92ce61eb827f05752cde19484268de7037c3794b3382ba2c42597c43f084d2cb626189f69657130c2164b2781be1fba592c019005e0cc23bbc53b087e1dda591c6f507f51a8e00686a28e2b003438a424d849a0aea4d6c5430a9215144d64b21887a134c2554b1f857a0afc043824c963b021404382be962b03dc660424d84960934018416d888a05b2589c0b304652c4610481c0961b14ec27b4b0b86562c26180837487db0a841f64b07876e0f8254bc4c9152d2ace1de8ab291531d0c16e88a88c9b180c3264b0386020de2580c4c70cb12a7e1d08a9f06e92bfe016801b01d1112e2ae844b0a6d2bf616082bd0426070257dc29d11812be629e84c50e592bde0b8888e95eb156c29b4af395ba2252578c3c100a6013c1c44069898601a2573c31315cd2bbe2948d8a95ab2b54427468186261a02576c0dd0fa92bae1d083769497292c1ee44dd89ba18ca573c0e10a2a225255fcabf0cc92b964b9858d12e12b8611b855109651d3e006874e95bf08dc1294add8ece096256dc55d052522a61eb88a895b3022c0a246f3949620722d9c0f70c9216cc08f438187021bcc22d4ad78532362a56ac58d10992b4e090842280d300bc00d8068959b02341c04acb82e202340ea4ac98b72095a183c2c5048a0b7415e4069860e0c0403445158cca199c2dc85a90a2a095a561c1e903da2b0602580988a2b14541ed4abf8b520f7255cc55b08fd05ae0b581c6956f0e141d083e107860f0443b46598aee196255ac49512352ace215841a95630b3419f4aad9b0e0ad2555caab0b1e16345184aab9466164451a4aa98036061a553c3c900612a962d48664953f0c1c180842e82d705ac0ae844c953b04943234a9786461bea54ac0cd02692a3e34386030c860954546c51507b12a1607080df0f4529f61e5853694f7195c6c78e3a8f230cec64a478d8f1a163c2c68a668f1b38f453547898f12163c2c887908f131e342c6878894f30ec45394a778b1a16444c04a73949e163c2c8898294df0a7415087a884c309841ee4a5b82c608440e34a4f930216344bf49fb8a2a09524fac5430a92259a4e3c02313f500060fc80008ba715f42e945c5829e171249fca4f14ed1c9e29e872686870e741a1427b891a24fa0b2c3b914dd02c60b2827a815f122c39e40238ae602bc03180230aea02c443b80651c3600423efc23f0fbd19ae25e866a8d770b3c35d4433842210ca4c2c04b0135236e0b881d491a3056c0cd48a9848a0a3a40ec0df14e5206e1f085271b091f7e16382ba8ecb00ac00b818684f709ec0cf476382b6067a3afc53309091d7622084bd089918e611f82c70579017e31c805e8d8b05643b1411b82362eca24cc4990d891ce624c8493093a296a39bc8e30d8b127449046c186260c4446d45d98916126424b89fc8b5f27e446889f4831f0554101818e89e705740c244f18782108a232c44b00610fb63ef87d5053a206a171c2e3058a0b021ebc16308c90f5616785d887a320744178171103d0dce27880b309e50d66105819c80f72ee40888c6e802711dc03d400d80c6004c006835906a20d4c661435980c601845e3834f179103ee1dd83d681c705542d7406983020f9a01ec3d10a6d0036009803d001a042c45486ab07e2004c1a983511a8d00f6006803d021e004c1f7806307fe1aaa02bc531090900f6030801314f20d1c01e8061151a0b6c5428a90807b0034030803d00ae042c0878be280af004c031806117860d4465b403d938e004c0308be311522f941f586aa802700f44e3803d05ee004c68d835b1a39004e071800d007a03ec08580bb01b20d1c032805700260dcc1ad8d011a7607dc03485a106b235021b9c10b0176019402b8cff1a7207dc03485a106b234f2009c02300260e141b9868906610d660a7898481f7018c53e40e394ee00f205fc35916f500f6030800d17c20fb40308bef00c20d1c01e83d307aa2fa453d8061150e0944548403d80c2036400f80e3007a04d45e5403d80c2018c5e2810f01b2038c01e8bb1150e0944009809900e6133405f80fb0eca049432c873881f7133433a875f024a196439b40bf8d8a19d4360403d80c2018c5e280bf0eba2f2c0a380fb00791d7600f813481c7018c34483ff0eb900f601e813d01c50fb60308063178a2fc41f68bee951710bc53fc531071128e626186fa8bf30b2c13442618c9216e412c400d868e28e40068a7f0bf20d341a98351151e34d464c8a8504c2160a2fcca3900c617e453eccbd06b632fa2fcca390bf229fc4548a7d001a0d1c64a8b8704c2160c5428a7694ff28e42fc88a900c629fc6928cb707e21b9a53fc5f91152018c1a88cb514fb0fb43734a3980c22a2c0308a7d17de2a3416d8a3904c20d1c5fc834b17d62a142c14a7d947209841a3806114fe29f45428a95069e03cc2c14a95868e29fc53e806104a2160a1aac34f06aa2fa251cc06114712a46179858294732edc51c8bb895172f845f1834f17cd29de53b8d2f06b634c253bc35714ed293e1a6835306a234d234ac1590bb517e652786950bf20d4454582611a512a2e1a3834d06a22a2c547ca7d16f92a2e1a88353069a00341a38583150a34d22fcc5f90d29))) (q (q (ReplayFast.packedGroup 6 0x169e39586bb09531bb44e8837a88370d9c254841a8a030b145f244a38e561d6a05bc5290a6611fa01ac035094602dc28085a68ef302341c1474d877a2b821bdc37b0e01061e041808703da020c00a8087004e132c0c381e686f7364c3a682770e5e0dea3a6c0ab1b26021c04282c905c614a43a647718e7e069c3b8475f848a2f923adc78b0b1e1e4a3a6c2ed1b151c465d587111752072c5d64711839a073c5e746d18a521d7a22acc0308aa303a35ec74d0ef21d6c38886bd0da11bde5e884a717b50b2604380850ded0afe043808505920afa37bc2c5057d1a0e0438085058e1a0a36fc6f718ce069c36f4bab97562f340e88bdc885f1324217433f898e0cfa6acc2cb0d9134a61648d29036a0932694c03102622c7a116c087011208b208bc315022e013c694470b86261c2a6abc58d12d9354e3958424930316344c045d38a4215fc0138087002a020c5f285d30849353e2c689029007144c12947d390061f4c07087a09a97294c22b4a359462163c51a4d4186c234f61c7863c9a7710dc5704d3990d6037c4264d3189d638ca697c4eb0a110ad611c81a7056934a60db81bd0309002e10b800a9a4b14f41498b9f0e4e041225cc019097134861208264896f132c0be89f68443132c226417386560f820abc0bb03ea055c01c81cb044212dc0b94d1d8a7a346e2ba85828603225c18080109a2b0f840288d709a1f19d4686c05107c10ac6169823b05612fa62238be89a1713242164d098092026a682c0c70196108a680c3bf07c133fe271862c99fb14fc133857b0a6d251e2938946816f02dc0354cfb842a071a67cc30f08ad33d667a89211262122c4944b6f92422dbc4584cf599ea247c248891a99ef16444634cf5891a125c4934ceb84c61742142c1a1033a0a140b34ce780520cca671c58d19bf164440c4cdb82d206fa66bc41702693356199802d01d1334e6ee810299a30aac2b84ccf85fe0e54047498b8a92151c4c54c7786ce31da584c3a11611333626384c5129202344f14cc9802e3322159c23b0565332e47a808d112533260168332998f07d4114416382c608440cd4cc1819a041265fc18300f208f415282cb009e099a2edc009001e176a04ac4c7012932ee1b88368997303140834cb7874210822d5c2c505be1f7c2d582f8996b038438d4cb180a60622657c197030132ae16382688f0314fc3c04c9b874213941b743fd8596326a1e5c3cb07f9327e1528d9499370a943074c4b8872145c2b78c4b08b1325e0298bb89917361c20e4c7380c62c7c066803098d7016474a4c67810e020c0f386d281ff0e6c07f433d872a0bfc19e4c5b85d2160a2f1c14f0bc517761ce81550bb9314e11c84b2989719540b781a503d1311626382310a1129fe53f83e697d312ec5f4466d899219b20bbc4cb02ed045e16381169883031408245dd88ee17740094c3f80a235dc0754c3b81b6391a61bc66108b930d616785829867090c1334be39b2e181472345d7877603741ec85d71b2d122603d8c8b17c6042c65b443583e207bc11581c6886710d421984888723020c0448390950324fc5404c2f82020ff2616c5270a52035a60ec443063e10ba000c0b9000111f623e853697ef0eec1ed4bf382d607ba077c05101dd2fc6295842e86ef0ddc0084bef888a2ef23c0c23d0f01229e45383671141074e0d381d297db33b462b81cf1a151d1e3a384aa977707745dd813a97d70c7c1e1838897d3138c21a4be5810a021c1604bb981122ee20d5c1ab1a0a312c0e78ce6835706ac0e581d1188906ae61d81cd19c5062e0ee8011031606aa5f0c4951255070e10481c280d301a41ba4bcb8412083c21a4bc7834e0ac25e2cceb18a6074468a4bbd898611325ddcdc90ada07340ec4bb182ba071259ec58d1761057e299815f1679045e11f8266821b0c1c1768639055901ee03d8117021a2f1a322c02b0c892ee6180803097632ec44594bb786f2110c18083e6976708c40f84bb185421f0259dc52b08990cc60268331088611321b2c213038d062e2b9818b06c9225e44b801094fb0414149470d8a761c3429d8a7d16752e8e10b819c972f2e5c4af470d847a1c3214ac29505192e7e14980d10a6d2e5e53581a713b929f62af8a7c972309041218030848f091c1248030971f2f241f88bf28dc300343704b89843206725c2c6c904d209040184b83938238ec4bd4b7f8db6157c4a3c535051d032606480cb0a6d152e2a1854a85bf0b7c05a4809881a2002201c8090806104420389ec928b28c440b840714851f164a2840f08261f124a2c945082a1f1a3fec40f082a1ff23e4cb7f128e10543e44b7f881210343e24a238ab61202404ca231006102c4f344038fde100c40447d592ce0a7c3ea4b7785361efa5b9ce4d07f92dc62a18547148926ce2a1854913652dbe0b8889896db123c5314b6b8936125c4734b638d0e15a24b0c31312c12bee504858f1409193632680fa8a97152c2a689a092c30c444f147cf95f6258414f87ce96c30f5c3ef4aa5954a094a232c55b0a6e1124232444b889600c2583c30b160d2d7618e838896b7014c1998b59805e06125abc2370a9a17221e4c3c90f010a8e151825696a705c444d4b51877210e425a4b4f846e0a6c3794aa58ece2252326caa511290fce12a864d07e529c653883da969b0d9c55945938b26199232ac4390955) (ReplayFast.packedGroup 6 0x17409080d7043207ea06bcc2d016e11fc29880d6829708341098c09180e03f434a412f8b8e1b12096c20b005601ba068c26d033d017660880d1025a306c10c8c0500ba0854603815900ea1af40c8405d81a204b460d8219180a01740668c010436303410a8c07055e05641078c0901fa052c059807d00ea02f401685e11c4e38446f28e05035e04bc1ca84a5032904b60fe85e101a204b4604820b180a08246038159002630420fec0cd180203440968c09041a30341048c07055e082c6028159029602cc03a80bd005a38446f281af025e12942538195882e21dc609412d9822033460080d103fa301410b8c0d0422301c157814b01fa01f403a85f5174a01641ce812d1cc2065416b41fd81fa305c1cf81fc81c703f423b80e30d6507f60a5805d019a300403e80751c0a371c5718dc5182211dc009859d001e09b41a283e90211052e066814b1801034600f802501a202d20aac2eb181503460aa80cd01a207ec1d0836918020e846098c170832306c2418c05182211dc488414b8296305a0fdc01f004a38ca0fac39d182105560668c0101a2033c54d8a9904520a2c1438537181a09bc0fd8447183607d452d8c07055e296c603801f004a02d41d08c13094e234a03ac1f3005605540cd8201183630440fe8155017a009454d8a9904da0924138846d03f603445ff8c170b8a304c2578075180d09c60aa81f304df00ac0ce420183fa05540f9802b09a2081c1008c0d180e09bc0cd819d0c5a130416e81be84df05540f9802b033607f41008c070962081c60684d102aa07cc015828908fe0672114c02b033507f60aa81f30056066c0aa81fd183608046038a5b040e0b7460641fd874607f20fac249019a0a1c0fa41fd83e6007c39941fb88f611f20fac12b07ae0b0a0aacc0503ee302410182ef181901d603a81fd1809030e139827518160bac606408f840a0fc423b80c280db083c71940058bd237ac31a85a1011e001403640ff82d2071a07ec0bb00662e92050c1fb0141029e0048c07068a11b44de40a189fe08a2037c26d033501860148061181a01d460380a7014216541d183a11822306c609846f05fe00cc5d28163050e09fc5ff8c0b022201ba030c1f9040e018203ac1f5040201866048c1b07461652023c2cf1b2900ce6088033183230546d28c0f05fa011c71a8d5d08aa006400b809117fe0fbc03a819d1712082c60d8061181101d659783ff1209011e60c8c11182a00cc0238c0d1816159c07e807517fe0fbc13888c9138622f207ecc19182a302c2b38c111b4a303c0198047181a09b471a845501fa2ffc6ae828b0032362c4908b2f171224a42378c1a81fb05341f780fd0b9618d407f8c16806730141378c091822306460a8da5181e0bf41a7847303ee357471a8033180611540aa831684df301413782f705de127a137cc1518320bdc2b882ef1816303413785671191127e1468d5d002e2dfc0824047808e3572030c4ff093d011e60c82170032066c1438bff04da06742368061002a02d41c98047181e13846058c1105fa0d2c0478631182e359c60a814f01f9138610b827f0b6103f61f7811501f9137e2368211180e082c60482191836016c0f989a509be065427086d789fe30620cac58b182d030e0ca85c701851b4e5ff82871819087e1a98c1880df0d4c047821f00dd1b2e03f81ff1c091afe18287828d7b11cc60c44dd8736305a24fc46f181e11541a5877509ba127a34ac07f0d290e161c28b088d6f1314284412797fe211c09345a58c6616945bc87748d6738d460146af84ca3654356c04f01d51a9e35381cf0396308a353cc1f039a3292352c4a910091a8635086a51082037c41d46a581b6037449b46a18f8e1e5c07087c288370ef420d469d97422e2c23b8b30814b14ec29e801901491a6e3d387b101c21e5234cc69908e211cc5c64699966a11bc59445a7937a261c0f744a9950a2bb4427415f82be060a24ec0d30265124625d8bcb09ce14221c8c3bf15e90dee2c6878685d30ee420283d8830f13240c34261877603741ec40898112020c0438085011a310c6188367024a1d120c4c3250de20f820c3c32b072100a61bd85a70052061c17481890d660a8425484c9075e1d5424a84150efa10fc4fb842f02de0c2c19582610ec10ba61bd8723092e1274248871f0e2e2a5c39041878b4e061c36b42c9864a34020c3c5a714ea0dec0448025002a021c04280e9095208b4164818713920a843a186990d421ab435386af024a31da164c015004a169c074802906f61a7433b82c9093a1a9406d86be85931acc06d86ca830f08b400a80250b4e03a41bd85630106021c01380850592043417982f7030e060436f8c8118f2301c0e886d28593005401285a701d229d41bd82c905d20bbc0c3869a8593022464480871906021463a82c9190e0abc39f873506ce1d12254c029095106262c8837a80530ec42d3837b0e5600a416482ed0d3500a63958029002a009c2d381890d6e0ec453a837b0b1a1af235bc5a70e560ec41bd82f70d37005401280e901061b5c35b86e30d361b4c15080db011a302a014c5a7015a00a429d84c30e561e2c17782f5112e160a3c5c4c3045a02b40558015004e142427c875b83022cb22d3c75b0b4e0ff43c989cd09861e2a3c9c08901060054339801105de35745dd478b8d720dea3adc683084a)) (q (ReplayFast.packedGroup 6 0x1b741c2865a84ff133432c427b8c1a1902138c313077203743054065859a0192137c0e107b908a622c876703f9087e52b81251101083e1078a6309b6299a107c4d509b22982106ca6514da134c5354209852a3932102ca250826202a101c20308121ff2101c203081a104c4f242038fca10143f3408b81161a9c61042018c8a20fa0fec23904ad02be56e80ae80eb0a44149821700e907ee16582ab15de09920fbc23d0e19016e25e805a83eb08ec33e41f382e2198430181cf90061162030c0610a6232ea0e6c9310397163449941c78b22163c49a41b78646342a0d7c48d0d2106560ca81af11e5022e04586a719460744656402b803200ac07541af91da065418688e28347098c41f41958d8223b20c9c637067906461898b4682cf032c5534159847a1e042254155859a131c68e414f8cba05f403640998092026208fc0db0536047c2e6871a82971a34134400f801e1ce40a5849b092a29620a5c739029629720a6c5190a46272a0a5c4530e722db20a3c02b002e0612097c65d084d04b62628582824f0c1c3a182dd019a26f414b411b8ae60ce207ec4e70bc9038e1678b9104d1035e213842d0a66160413440d58626115a069c43f166d034616583fd009e327a061c44908fd02f622685810c1d029e2a18918814714fc165823d07fa0a9464f82f9051e013c4d340a18142037406f884a814321a406d8976803f007c6268c3d0396311a048c87f01b625fa047c58105f102062448059010231b408c8bc28103044c0878bb480ff14ec3ce406584620be2003c065000d01f611c8171056a069c46d813d04ad01ee1df817280df14fc61a406d89960f9a033c2370de5018e26081b7086101861b885fa80bf05ec073826880bb14cc292828e80b301ec08a811d023500ce0638134803f007c68381cf19d1007e0e881cd19c9004e1658c9e801f16bc13d85d91409002611f8caa800f056c35f4003982213740198ba5000603f40038c0503ee1af402f8c18800f001c001821918361b5c0f98211180e085c60680fd0012003c2fb8cc6801f01fc07e8033174a01642dd8151182d002610c81f51835001e6088033174a087c0328c19000603f40198ba5005202d41d18c1b0b4a37cc05040039812000c60c400582c6184c0f740038052000c0028c0500ca3044237806d1835001600184731821000e00186ef0006019403186d1000a157417b8292800b000c0328c0500c62ffc00288671815001600182eb00662e940328c0500c6003c606820300b9000e0378005090601bc60d802900662e940018595072630441d080611826305c003861318060024726800e800f00cc5d282ff000e18c4730808106a609b40338dd3001e0a1c00f4005805200146028595130e300c00980091821004e0198ba50006003c00980911816047460a407582ce0672004c033174a00e431d83a1182500160378c1b005200cc5d28205001202d40028c11073a017a004c20500662e9405983930012304402fc35300bd00260198ba50006003c00486331b8a064c726406f805201b2033c14f02a21b4a02ecbff029a049a02dc44107cd007e7318c0c802700a407e8c0900ce0014608835300c601b460d846f00060414726855f07f23544298847f0fd5003e4238bff0052019c0028c1106a6305c1ff83f10d5635443f34005974a03f460480a30006083c1058209183630146038471151217a431a8c1106a60d0c00283e9020a211a004c02901fa30240368c1b016a30441d0800705fe304a003c3530ee9000e60884dd182e00ac0038c050006085c0378007180a000c10b802b0011000e0038c0500563034009800301fa3024105800981ae11b40ce4003981a007c60880bd00ba2ffc00985e30b9618d46fd8007180a053c1f880031802034c02d8075005637e43658009180e0d14108846d001e068c60d86790b161daa00fcc11017a01745ff80130bc6172c31a8dfb000e30140a783f100b601d400f8df90d96029a00fc0031802035454d8a9901fa3024105828508da035a009c007180a04b460480fd04da01745ff814f0056067c26f819a800f01745ff800704ea01f46064007800e30246088013183611dc00f80d680fb001c604805d17fe09cc0aa401f982201745ff80bd041208346038c0d04ea04bc2f14013800e302410781fa801f000c600802d005601fc0408c07001e304a003c0fd00ba2ffc0a78c1107e201d435e8006801f0e9425781c7026221da003c0070bb60d12001c02500063024007801f0025000e0018c1b003e00941078013816a000c1d18c1a801f03f40018c1b01a2301402e8bff1822086c606827509ba0642001c0d1180a01745ff8147182201d423b839d0006003c60480fd032a09d40a58c0c801f000c60880d1180a01745ff8209041a301c606815904ea023c60b400398220344602847700ba2ffc00180fd01ae030c604400398220e740688c0508ee01745ff814700fa016c03a8ae30b7a371431a8195035e30240718013174a003c001834501ee36e20d7c05d17fe034460280c3032b30441ce805d17fe051c03a807d01a2301423b859c81af304402e8bff017a007c01280b50742305c2e28c1281a300ac06b80d101fa0d6460440d181ae065401580d103210656608801f004a0e4c1ce85c318350646608805d17fe01f40a380bd00ea37e41f78c1481af) (ReplayFast.packedGroup 6 0x108621089228c8f191c352c58d12451a8e620828c8c8f1634210c48d12550bfe17f842105fe238a2dbc6470b6d1a5611e82a507fa32fc1474691847a0a94148436987820e7406383688cbb32fc14082928ca300a41178d2f0169191e1d985c88c5b13a423f45c98b1a172230cc53d0aea0f0429b43ab875602d21f7c26707de1aba140c23d0502041406282668c2f102420a87b28bbf14fc5808b608ad7039c2b544498a6211242e2833307c11726475849b1245171668683e28b77086c1998d00880b10544f74205840a101420688048b6f15342d6c497039515ae07280308a9b1644728451f99820a5a1f7c0c505250d0e1a18a7c87770ee407083ef07b10e0e06380ea849b0b7c12641d589de1a444c6885d136e08ec50482d30a9a27e41c183bb13e605541d287ef129227b407b81d512d60a6c2ef8b4283ab26dc1c1885d077627cc0aa8949078215d429e82cb0ce6046c6668a01034e0ac430c80970ade19440ea43bb84760b4c0928e390c3616141dd89ed08560ef46c443bb8cea036409f438390ba08ec16989e7077627cc1c1896b0b6e147c4a4862d04ae180470e8e390b7e04840d281a701e228040308be90b89147e1c1896b0cba0eec4f982cd0aea131c2c1851f070625ac65a86011c3a2b4c71c4383877627cc2ba853f059619cc09684e7023633344b089e3129228040d382b10c3215ac1c143bb8476153409283bb1c72185c30d85c90b5a10dc21c864713fa16ec50046918b1a23aa346c3bf164619d2340c4130fe119460b786511ab20d8c1ce467d82c6120a277c8cf15f513b627684ef016919b611d8655834e19520b4c1690389197e54a82968cbb0a6c3f7465b898e079232cc237035d19561b383bd024a2ab420f45cf85ae173a089c08b02261c42282c65f0a0a195231dc3bd1a7518de1df84648c6b341416140a98152133a033c5530536019a319cbf90222330a318c40d13bd18b6316896a801f003c695462d82e22522015c02b04d10b5e09a8033028e0022006c00d05ad12be00684ae8bcf00342f343cd801a0f32173c00d05cd030600680c0825f003409740e3801a038a0a7c00d029d059e006816688cb00342324159801a056207ec00d01f918960068dfe8c17003435f45fb801a325a2fbc00d1a5117d6006865c8be700346984599801a1662126c00d049916ae00685aa8bd3003471945e5801a2ee20fbc00d03ed0b7e00682de8bc700345c845e1801a2e12123c00d048d177600686248bb7003441e422f801a08ba2ecc00d1aa902d600680b48b9b00346a84031801a00c22e5c00d1a99171e660829080df133403745c593c627b44fe885d0a9e10dc22541f5887207d22e1c68116c516f62668ab08b770d8c1a24433888e10ca210c48d11c90c0e18184208153003405445b7964e279a17ec2fd0bb916c626486728b5f12fc33945a5898a07922c5c58b04d115b62628672891f169413440d58826037406a400d801a1c0c2c686fc801b00341f9c2990ae1019e07b823707e5003600685af0dc100362b8848f001a0aa415580930ada1d443a787290e2a019c351456d891e0aac37286d50552024c2b686e70de608dc36c456d876615b2247c57106be1bbc15586e1062e364c1d985b10ef61bac37386d90df21b5421b848b0a9e08dc5708d4b0c020c2c24782548b631db43bd800d07661d441de87530b62271c34445b1876625d436e45af87661e222d2c53507c516766c2852707c5162e29a83888adb1ac42c786b489ff14d413344e7898e01ba247c0d907c901f632f86671c3a16dc2dc807c86d70f041b5443191d224842478928816f14cc294852f0a6a121459f80b684270dbc218821519b503fe10980fe89c313241958a8a85d3037417442d78a7a03241ef82d689bf11140ad844c893312645b58737123d1266498849911d113760468002872b151c1ca44d38df615e43bb44af9a9a0e221e7c58d0b2228721e6c5750a6e0f3c1e68030895310542048806893f2e3c5fd449d880a202215cc2b90939125616282ba891334dc68884a71a6511f65a988b288f702843cf80e10fa111de0b28a4288e3290c2c78a4688ab0234615420f841e11543ee84050fb1115620384131341083e3eb8995081a2662106c20f041903561898abf01a9112e07083b9062629c221ac419086e294a20cc48f086e33e20b9c1730a6219b220bc01519cd100e25486a510da036c4bd43fb81da086c07442b399160aca000c13d000103be6bb80ee87f30efc1fd43f18fa634e406e80db12f10e961d286748123024440b43ef9492095a1d2c62701e103fe29485210a5e14d407f439f8a6614a4297853502d2296c67d8480873b04cc1b443958a92150c4d142498a96154c4da41278492049a1c8c53d07210e4e25d8c9a8003052400040c38ab6030a02fc2cf00bd0d666f08bba812b08c404a4339898e0ce21a7c4bd0be50d1625d8cfe84370efc68740858ae6148c295848506e5008e2b9857504362d9c01180c100522e540428b05173a10642bb82ef0af6020c2bc859903da15b43b88b4a868709245cf433d859a10d20c5c57703150ce61668bb28407080c2014323853a2dda18bc32510350bfe24d8ab485cf0b1458f42d7809e3642161c0e901da014436e421785ce160a0d0c21703410ad60ce8987088a1132157c23b0cfd0a261df83f8850b))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc6f38267010618f418e856a82af05ec0ba817d005a0b2c0ab84cd04ea03941f084490a4e0f0c2e58d63015613d423f427589fe0e220abc02d0a7e35ac29683e0821705f429f823103c61cbc24c80f31ad500b603b810b059614fc08d810b049e00b41fe874f04061d7424c8bf919e60bf417682f71a5a347c0ab8d1302c6340c3c4827508611e2667b88c88e9f00b40fd471d83961dea27bc74f11ed0bf608582fd19a2080c24c878919c61efa17ec4bd0ae619ca085c0770596042c01582fd03f6080c16d84f709ce1e2c2b6ca810f3113de08581fb04060b6c17e82cb0a7e13dc08581fb07fa075410182db05fa1c742b6832e8e3b042c0fd820315011bde443871d0f491ac602880c88b331b143df4335812a019407f873082170114668820305b60bf4165853f09ee1bdc66882030a7e0b2c17e82db0f360cd412d8a8104c60a9414c81d508f61da42c18599098a120c17f8c9917f2042c358433580a613dc19a479b8dee334410182fd05961e6c26184c50b760cbc11f823d150207523cdccd104060b6c33946f785fa0b2c29f84c7093e0aac10182db0b051ac610187ef0fd21f943f1898b0b85127e39586b084e7129c5f38bc9093e09cc4cf446f97b22f5c5e98bdb17821bdc2378a3c8f3323ac2c688e88f131e243cbc6331a551d5640a86f38b22204a19acb590669184e3098dad05f10bf603b82fc8217042c21842fd85961e6437987550ac6080c3728bf905b614fc127802d07fa33cc17e85ed0b6230fc0048797038a344c0ab82f71a3d0bf66798b2f1a6a067c1b98d031a9234fc54082fc805b1e643aa856304060b6c01684610ce51e663aa856304060b6c016832f071b0e34339402d8eaa158c1018a81119d006e016801b01d51e5e2658d6a8f2716442c6895c8f1708fc0048afd00a20e0a0f5cd2b1986340c13981ea8f130b2c38b823d0e89075e0eb8b328f0f239c3c1c58f11d51bde37b8bd486b30d6417c478180a2014c13544a797ea2f7c2538bfc869324fc1a4477d8f7e102c4854277854a1a0c13b477b838e24c22c5c597008a00ec2c547778b1e287a3bac597008a09aa3b8c4c903c91db616586131a4211a232ec2cb07fa08f432e476b8ad6099a3aaccd1038e1d523b3c58f172d1d8607b890a8eab33444984753917603dc47d474584ca099c0278d5a81a70c940698b2f04c61d123a8ccd10f1917b62f6826a8e9f163447c474582f212ba0a5cd8d01f60364185814a8e7f1ba407847398b0229fa196cbeb0b160cb42f0445782fa1aec16783d504ca0c6c19485e2858310e422b8b070965092e12581b500660b0237cc3e50df205d42474737834e0714623473582fa0c940a747338fe610243f147298f3610243cc472384a6143c2b447218bc6099238ec0f7111911ee6d681630fbd028623d80a11001172629485c88d93165c1a68be688630424661414f859e1b240a7806d0a66017a17fc2ff086109262a38248873f14841cf45af8ae616ba15bc29b0e3903fe15b80fe8e3f0f0c5ae41598a7e0562357c23d0d5d16ae34185aa856b082c15a45f7963a31ca0a7c6bb029d0afe15f85f68bdb01442f647179972041c121866e8e2b189c27843a387460ed2386c53f00be2d02381c6f907c11bf6207841510091bee0858cc283d7344c69581eb1a051be619383190ad6172c1f146f382f200aa374c62b07fd035e01480d68dc7231c14f87bc81af0c9437180d686eb041c65c83c507c50da636e86e9078232dc1b4831906e91bc64cb84130fb5034e0bf80d28ddf29141de8a568dcf1634440449d893a288420988068dcb04e40e546df818e0b0a355c325165519560748031063212ba05bc521016d11362a2844c8ca328ac20988108c6f031c00445cf862a08fc2e742b98572189c133462d94de227414f87a68b9314d41218b728b77099413381470d5900ae120802a82730ecc09c44df8a22116a126c2c5049911362a3854913390e960708a4a827304e4355436986d21a221cec67515fe16ea180c4cd03c904e609c81ca843f087c4ed42e3863e09042b541398272131c62284e90ca1066e29e8636827317242db81390986066c5964139965a113429e84c30e5a2ec451c843f0dbe16dc09c86e709d22c2c17185b70dca1634459883911b224bc47c89191136195448642e38a7a1cb41e08645073904e629e84c30e5a28e41968c1d165a00a421f855b0cea0e9426f862d001a04e4275852f05c60c0226fcb2d098610fc51184df03011bae0768002889b11340e546e78a12184c241444d889a17242b185b7096e0ab43594655846e1952226c5c9165a130c2db844d033705e40cd85d50a4619ca0cdc6131a5e066a226c5c9165a10fc6d383b108991b962c688ca8dc705e40bf85cb07c106764de819c8193032407546e18b7227ea36fc32b085d1b662b18aaa8daf177421346d58cee0c94369cabb06c11b463148cb706e91b2e3e0858f0f791b162c687c08b6f16dc0e5c59103951b06213853107c1035e014842701ae110c222856a83d31494299852b0a6214ec6208074833b067410581e88d7f15144ab42e585ca160a2dbc3b30b6e1aac1d68029087e02d42ae84eb033212022e0c55f185d113626188490b82113235ec3fd002603942ec46b58bb2110c0fb46b380521ac662280c100c91aae2c68be111d51a9e017801b0309) (q (ReplayFast.packedGroup 6 0x13c00589c302a636dc1ac80f902f2275407f85230a5a07ea051c17d093e03e2037c00100160b2c08183fd0146157c11e806f02fa058c35787450795058e3868d0081470b2c00080a305f2002c081855f047a034400983fd0a7e058c149815b03aa2e8c21f83910191075608183fd0016157c000823d02c632fc14941638596002c1fe855f047a034429f8745077e34043938d6108be0612051c00b0206157c11e83fd00020bbc0b180a31a0201bc0be870c82c7157c11e80d100260b2c29f80c90e8a275a081c2cb0002040c1ff800a81ff03fc6804153859614bc1338db706b20bbc165852f04ca148c33c828f0d2a0044080815b130e17ec51c41038dea30cc72640f9893203ca061cc990df62fe200ec7931b45000617b8000800f14cc110400185560a9400581eb04c6077c00385770ae614ac6ee810303ba054c176801101f200740be867b085e2ec41c581d9000204ea00ec25101e615cc2bb81d506960e14113400783be16c417681df03d6098c12d827705560a94005853f04ba126400e88d102c61d8c23d82190166156c0ea80c30cea16bc037814700f2001c099804b01e221dc17e82a705010076155825d0932077c0f58263054a002c33a84ef0ce601bc0a38e4d05da0fa41c38629026a084c00e425d8762077a00ecbf91a3e34b46818d451a8e330c67080bb072e00720efc1eb04c6002c33a82ed03be09742bc852b0d2e004212ec1eb03be0aac165853f0b0611843cc8a81127e0d541a441df85da077c2b9857515d600420efc1eb04c6002c33a832f15820bb415582a5059614fc2c1825d09320ffc726862b028e04340ef81d506920bf212ec53f0596160c0f58263001619d4560816f05560a9425d84e70e7e051c09a810d03aa084c12e42fd9a3e33846898d2d19320004632425d865e065412e8c9318be04f466c4213842610542cc42a78822105451a42818eaa12241ab84a684bb06544178829106619344164213920210443df41fb81d6031420041eb854a002c16581eb0b9209a20f5c2a500161bd41ff41db8f8a253c20887ca827331043cb402d887e07a2005c2cb005a162c0fd813900a6002c13181db005a0b2c1f1852d078616945868332827304e401681fb0596123c005825d03b614fc08d827705560a9469e83ad070a0ce4153828103ca2c342b58503060a07ac0ea856105be0c7209cc00b005a0b2c24780e703b614fc1528d59020e0aac16d85a503ca139c04d82db161a046c17b82fd0426058c09c81ab11310bf616d85030a0e120c17f821283f7002c01681fb04c60f920fdc1db001609dc155802d059607ec17e83e10a4e14b429886730f32140c23f82ff06910c762ef8482849b0bb412642fd80160aac2b642e389c619f45f442d7960600445608de0849b00cc31c41fb849a07ea153c18b05d60042140c2cb0b4a2c3425c427589c610ca12fc7bf0ec22322126c4c3088a0f9a0fdc4c307ce14cc22181fa8427319468f8cf31986074437b41fb8ad609a20edc00b05561c72005c2cb0eea002a060c633023a04545e4400f99820a32005c0c10ae600b4165825f005a0b2c0ed826b01ce1cc412085330a5214d41fe8717062a356406085730a7e093c0fd875d0932075413a85e5049a084c25f80b70016188c17c81eb08c6003a13ac1db0e6214d41f0802c83b7076c01680c10ae60b2c12fc4bb03c9076e060802d0596097c13a8053050209cc0ed82e284eb00b412f80c105960d3c2b8824d04e61a9c13a856b0dba0a9c0ea82d71ae9097e060802d04be0934171822d063e1af2171c5af16b5097e016825f05030304126c5730a7e05662608d6a8183093418a83fd059609ac01680c104e61cc414082e303f607542978241038a14a429a8717049e002c05b81eb05fe0562140c02d049a1cc429a83e080170b2c29f876d00160be2126c0c1050209cc126802d05960bf402981db07622d6a17ec2cb0502093401680c107c21b74293852d1b162c3415385cf03a90a9e0f58a808503093401680c10596004c072828107622d6c586831f01e600a42ec4281805a004c072823d049a0b2c1408b0d1472148c0f18a7c8503030401683e10a4e14b432e80a2849b030401682cb049a014c153827303b603041268b5b0ae20a02153c24d005a004c07282a708c20c7c2ec8673005203ca153c0c1049a0a9c5ad8281893203cc1c6424d805a0304165827501ca0f841e1825f04e6176412642738d061092126c3e10786149c2988d8b0a5a19cc12f82cb0c26121438b827501ce061424c84f3099e009c55b83a7049a07541b9893f04e611ba12fc3e10a4e0f0c298852d059609d412f80e501ce14fc1a1815b1ac60ed42d8818483c736a44c382f882b3056469541db82f203fe18f810a81830b2c29f824f01820ff4398831504d60cd438b852f0482078c0cf8d6b00de01fc0fd82ff03aa07ac07f81db001d03fe07f808e83c70b2c060826b0e620904297831507fa01bc1cf81e30132079a0f1c5330a5211a424240ff813203fc0f340c1893e00b4060817d059614fc127857105fe03cc6b581df03c6023c6d4878703d6003c140837483d7185c3be400f801e056631981ea82af1644371410b8bc61daa060c49f021605ec0ba817d005a0b2c0ab82fd0af2133404784171992172c0ac86130182120a17ec175005a0b2c29f8d6b05f2) (ReplayFast.packedGroup 6 0xc341ee80dd0f4d03ee003840f0766355a02dc0c70252001c01580fb076616342a485690d0e180c65a864310be2194186805a81f716341d9840f11d5031e094800700561644063899712c6214c07089b30de215a434386030c8603ea063c1290db2001c2c889810b221b9c015858d0a9232d42dc868f018e15a2094c129064a1b02094c129059a132c59d807e825304a40a7c0070c5904a603b81290396001c261853b0ac60ab4112862082972cb40e54129800e00ac2b182ad0d8223f46958c5719da345c0e88d9f0f4903ee38d8255151a265a071c56307da1f5202dc7a3109e1dfc436401b8b2212a44f5840d0fd9001e02d80070035016e00d805b059e09a40008339036e026202dc58d0036038c0a780fb0036038c0a7806d087e0ff402d82cf135a132c1ea8299005614ec2b486870c86052c68d81288257197c09540e38036000439a80e302c7163407d40ff8c7a0cf2071c30b00361aec00083290636038c06c845705320ff425b89ad005615a434386430e6a16341ee805a81f7337c209805a80370ff400d40d38b1a028e37e868113d1006e2c6801a80b71644519401b81460024069801b01b20c5414c8577005620e446589030f82152420985690d0e190c1ee875704c20f64185890d12320edc02d85b10da1034e0518315001208fc13985631ab2039c00085f501a60b242b086190499028e1398563002e06dc000406f881e03ea00bc58d01fe005c03780a282a7104c2e140d581aa104c28585c281af16442c68aab03b2031e2098818814716340e5892311f2232c2a487c10d1a240c20985c30dca058c210406f805616340e5889b107223e446c875d17de023404e8737125d00ae3ae86e4802f005c11a85290486035c0df802b018e0b2c083806f053209ac2f68d09124220dc47b89011132097c189808d184d01be46b806f02a6240405189a110aa24f44c882710fb9028e48587bf014609ec15741539452203c51d887502a609ec3ab406f8b1e152c2c482d305fa01bc4d089911332083c1dc8313096a10e421b89af135607d625d827483bf2834046894e837f035c49a413385c6126206bc02b018e035c0b6858d000204cc0df41d98b2228cc2e183ce8267081416583950396240c47c85c302661b920dfc5910766394206bc0d702db163407fc7c1053e232a06bc3950d4a163421082050ad21a1c32189030b86219450987570ff5031e00b80010a6a0904381402b802e14cc12182410dae000200bc02b037e031c00b85f9000203fc3ae8d0504a1031e0df802b002e17e406380cb00021cc406b80ff804235741b040d7853203641ca875d0dca03fc596842301ae16342c886ee81ff1d7400083b3053205b407f41bf9ab200aa051c83712160994480402b8056028c2fc4133888e2fa424881be805700ac09984f08057000401583b30ef506360468c1e82070b4c09282b2805700ac0838d9b03960b8c372858d0f8220e448c88cb121a040c46c403d892e24ca015c53f0ac200f42ba85f901b21c540c681d905961cc4015801b0532114429b83b703be242c48088d70f7e101c10941df8b1a1b941ca82050ad21a1c32183d9138228ac51781f51335076629f85f9031a3424165810703b2046c67a825a83b30b2c29f811b039506362b0803d0bf21c542ba853f00020b2c398802b069e0a642ee8b2b0ef605b606c83950dca07ac1db80d78b1a2aac102859f0ad100f62fc803d014703ac021805106c2000201ec001007a17e42b08abb07660004073853f19ea0d8407983df014619ca01ec5610a7e000416580d7007a00ac2ee8b2b04ba094206bc001070217e435580d7064a03e402d816d031a072c3a8829303b208340ef843d08f219a4338876716410e062b0853f05960e0401e802b03890e0600086ab064a016c0e58250807b15cc25e844100790d562fa83cc869f1104358805a869314fc2504335906e23dc0468898847714143634213919223dc490890b120224b411d831304250c7e1b38380863b22d414f87aa860b0a7c3d842fd945221d44d48a3b02ca203a0dfc1bf128200aa174c3b300010a9e21c843d123509963ab87be8217067c3b18d2080bf017c167826502ea042a149c2931342153c4d542938aa2154c51f40ff853203fa140c951011a284212ec15701fd040e07b810284b7097c47b889908aa20da128c899122e24b441b890b1192235c33688f68207049465040ff81fe164408140ff8dca11342b486870c8604dc2c880ff04a21bcc40683670fed0946128825b04c221ec1b3886084b728b41b38a0a81ff03fc400880d0fc22a743cf40ff84a203fc510826110dd03fe1de80ff083e049441a4251946e289c17488728337039c0cd4227887212ca109c55316a101be0378816807b00f41f341fb9a4e1b2469141eb8c4e108a0efc9d310f228fc52689ab142a19b44aa41dd929e2834046886a83b3299c50d89b11486256c43f8a550cda27620eac4b9060a114201ec3050079003e00782bc80c30694030417d8a92170a07fc9bf01fe0f620b1c4e3088e2ae20a9c9cf101e26a41578a3a820712744a240ff90ae26fc06e87e081f3039c05440c98e1e069c3a440a98b961c0a051c0a90a6d027e2b9809e80df28c44d8847710fd002e2e580c8800301dc000800b0596270c037852f04ca028c08182cb000201bc297826504ce))) (q (ReplayFast.packedGroup 6 0xcc02a80d511b2072c41c82cd098e0ce40f281550246334c092891881ab14f458081ca80ab03fc06a858d00aa23e441c8903125e038438581910dc2199a06bc24f0626117433385b9022503562c68033024e035c47c8839120603543e040d78b1a001c01984c10ae6015416681e501f500f621086e5007a01d62718c4480ab04a4000858d000e01541d9803d807a248a02ac129000214fc2c68033059a158c17480751ab2023c247809900aa0da46cd8591079e1e3435c8a57043e03e41b3802f06f2337203ac12900ea0ba41fe85630b2226cc06b40758b1a001c03a82e90251049e29e808f8ae6056202ac2cd0002123c07383150d0603e4017824b036a0afc17581e6806700cc1fe85b701fe1634093812b16a601544a681f30d0e0f3c04786670b72094c12c850f01b215a433a8a13081a1fea047c6c70e7a286450b84bb0aba023a02ac03307fa03fc2c6812702562d4c2db813103e61a1c2c880550cca199c2cd85b91c76094c12c850f01b215a41f2868907c60c2c1e28135064e0ecc3c7888114ae276c32a8acd06ce1d0c0de8a68826b19d401540558b6e1b1c39e845d08b20c2c187850b1a0215a41f0852700aa0ecc099ca45081a206202aca0700aa27fc25d808e82632d4c2db88450f2604c433385b904b2036c3e6413188ba0c3c1d9894a825700cc1fe81298b1a22ca093c8b30b6e049c5078865036e104c3fd41278b6e2d4c08986070a2e117418989028227100c12c40fb945620443288176811f14f439681f48067001c2b1808f006600a4372813301f616b407fc0070d4903ee2238491075500ce2b180ff059600041398033000e1634481892311f2232c07d87c081ff001c2b182ad0b1a248c4598b5319d903ee209817c81a70c4c22e408f811e001c2b1858d124624ac465870701a622cc16580330001034e5a986588067123c07c801704820c543b4810d03720dac0198cb70169031e15b83d115bd023e0038647135a001c2c68923120623e40a987c080eb164452f406d858a08bc16f82f880d305c4449405d820201d202dc2450a3e0af202ac58d148210245014037826213c2015c02b081a10243f8402b880a202a00dc3bd18a5001e00d805b00aa0c943558da107c2149c298853500da001c58989d5016a082c17b8d24800f006c02a832507c214c4355875d00da0f14293802b0cee026436e8b2f0592016c003803701d2310455d8019038a16442c6895d0226206202ac01b00560ecc0b1402b8036016c003853b00aa0c9416486771b420f8459785270a6214d41e2802b01d200645d182ed068500ae00d8055064a0f84298806d0d56016c0158b1313aa02d410582f7128d00ae00d8055064a0f8429883e700da0f14293867701321b74597875d00b6001c0158037011e0a640748019038a06ac0b4405580360ecc003802b00a900de18381270269006e00d8037099610b431e82cd0eba14ec6b58577025500ee5758070806f034c00d805b000e00dc4ea8b130b2a0bbc17b828d128e34541f1403780ee001c02d875d013a00ec29d84c3165a03fc09781290f9203ec046813b00b9006e3ae805b0036132c4fb80c6803700ec003805b01a604bc01b8b2d003500de01d800700b6034c097801b0076001c02d875d01a604bc3e4812901f6023404e84c300d201dc0c582f3033a0c2c3bc863f0aca16d46288c49175e313c62a8145017600dc1a883eb0325034e069803a8257132c1158bf28077052c01d4055967a028201dc03b0395003e12282c505ba1d0c1eb800e807700ec02a875d05ea0bbc0a7405d842e2ef415a805c81ff0bac178814e807701543ae805b0a7600ec26582cd045603fc0f785a7044205ac299852505ba346c095403b8eba01540e081bf0386027401d8793000e00ac59e8bec83830bdc02a403b9656072c02a82f50eba14ec2618d1b00762c0c1418b0c837f01543ae805b0e862c445928445084d062e29d85831a362edc0c5417781be06fa02ac14b0eba016c06381cb000e2cf402a8007098614ec396802b02ee05a20cec42703d21ce20bbc09d1789015602a81ca82d305a42a186be80ab130c003853b0eba01a403b818b05ca01520b4c5690d0e180c2c687cd108a250c61d893a80d30e8403440558eba0154179814f8986079468e8bb7002104be33a821b077e170407440c789960b3406381f081ff0cc421640ef85ba0d92063c0ef018e149411040ef899610b40bb80fe818f1d0c0da84cb024e0b143af82dd048a14ec0ce812b06aa013421640558eba016c06380ef000e03b402a84270a4a14ec2bc84cb0a6205a4261809d0056076202ac58109961d7c04e842700ee149402a8127025d03be21680c781de132c06340ef800e03bc0a78b250eba016c01588fd0382071410241c1964a1d0c22781c0840b007c3508c9883b3007c3c9414f8986031c47e8b250eba130c29d814f0e5a07120a7c1ab1b5d04a63948415081a216a07dc733082a18c2063c2cd0c7a07c2050c5630b2229cc55580a1037d016e0a7805b0252353a02dc0fb081e016c063858d0766263a0dbc0e1037d03ee07d805b018e2cb401581b706162caa0dfc50d151e15a20dbc1b70d0e15a42878545074a21420dbc64304de208207dc05b000e16344b3405b80b603ec003881e81f7001c02d8549018e00ac07d85690d0e190c1d988a1113e) (q (ReplayFast.packedGroup 6 0x1fa074c00107f5032e07680e901960f820c5c00b007a1f3a0c2c8291146036c3d8417d82360ddc2c1417b855a2c3a0bbc013054a26f4351416b92160a744524019803217fa09dccef1a32074462c4129860e1d0c0dd85e70e8604ec2588393025104ee1628129097615cc09d851d0b0504ee09484bb06de04a427287430376179c18341299b261c7208cc001113e04463d6800b053622da087c3bd08561842064c09311bd01e603c8064818b069c3a38e46818700ac68080a2817b130c54f84410922189203cc00105590176029832509e5015e0b885ee804b14ec012403b8b1e2432016c7a50f561ea43d787b514a21eea013c0c3021e04645e440258992160a00fc0c90f09005600a80270e561d6a005c01f0016009400a8299007600041658d5d0d5e0c941b0401f803e1bb4005c299007608f4005855f00ae14b4295857b19fa183c027802d02f205aa016c299007608f400580570af614b40168177047a157c2bd860f0a5a14ac67e804f00f2121202bc02d001600ec14c8057087e07dc05e4057805a002c2af803b07fa034402e8349197e015a02ec03b005a002c11e801302fa0a640d5403181a205e401881f6805b002c01d82990325002e02e8299007608f400980c5032e0ff471a8001059603442ae853f022212dc0168a97079a002c4c2852d0ae6134c1ac8b0300e1044614c805d0e5e007c03e40d586760234630407d92461634490405d8532062c01dc03b1b260a6424f8b3d0ef501664de8ba3057500c629d85310a56110c018404781aa0fc2018c55f048e0174018403b967a00ec0bd8047030900ee01d8185025e03b46c983f111320ec404e8003106e023447b403b82f6364c03e877b01da0fc444c83b102220274001803b0766080c03b8059190a04140e8864518f900ee261853b0c4215cc2ba803a80fb05ec29d8d93030a130c09480770762027444c82990f7e22c441b80db11ee023409d800318b61884620828d137a393c03e41859b261dea0bdc01f1b2624820b3c777143504463e587f901da0fc404e84dd0f41011e2ae8a39165a17540298cae804309142e382bc803f00842298047004e005400f811107fa128c0c2404783320644010823d0532066c02382cf0c1e05ec0ba816702ef05dc0ce41ab859e183c0bd804702ea059c11e819d8e8a1c620bbc2cf02ed066e0cc8191004208f4229829903360b2c2dd419b8aba0a220ccc191004208f414c8001002603140cc85cc801714fc11e853701a2002c009419180420a640c881938abe08f41fe80010596078c14782e10e950646010829903170ff416581e300261a8c0c5800082fb03940cd40c58aba03120aec49f197d04d630281448043044400f88b1026a044400f829900421efc0be890101be1acc44c817108a6060c0768abd03221acc25d872d08a605720bec6b30f7e114c0be8191801e24b446b8899034e05c441b80db03fa181c04b8acb076223da0bec53d09761cb40aec15d07660bfa010c1350532127c09a8299003e04440be87bf1202037c44c817108a6060c41b80ed0322008444c4191957a12ec0c8872d11ad06460fe82290c1214442d483db06220ecc474417d8222007c14c883711321efc06d817d0043003c010417d8a7a22640b8811b058a235c1148437125205762ae81f4804324b401088d6826b044400f8931038e04462ac8ad681df1ebc18987b0811705f43d2400f9152157c007408795fe1c7a041c1ed03e20574077407d8e220444045402182e201f200fc0210322114c00a8027030a0ff40c884530042005401381850156020c04385b7026a005c1d88233003d06462b2802108a62cf4165823d053216ec2298021167a0ff4068818502c232fc14c8e350002004c11e82db0e4e3104146818b85c217320c4c2e1016905f60b887a6826b221415087a4818b2b6c0628a7c8043008414c849f0d71008609a82cf0532183c2db8021099a19cc71a80f2804305f409a829908a60b3c3078e3500021abc010836082fb04d4167829902ef183c0ba8047009e02a400041358532127c09a416b82ce1b6a0b1c2e305fd054e18288ba81f703ec5c3414f855a2da2071c02f1551035e0c18032807b00f41d881ca807b114c01e406f862201ba01ec03d039600041a3858d02a500f606b803d002e0f3c24d848d0dca060c62283b309c6278206bc0d7007a0f3a06bc03d029e035a03ec07d0d8d035e0b180d7007a005c0b780e3046e16343618a1882c7005c0b18be9068a060c0d9862482c700f40a780d7007a005c0b780e3046e06bc2c68a1681c716344c940d7807a16344b9403d81ae005c01e818281af1634071858d02c6005c06b81cb0306049c166823102aa131c0f2852d05ae17441c44169897232c206bc01702de035c48141638b1a005c2b1818302c629cc09382cd002e08c4263815503ca14b416b83e082c7158c53989f512f6170c1d9896d081e25ea0acc42b0835055e18983da82a70ecc475414f91420a7445c414b89a2311209aca770542338a00bc01700660ff459e40178066055c00b803305320b3419c809904d618b200bc033053218b42b18273062a005a098c3e30b8a33541f0412b847a1722094c4c30311048e1f48248822718d434440ff88062b3a07dc34d16f903562c6840280ab08dc11c88b48067001c0198055007b163401e40558b1a) (ReplayFast.packedGroup 6 0x8c15588a51056036c38d86070a2e10641d888ee820f005401dc051012600ea07ecd93021102c618480b103421252077cdef1c6a07c2073c7650345038607b833b081632f465c8c94819f0b3419f40cb914e22b2015c5910b1a04cc1d9802a8117254c08b81d680c322b437286c680b3061406e80df103d015646588b9117e230c44488c509b60562011c59900461ec402c87af01961e9c04587b71b0a15042aa85570ab21ee43d987a9086e08dc225879480471b2c2cc80590f5e0d7c3dc80930f66032c04587b700aa008a02cc7c10d8a1efc03087a500b2364c3d44061829a361202cc6c50f7e14e42c78051098a1cb43d582d30f2a032c3d3808b0f6e05c405b8adf00b22a8c30087bb0242049470e87b500c20ac2065c0cb0d8a0aac3df40cb8ae21662045c7c1002a163c028405580aa024c3d94055898e0152011c023011601561be854f0f4e114c29c8d9307661cb402a803502620edc21a408b88a6022c3d2837d0f4e1ec4077869b0a2a015a011c37d0f821e9c3ca843708a612ec26387bb0116136c573802302261ec2064c7a901b62082018c031087e07da062c50101cd003e094800e805b033c01640b9868e07ea056c2cf0df102561a381da80a31ef40e680c5039a02e46c988c7046e0254484855301b20a6c38d860100a224541de84b30c1a03dc13c867f0c9636142aa8933124e162423a83f680a3073405c80d9049e03b46c988c705361c6c300860d046e0254484867f05a22bfc36e80ad1266014416982e711a902e605c8d93118d02e641a80930172031666888ae8173242407b826d053608dc15b80db0c02182430685850b5219fc3ab82d111fe0f8c34483750a6a2454636813f05e6048409282bd11a9025604981cc804308f4147829102b600842fb403591d602e43cc8d93116e000444f88250f5a0adc3008e1d0c0e145c00a835f11c6239421b8ae1076e00d4445805706160ec41f08194806b1e6447580350a72131c04a81a505621cb44664035806a1e6406282a9116d03163c188e7002a1e640648001113e03143c188e7019623940b7803505322b7c30088e3086e2b841db80e311ba0ef447083e107622bc419940cb86be1e62062c001113e00d406288b70f321eb45a780c8818b0aa43cc40358f0e032c062803481971e64384879911ba119c46f8001002a209444f88b70f5a1d9414d80db01ee17440838c6c818b1c243cc4035904a000444f80e107a61e6427d816f0ac622dc11b82570c12161406282d100ca060c1008453023201146478145006a2ed2062c001113e2094070816f046e095c300860d0f3204443d6867f1386237a05ec163093102e62c788e6812f04a416e8065001d00fe0b884390472069c71d8a7b154a181c300803f012e15bc70e88db03a612ac25685bf017204f41bf8207073205247054059847205c471d86070c0215bc70e869f0b0e2f1a010c23f058e15dc29f8059050e0a2c1e48020815b1b7c34440ab850221c203bca9317160d345c0407187e200f439d406d825200f2025c3250cee013c06540499bea0042016c27d020d008e3e087af0f6a05643dd4015898614ec1d88049153e008c2bd8c5b0029008e261853b0b0601b401180710a11005617984c300920ec41d98077075a02f4025853b008a0bd424f80010e5a14245d880151aa602d410c864502be0824016846b0101005624f84c30c8a057c14a815b171200542f94077850a01da025c4c30d26012a03bca9f0605012e02582ef05ea01b2025c07700960ec4003407785da0bcc036c53b0986346c1d883ad02f9012e1d98001008601dc59689290092012c1d8822500fe027449689351132010c26d813a80972cb41d9892900020124268804b015602cc10a806d012a24b441b88b10f7e226446b8043087a036c06240ab80922cb42f4804b815602b427c4049876201242618509045a03f2024c0bd0882130c5e5822d0cd6139405a40098092012c004411d9252242c19d88e8822b227444381711181042e23e892281f32dbc587408b81161eda073c2df092903061d78000816f042c00682990ae21efa014c3f10dd5003600680930052010e005862d11620c8c464402980160a641658043001a024c000829901ce38d402780b7018200a408a85ab07f2064c005838301e203e414f831d02a6159c2eb88be81f3245c48080f911ad045605985cc81f3175c0928115023a2efa073c29902561cc205bc00b0de9010e133826b048638d47268080801b039c1f98043021600340c9800b053223244858935120205942158917016e19bc3988d050d59039e1f980430532002c38b80010596042c0758abb01ce04e4014802f1b6e0ebc12f833502c1039e14c82cb0002045408e80eb0e0200bc6db8ba7075e0cd2017c6f901ce03e401781750e41010e08583f300860a6c458416186ea30a2021c10b07e6010a085c00b02d90036005816d07e60034021c00b119100361f9800b05320a6c14f8929052622c412f87010596000438b810b0ac2010c00680eb89fe0f8a006c0e701f22aec01781a906c21c840b0800c80870fcc14f829b116224d414c800b0e2e0004165890b04be064c48083b901ba1d5c20381650c8210ac325891707ea065c68280eb0f02010c1b0419798e211cc634419383260a7c41b4193801620820c8c0bb035a00e42d1407f859a)))) (q (q (ReplayFast.packedGroup 6 0x28405382b901e100ae2c6802b00921cac04b806505c20eb405a4097859a131c026872b002a002c15283b10066039c07183b3075a028c0c4889701fe160a024c00b0b1a00ac04d80150abe030c5b283b1002e025c0688049077e0d22061c01500160a9406b810b03062c6458b82f30259026e1d88015002e0ecc00081690185025e00580d6805700ac00585b70b1a15a42a3890c810b0a9424f406782e2019a02ac2450aee16442db800b0b1a158c16e850100aa025c2b4854116e220640268aab013602c453b83fd0d6a0a9404240b181be143204dc30705ba16dc00580cd0d22028204bc02b1032104c0268a3280ab091428083070e860b7409485770b1a025c015855f002a026c1d982970186028c066853d077e086c57c846500a9025e2db800b0ad215041228501060e1d0c16e812901360a5c04b8cc0813708441eb85e91889025e04b82a5002a091428083070e86002c04d80af8762035a04dc1b1152a02d41d086288127163446c40738a8e10342b4403f80e600fa045c07318d50216165808505f1022601e854c810b0c5404587de809f062c464404b82d6002c45e401f8e6a012c3548683030e1c3c367822d0ee61d6400f808880970c9402580e50cc60f0c2ec86c080970c94025817902fe12ba025c73906590126165823d054a157c0ae83ee8013002404d404592e221340468938803301141318019009e06042658bf100fd011613180ed0096011400a853d15fe0cac2308a910ae615d40428379009102162b985230a5603cc04286e50902083417d407380e61634382408f8b36186a039c02d0dfd01a616383fd01a20a943a182dd02ee157c01040678b6e002c2b487230a1627c202cce5b03e1015e026868c80ab157c29e81d50e4d01362af828880772b145638582806f152c0918a46805b00ec0118037081600d41d7803b0ae2008c01b82ab005a102c01a8119116500b66c98571007600b40118037081600d41af810705560c5c1f48299009a08dc02a837500ae049c02c80db0e36181c300851700ce246c4888925077a089a033c02d0076008c01b840b006a0c5c1af812700ce243c48e82a70e99019e016803b004600dc205803506be364c0838127046e10dc3a689130582122c08b4059846e20bc4188827105a20cc21b8367021e20e202bc0230306031c04e860100ae20bc418863b1059015e30485850c02008c07b80db028a016404688f500ae23ca02cc8911126015e21b874d15ee223c0c688f080ab15c415581130059013601685710076008c01b840b006a0d7c18b82ab0532364c46180c900aa044c02640559182049c1d98115015e0142026cd93005a00ec0118037081600d41af831700a900de0168571004600ec1f482ab1b2614e4033804d059a015c65c8aff00b200dc034852d019e023c028837900e604ec07b811e80e722740658b1480d315c402b802d00d20c5c675835f009a0b3402c803700760fa46c98cb901b2008c09380990672014402a837301ee331427e811080d315c402b859705b600b402682cd00b20aac03f813080b30c0429682db0642165a02bc0fd005a01341668067004600ec02b80f718de2ba41808059027a30a431e83e480b303dc64e836b07c5015e0338571004600ec1558d93113a036c63780f506be15c46c988c3007600b401180670556227406d805911821a2445f804d03920a6417682f717c6324464288b503f202c416a8c7f0c3e398471385fd031e02bc111404d80ce00b42b8802300760fa41558d9300ae0424026889d01b6024c02cc35f062e230c3c88034809b364c2b8803b07d200b403380570212008c15580f700b231bc06d82f705e632cc0348c2900e601341f2406995d202340e888a1194e1dc40c14059804603dc1f4888501b6016202bc067005a15c401d82ab1b26015c00c834107d232e401180f7194e03541af80e100d222aa070c3e91972008c07b801906be067c65480d9022211cc65e40579b2615c401d8023005a019c1f48cb9055600641a080d501b20a6444e88871182045412c86070a2e03841af88c300ae0c2c36940e18ae20aac6c9889d01b20a6401d8023005a019c1f48cb900320d0406a811504b2181c28b88c1006a2d141af88c281ab03641af831702e600d468480e11172221c06a88c281c30fa407b80e1199630a201bc571055600b416183c1006e07aa033c571005a0aac03381131059019e09580d90ae20aac40f8d931042008c01d83bd00ce10ac41c412b8b3a00b202cc37518dd00b62b882ab00460164076803b07d2364c095802d113a03dc0848c6e805b364c2b882ab00760fa4095813901da008c02c8ad1053200b42de813f10421d5c2f88649116a16e41628259004a045209fcb4f004500b66c98571055600ec1f4812b0272008c02c80ed053220742f886410c1a04fc410882301ee08dc33f82c518de0b44016413f8076364c2b882ab07d204ac09c8023103a19242dc85b500b203b414c871b04b222e40b78ad900060234443833900a204ee2c788ca81fb00ec1f480fc8273008c41487531176047c451412b804600ec2058407006a240c08cc58f022f0ecc028402d8ede00b415e4111998632e464c41078a9e154c461406980d2246a049c18318de31f407b81148077024c01d81070766237a083c5710126041c4828d93117a00ec1af89070532) (q (ReplayFast.packedGroup 6 0x1160038044803f001c00f40ef800e077201bc007006d02ae00380aa8053001c01440e9800e0472073c00712510396003816681c7001c0ef40e1800e0cd2048c0070121037e003872481af001c36640d5800e290a069c00713890346003897c819f001c4c840cd800e2842065c007143503260038836818f001c43140c5800e21fa061c007108503060038968817f001c4b240bb800e2662059c007126902c60038a6c815f001c50f40a7800e2772052c007148d028e00389b48143001c4dd409f800e276204dc007131102660038982812b001c49e4093800e26c2044c00710b1021600388d680eb001c441406f800e2542036c007121501ae003893880d3001c4584065800e2322030c00710e1017e003885480b7001c4804055800e21aa026c007125900f6003895b12b213544af4033800e11c200dc0071306015452740178166016a003c0070d4a00540e54007800e002c01e4007807a16dc00386870cc2006c00b816f0d8e00cc03083c30a6a026c026805f024e0dea026c0330136049c026405f854a017a026c03d0b6e001c34386610036005c0b7804c80c300f400d8017000e1a1c33085b702de117418583e1006501363018094806700f402680070d0e19842db801b0066034c0b78016806700cc00d83ce809b1b64019c01b0066001c34386030cc216dc00d816f0d8e0134030858d145e01b45c14061813608c42638013054a02640328de100d501360b7809b010a006c2db80070d0e30dc18986610d8e0134030848701be1fd2026c09b003616dc0038687186e0c4c301866100da01d439e89b91c7625ba00dc0a10036026c266857500d1006e044809f007a001c34381370c2a1a14136837d0062024c026801b077a10e421d858d10fa04946bf86571c8a107c214815103fe0b641b68dd10c39013601e809300de0134415858d013e00f400386870c06391c06d804d101501be01e80070d0e190c1d78035006201bc6a740a18076026a010c3fd01a2008204fc0c1013e02262b980890135027e01e80070d1616dc04d84cd115a027c53b82310296312a04fc2cd0137072c174803d0016072c22980ae812f13c4018401b8a8e006a04ac1cf00c1022e06e8757080e16ca044c4cd00d101ee0b88258800b001404f4077800a04b2039c005023501c6002860a80d7001462d4069800a35aa033c0050e59016e0dd80c480b325f406d887080ab13544564053892600d2024c30f076600d2010c2a500d20b742ae80208077001413f40398626137c0ab4031806200b448b40318b1a2462002c0311c6a001401d85390a7a14fc1f8400580622aec2be80050afe00e40f8803b0a7614e429f8054807700c471a858d0062001429d857f0afa14fc077810b00b500e66f78031807600c401c83b1006a14ec29e832f009203ea01dc3b3007100c601c853b0a7a0ecc1d88035065e00c454940398076350401c403b80760ebc01c403b8076005c2be80050afe07c429d85390a7e014c5b78aa080a700ec00b8539066900e602c8039075201ca01cca9300e601c401d8067068e00145af8b1b06c22e2c05d803900d616846ef8ccf17260e142ed805280cf01cc1b0846d00e20ebc0528ba309ae019a039c03b15262c6c5cc8035000a14ec2bf85390a7a15f41ab835116f62d54197838f03e22abc0e8809480e300ec5cd8b7502a22a4c58d8039000a2d7c0fc80bb173201c45c5405380a62d22038c3510736022a029c4a5032100ee029803a80cf1a6434e403b86c200ec01a40598a7614e424c405380a6001429d857f0a7a15f429f818301c618bc19b838f00b101261ad8357170100ee03b8031806202fc543403186960d4c541400585ee001429c853f00862da42db8048800b14e429d853f00ce2dbc1188539004614fc02180310a76147428c85210afe146c29e857d05ee0bbc5b48cf50e82240406f84850076078462082910009019e29c80230a7e010c29d857f0a7a15f4033823105ee2da4587874112021d9403840678a7214fc02182f700cd016e29c853f00862c6c58785b7055900c602d82f7006214ec2bf85390a7a15f429f8b690b6e019c11887411202008c06f80ed0075019e29d85390a7e060c07c403180ce00c411585d30e95012629d857f0a7214f42be853f01da0122018c0310a7614e429f8499029d01c641f80df0075019e018853b0a7214fc0c1806716de05ea033c53b011100c629c853f055a14ec29f8231030614e4018405b8a7214fc021405596de2af2024c071007500c6587802f96de1634085402b9672016a003c02b0b2216dc005858d00e600bc0158591001616342af86b91032015400382cb07fa034411e8e35044a00c41a483bf0b75001e2c685910056206400384130091001e015859114ee16dc005858d103200bc3c9856900ce02c42a68a3300f60b2400386750c8a03a202ac02b005e1e4c2c885b7001616341528a7700aa15a403380b10a9a28cc03d80070cea19146af40558b22158c2098415146613bc16485eb01ad01260978a32805f00ac2c8858d0f1e012401585910b6e002c2c6802f00aa01ce5b881330ad101562c885b70ac6002c02688191556104c050402f859a16dc005858d000208f4152802f0e8a206433c807314890126166802b00aa024c2c885b7001616342b182ed110220640398a45009a2aac20985d70ad2) (ReplayFast.packedGroup 5 0x9cc2e680008013008c00682ad030600bc63d8d09001e30e2001c023001a001c0018021060e0484004801d0036005438e401b80fa021c00d8895010613da00ec3b30e39006e33286670b0a16e40a18259008900263a181a5058a02840038077004a01f40438009075e1262004c439094a08ec01e801d0035000e00182c5014201dc38e4003894a019c011800d0056000c0228027003e03bc004808b0155002605c86e90061000e0158003017e028c000858f0766024a001c02b094a008c006800700060ab404c80290c56002434680348013008c00680ed008e16246464003800e002400186f507fe019c00f8023001a01b4045805a803f000400f82e9099d00d606880f7013a3092015c023001a001c032871b0c12161407081448053025c0144027812a0234067401d82e227c403d40138b1e0352007c01d011a0392003c02d000e016c016802301ba0322003c0d90cea008c00383e507c60f140828da50101001e016802300260054015807d01b219d41d98001000e009c07a8049001e039c17f80f30ffe164c01a400f801e004a015c3b10025009e57280db018d004e015802d01b219d4000801305960ebc1f2867707c604240758023091e3694293852d0a6a0f1413b807102ea19cc01f84cf09da33d4013403f85ee0bcc17680d90056000413b83e5064e0c6405480ad0bc2056c02e821d0b9900ae016809101f6008a007c02305e60ba401f8073001e036c015403f805a13ac2748713016900ae01682f70d6e037a007c2e9005a2b5401680410186035c00a807d009a008c00680d90cea05c401f8089058a2be40638049154a08d411b805f0aba003c16e802a81f7163c04c80db00e9014e029805081f32b9400a804900f9037e011809b013a011406f80d10132011c5398589076603d463140df813629e40228a73002a0ecc1ce8028808f026c539806b15aa00541d883b3075a026403e8ae5008a027404187790c7e16d40a2814101b2011c09080df0cea025c06881250856030416f8c5c80530274014403586ba00d207ac40b006903ce19d80348063108c01840f186e200c205cc3c7006102862ba8030809f002c027402781b2009a010c2c50041007e18b801e81370104539408782de0ff40174019804600341d780350656132421684e1003202e2041c30f006901e611c82370135010e28a8bf708b619242898ac88083131c166872b046231141d88ac3075a085405a40118766010c005815500020b3411884c70cb601cc00880410105010e16680430cb500460088aeb0742021c44b404387660004021807904623784020c04105da089202cc0cf05620282003c00700b1))) (q (q (ReplayFast.packedGroup 4 0x1a400a807d0872003402b8009001600dc03c82a28013005403e83b100122bca009c00d00ae004c0378017001a015c01080d1000e005403e81710032034c1628af900e60334025804d00922bca00cc00d00ae0084068801500fa05c400381fd0c1216146cb8060802f003402b80328027003402b80a50082004a008c00d00ae02c406a8093077a2d5a001c003002a0042001c011001a1b5407380530022005c0738053001a015c00180e90746350a00bc0190019004638e800d002200840c1802f0766003402b82ff01d233c2006c01d00b6008438e8041002a001c034800d010a08e403e802f002e0ec427b401d80421c74020805b00da0054003802f003a0ee403480c907b20eec32482370b72013c12c402185d21c7200fcb4d08562acc026841d06c6111c0928063013d007620380228037364c007c0410e39003638e800d098a019a006c71d001e003400084f7002a36c4003807d00ae05c400d823701760c4c021401b80fa05c40038057002e095c02a80e30269005e18982570a2a18242d48038801f09142af8129060e1d0c16e83d7052e00040808cd6801b1c74034801500020b1c11f80570b76043466b81470c6d002602484f6800b02dc12c400380a2136405940018192001c001804d02520b14002807300ce12f4004823f002e) (ReplayFast.packedGroup 3 0xbc05e81a506c603c4006800509ee0264060806b017e2b5407c82b1011e2b32006c01500fa181c30085171c3a11740248059015d002e0058041001a163c0e6400d801a002c010809b000e01d405380b717c50036006800b024e0134010809b0082004c00185770076006c03f807d087202cc1de858f018a032c0088653003d002e006800700421c7400a807d00160b1457c8073009a10e401780b7001203e4022831f15c9002e38e8021002a004c1de80070006002c1a281f5005e0d8c2ae8017000a18043278ab3083e01d409280a6802f0ef404c80c115aa02fc215810280171c74010801500260ef4003804d005e)) (q (ReplayFast.packedGroup 1 0xe0038021001e071c0018051009a02dc00a802f001201a2001c003038e003c002855d03ea0142002c021001e002c00380030e3a00541d98be9068a) (ReplayFast.packedGroup 0 0x5a003c001800b0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23399 : (runProg 6 (evenMask 217) (s23399,get4 s23399 0) p23399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h104 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u104 (R u80 Z2489 80) 104) 112)
  have u110 := (R u112 (R u104 (R u80 Z2495 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2498 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2500 80) 104) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s23399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4865 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),Z5703,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6885,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3563⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5055 u78 78) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z5996,Z1373,Z1373⟩,⟨(R Z2661 u116 116),Z7107,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩,⟨⟨Z535,(R (R Z5155 u20 20) u84 84),Z535,Z535⟩,⟨(R u65 Z1692 65),(R Z6280 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2887 64),(R (R Z7616 u99 99) u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5416 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6622 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3208 126),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5758,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6905,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3610⟩,⟨⟨(R u7 Z305 7),(R (R Z5077 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1410,Z6046,Z1410,Z1410⟩,⟨(R Z2690 u20 20),(R Z7186 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z3996 u76 76)⟩,⟨⟨Z599,(R (R Z5181 u20 20) u84 84),Z599,Z599⟩,⟨Z1749,Z6408,Z1749,Z1749⟩,⟨(R u121 Z2953 121),Z7740,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4296⟩,⟨⟨(R Z968 u84 84),Z5479,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6710 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3351,(R (R Z4749 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4927 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1270 121),(R Z5813 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2538 121),Z6973,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨(R u1 Z392 1),(R (R Z5096 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,Z6124,Z1498,Z1498⟩,⟨(R u126 Z2807 126),(R Z7279 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4082 u78 78)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5231,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1789,(R Z6468 u99 99),Z1789,Z1789⟩,⟨Z3018,(R (R (R Z7830 u99 99) u111 111) u116 116),Z3018,Z3018⟩,Z4402⟩,⟨⟨Z1072,(R Z5550 u127 127),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5009 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1326,Z5864,Z1326,Z1326⟩,⟨Z2605,(R (R Z7018 u99 99) u108 108),Z2605,Z2605⟩,Z3776⟩,⟨⟨Z459,(R (R Z5130 u20 20) u84 84),Z459,Z459⟩,⟨(R u96 Z1584 96),Z6196,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2850,(R (R Z7393 u108 108) u116 116),Z2850,Z2850⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z6528 u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,(R Z3069 u127 127),Z4580⟩,⟨⟨Z1114,Z5658,Z1114,Z1114⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6841 u99 99),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3500,(R Z4823 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4874 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1158 71),(R Z5707 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z6890,Z2250,Z2250⟩,Z3569⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5059 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1385,(R Z6004 u99 99),Z1385,Z1385⟩,⟨(R Z2665 u99 99),Z7131,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3861⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5162 u20 20) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1706 u99 99),Z6352,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7643,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4197⟩,⟨⟨Z915,Z5429,Z915,Z915⟩,⟨(R u104 Z1954 104),(R (R Z6644 u99 99) u111 111),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u64 Z3221 64),Z4722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5777,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2412,(R Z6913 u108 108),Z2412,Z2412⟩,Z3632⟩,⟨⟨(R u7 Z317 7),(R (R Z5082 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1427 96),Z6060,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7223 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4012 u76 76)⟩,⟨⟨Z618,(R (R Z5185 u20 20) u84 84),Z618,Z618⟩,⟨Z1754,(R Z6422 u99 99),Z1754,Z1754⟩,⟨(R u121 Z2957 121),(R (R Z7763 u108 108) u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4322⟩,⟨⟨Z1034,Z5497,Z1034,Z1034⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6717,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3372,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4946 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),Z5828,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2547 121),Z6982,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R u65 Z421 65),(R (R Z5100 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),Z6136,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2815 126),Z7309,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4108 u78 78)⟩,⟨⟨(R u7 Z719 7),Z5256,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z6486 u116 116),Z1820,Z1820⟩,⟨(R u57 Z3022 57),(R (R Z7851 u108 108) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4416⟩,⟨⟨Z1076,Z5561,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z6762 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5018 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1339,(R Z5870 u127 127),Z1339,Z1339⟩,⟨Z2611,Z7040,Z2611,Z2611⟩,Z3786⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5136 u20 20) u84 84),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z6220 u108 108),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2857,(R Z7520 u116 116),Z2857,Z2857⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5338,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z6562 u116 116),Z1885,Z1885⟩,(R Z3095 u58 58),Z4608⟩,⟨⟨Z1124,(R Z5671 u127 127),Z1124,Z1124⟩,⟨Z2189,(R Z6856 u99 99),Z2189,Z2189⟩,Z3506,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4893 u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),Z5723,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,(R Z6894 u99 99),Z2257,Z2257⟩,Z3585⟩,⟨⟨Z269,(R (R Z5067 u20 20) u84 84),Z269,Z269⟩,⟨Z1390,(R Z6020 u111 111),Z1390,Z1390⟩,⟨Z2671,(R Z7141 u108 108),Z2671,Z2671⟩,Z3866⟩,⟨⟨Z554,(R (R Z5167 u20 20) u84 84),Z554,Z554⟩,⟨Z1726,Z6364,Z1726,Z1726⟩,⟨(R u57 Z2945 57),(R Z7665 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4252 u127 127)⟩,⟨⟨(R Z940 u20 20),Z5462,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1975 u110 110),(R Z6664 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u64 (R u62 Z3275 62) 64),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1223 96),Z5786,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2423 u48 48),Z6920,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3647⟩,⟨⟨(R u71 Z329 71),(R (R Z5086 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6076 u99 99),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2764,Z7232,Z2764,Z2764⟩,(R Z4038 u76 76)⟩,⟨⟨Z644,(R (R Z5190 u20 20) u84 84),Z644,Z644⟩,⟨Z1760,(R Z6442 u116 116),Z1760,Z1760⟩,⟨(R u121 Z2961 121),(R (R Z7801 u99 99) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4364⟩,⟨⟨Z1051,Z5506,Z1051,Z1051⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6724 u99 99),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3378,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4961 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1302,Z5832,Z1302,Z1302⟩,⟨Z2556,Z6995,Z2556,Z2556⟩,Z3735⟩,⟨⟨(R u65 Z428 65),(R (R Z5110 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6156 u108 108),Z1553,Z1553⟩,⟨Z2825,(R Z7330 u116 116),Z2825,Z2825⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u7 Z725 7),Z5283,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z6500,Z1827,Z1827⟩,(R u57 Z3033 57),Z4478⟩,⟨⟨Z1088,Z5577,Z1088,Z1088⟩,⟨Z2131,Z6806,Z2131,Z2131⟩,Z3443,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5027 u78 78),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z5960,Z1347,Z1347⟩,⟨Z2620,(R Z7051 u116 116),Z2620,Z2620⟩,Z3803⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5140 u20 20) u84 84),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u96 Z1643 96),Z6244,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2872 u127 127),(R (R Z7550 u99 99) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z882,Z5371,Z882,Z882⟩,⟨Z1905,Z6580,Z1905,Z1905⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),Z4636⟩,⟨⟨Z1128,Z5682,Z1128,Z1128⟩,⟨Z2207,(R (R Z6866 u99 99) u111 111),Z2207,Z2207⟩,Z3524,(R (R Z4848 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4902 u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R Z5749 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z6899 u116 116),Z2310,Z2310⟩,Z3594⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5071 u20 20) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2678,(R (R Z7168 u108 108) u116 116),Z2678,Z2678⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z561,(R (R (R Z5171 u20 20) u84 84) u127 127),Z561,Z561⟩,⟨Z1740,(R Z6388 u108 108),Z1740,Z1740⟩,⟨(R u121 Z2949 121),Z7696,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4276⟩,⟨⟨Z961,Z5471,Z961,Z961⟩,⟨(R u7 Z1993 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321,(R (R Z4739 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1242 57),(R Z5795 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2512 57),Z6949,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u7 Z337 7),(R (R Z5091 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,Z6104,Z1485,Z1485⟩,⟨Z2771,Z7256,Z2771,Z2771⟩,(R Z4060 u78 78)⟩,⟨⟨(R Z650 u78 78),Z5206,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1764,Z6452,Z1764,Z1764⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7819 u99 99) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4386⟩,⟨⟨Z1060,Z5537,Z1060,Z1060⟩,⟨(R u57 Z2086 57),(R Z6744 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4977 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5854,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7000,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3754⟩,⟨⟨Z440,(R (R (R Z5114 u20 20) u84 84) u127 127),Z440,Z440⟩,⟨(R Z1578 u32 32),Z6180,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2830,(R Z7373 u108 108),Z2830,Z2830⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5308,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6512,Z1834,Z1834⟩,(R u121 Z3048 121),Z4548⟩,⟨⟨Z1105,Z5584,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6816 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3456,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5049 u78 78),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1365,Z5980,Z1365,Z1365⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,Z3830⟩,⟨⟨Z514,(R (R (R Z5147 u20 20) u84 84) u127 127),Z514,Z514⟩,⟨(R (R u96 Z1654 96) u128 128),Z6260,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2877 u127 127),(R Z7576 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨Z899,Z5380,Z899,Z899⟩,⟨Z1922,Z6600,Z1922,Z1922⟩,(R u126 Z3197 126),(R Z4648 u127 127)⟩,⟨⟨(R u7 Z1137 7),Z5696,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R Z6879 u108 108) u116 116),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,Z3546,(R Z4857 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4866 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R Z5704 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z6887,Z2244,Z2244⟩,Z3564⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5056 u78 78) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,Z5998,Z1375,Z1375⟩,⟨(R (R Z2662 u99 99) u116 116),Z7108,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3854⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z6284 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2907 104),(R (R Z7628 u108 108) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5417 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6628,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5759,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6906,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3611⟩,⟨⟨(R u7 Z306 7),(R (R Z5078 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6048,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2692 u20 20),Z7203,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4002 u76 76)⟩,⟨⟨Z606,(R (R (R Z5182 u20 20) u84 84) u127 127),Z606,Z606⟩,⟨Z1750,Z6412,Z1750,Z1750⟩,⟨(R u121 Z2954 121),(R Z7746 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4304⟩,⟨⟨Z969,(R Z5480 u127 127),Z969,Z969⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6712 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3353,(R (R (R Z4750 u76 76) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4935 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1271 121),Z5814,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨(R u1 Z398 1),(R (R Z5097 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z6128,Z1499,Z1499⟩,⟨(R u126 Z2809 126),(R (R Z7288 u108 108) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4084 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5234 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1790,Z6472,Z1790,Z1790⟩,⟨(R u57 Z3019 57),(R (R Z7832 u99 99) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4404⟩,⟨⟨Z1073,Z5551,Z1073,Z1073⟩,⟨(R u121 Z2117 121),Z6754,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5010 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1328,Z5866,Z1328,Z1328⟩,⟨(R Z2607 u116 116),(R (R Z7031 u108 108) u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3780⟩,⟨⟨Z462,(R (R Z5132 u20 20) u84 84),Z462,Z462⟩,⟨(R (R Z1605 u79 79) u127 127),Z6200,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2852,(R Z7508 u108 108),Z2852,Z2852⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5324,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6532,Z1871,Z1871⟩,Z3071,Z4584⟩,⟨⟨Z1115,Z5661,Z1115,Z1115⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6844 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3501,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4875 u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),Z5714,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,Z6891,Z2251,Z2251⟩,Z3570⟩,⟨⟨Z247,(R (R Z5061 u20 20) u84 84),Z247,Z247⟩,⟨Z1387,Z6008,Z1387,Z1387⟩,⟨Z2667,(R Z7133 u108 108),Z2667,Z2667⟩,Z3862⟩,⟨⟨Z548,(R (R Z5163 u20 20) u84 84),Z548,Z548⟩,⟨Z1712,Z6356,Z1712,Z1712⟩,⟨(R u57 Z2939 57),(R Z7650 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4236⟩,⟨⟨(R Z916 u84 84),Z5445,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1957,(R (R Z6646 u99 99) u116 116),Z1957,Z1957⟩,Z3231,Z4724⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1210 96),(R Z5778 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2413,(R Z6915 u116 116),Z2413,Z2413⟩,Z3633⟩,⟨⟨(R u71 Z325 71),(R (R Z5083 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1433 96),Z6064,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7226,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4014 u76 76)⟩,⟨⟨Z620,(R (R (R Z5186 u20 20) u84 84) u127 127),Z620,Z620⟩,⟨Z1755,(R Z6424 u99 99),Z1755,Z1755⟩,⟨(R u121 Z2958 121),(R (R Z7764 u108 108) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4332⟩,⟨⟨Z1044,Z5501,Z1044,Z1044⟩,⟨(R u104 Z2062 104),Z6719,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3373,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4949 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),Z5829,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2548 121),(R Z6988 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6144 u99 99),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2816 126),(R Z7318 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4112 u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z5257 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R Z6488 u116 116),Z1821,Z1821⟩,(R u57 Z3030 57),(R Z4418 u127 127)⟩,⟨⟨Z1077,Z5562,Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z6772 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5019 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1340,(R Z5871 u127 127),Z1340,Z1340⟩,⟨(R Z2612 u116 116),Z7041,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3799⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 Z1637 96),(R Z6224 u111 111),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2858,(R Z7527 u108 108),Z2858,Z2858⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5361,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6568,Z1888,Z1888⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4619 u127 127)⟩,⟨⟨Z1125,Z5677,Z1125,Z1125⟩,⟨Z2194,(R Z6859 u108 108),Z2194,Z2194⟩,Z3519,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4898 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),(R Z5724 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z6895,Z2258,Z2258⟩,Z3589⟩,⟨⟨Z270,(R (R Z5068 u20 20) u84 84),Z270,Z270⟩,⟨Z1391,(R Z6022 u116 116),Z1391,Z1391⟩,⟨Z2672,(R Z7148 u108 108),Z2672,Z2672⟩,Z3868⟩,⟨⟨Z555,(R (R Z5168 u20 20) u84 84),Z555,Z555⟩,⟨Z1729,Z6368,Z1729,Z1729⟩,⟨(R u57 Z2946 57),(R (R Z7683 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4256⟩,⟨⟨(R Z942 u20 20),(R Z5463 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z6666 u116 116),Z1977,Z1977⟩,Z3318,(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4917 u20 20) u78 78) u84 84),Z35,Z35⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5787 u127 127),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2425 u48 48),Z6921,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3649⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6080,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2766,(R Z7244 u108 108),Z2766,Z2766⟩,(R Z4040 u76 76)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5191 u20 20) u84 84) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1761,(R Z6444 u116 116),Z1761,Z1761⟩,⟨(R u121 Z2962 121),(R Z7806 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4368 u127 127)⟩,⟨⟨Z1053,(R Z5507 u127 127),Z1053,Z1053⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6731,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3382,(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4963 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5834 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2560,(R Z6997 u108 108),Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u65 Z430 65),(R (R Z5111 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,(R Z6160 u111 111),Z1566,Z1566⟩,⟨Z2826,Z7333,Z2826,Z2826⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨Z1828,Z6504,Z1828,Z1828⟩,(R u57 Z3034 57),Z4482⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5579,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,(R Z6811 u99 99),Z2136,Z2136⟩,Z3446,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5033 u78 78),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1349,Z5964,Z1349,Z1349⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,Z3806⟩,⟨⟨Z493,(R (R Z5142 u20 20) u84 84),Z493,Z493⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6248,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R Z2873 u127 127),(R (R Z7562 u108 108) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5372 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R Z6592 u111 111),Z1919,Z1919⟩,(R u126 (R u121 Z3155 121) 126),Z4644⟩,⟨⟨Z1129,Z5685,Z1129,Z1129⟩,⟨Z2212,(R (R Z6867 u99 99) u116 116),Z2212,Z2212⟩,Z3531,(R Z4850 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4903 u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z5750,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6900,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1397,Z6032,Z1397,Z1397⟩,⟨Z2680,Z7176,Z2680,Z2680⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z562,(R (R Z5178 u20 20) u84 84),Z562,Z562⟩,⟨Z1741,(R Z6394 u116 116),Z1741,Z1741⟩,⟨(R u121 Z2950 121),(R (R Z7714 u99 99) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4280⟩,⟨⟨(R Z964 u84 84),(R Z5472 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z6702 u111 111) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3322,(R (R Z4742 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4921 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),Z5805,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2515 57),(R Z6955 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩,⟨⟨(R u7 Z340 7),(R (R Z5092 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1495,Z6108,Z1495,Z1495⟩,⟨(R u126 Z2800 126),Z7264,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4064 u78 78)⟩,⟨⟨(R Z651 u79 79),(R Z5207 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1773,Z6456,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7821 u99 99) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4388⟩,⟨⟨Z1064,Z5540,Z1064,Z1064⟩,⟨(R u57 Z2089 57),(R Z6745 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4993 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1316,Z5855,Z1316,Z1316⟩,⟨(R (R Z2585 u54 54) u58 58),Z7001,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z452,(R (R Z5127 u20 20) u84 84),Z452,Z452⟩,⟨Z1579,Z6184,Z1579,Z1579⟩,⟨Z2836,(R (R Z7380 u99 99) u111 111),Z2836,Z2836⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z5310,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,(R Z6520 u108 108),Z1838,Z1838⟩,(R u121 Z3058 121),(R Z4552 u127 127)⟩,⟨⟨Z1106,(R Z5585 u127 127),Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),Z6817,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3458,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5051 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨Z2652,Z7085,Z2652,Z2652⟩,Z3833⟩,⟨⟨Z515,(R (R Z5148 u20 20) u84 84),Z515,Z515⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨Z2878,(R Z7603 u116 116),Z2878,Z2878⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z907,(R Z5381 u127 127),Z907,Z907⟩,⟨Z1923,(R Z6602 u99 99),Z1923,Z1923⟩,(R u126 Z3199 126),Z4688⟩,⟨⟨(R u7 Z1139 7),Z5699,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R Z6881 u111 111) u116 116),(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111)⟩,Z3547,(R (R Z4858 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4867 u76 76) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),Z5705,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z6888,Z2245,Z2245⟩,Z3566⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5057 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,Z6000,Z1376,Z1376⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7124 u108 108),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3858⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5159 u20 20) u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6288 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2914 104),(R Z7639 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z913 u84 84),Z5426,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1951 104),(R Z6632 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u64 Z3219 64),Z4716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1205 u20 20),(R Z5760 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6907,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3613⟩,⟨⟨(R u7 Z314 7),(R (R Z5079 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1421 96),Z6052,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2719,Z7204,Z2719,Z2719⟩,(R Z4004 u76 76)⟩,⟨⟨Z609,(R (R Z5183 u20 20) u84 84),Z609,Z609⟩,⟨Z1752,Z6416,Z1752,Z1752⟩,⟨(R u121 Z2955 121),(R (R Z7750 u99 99) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4308⟩,⟨⟨Z1023,(R Z5487 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4936 u78 78) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1274 121),(R Z5815 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2542 121),(R Z6978 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨(R u65 Z415 65),(R (R Z5098 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6130,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2812 126),(R Z7289 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4086 u78 78)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5248,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1791,(R Z6480 u108 108),Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R (R Z7838 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4408⟩,⟨⟨Z1074,Z5557,Z1074,Z1074⟩,⟨(R u121 Z2119 121),(R Z6757 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5011 u78 78) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1336,(R Z5868 u127 127),Z1336,Z1336⟩,⟨(R Z2608 u116 116),(R (R Z7032 u108 108) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3782⟩,⟨⟨Z476,(R (R Z5133 u20 20) u84 84),Z476,Z476⟩,⟨(R u96 Z1633 96),(R Z6208 u99 99),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2854,(R Z7510 u116 116),Z2854,Z2854⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5325,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,(R Z6556 u108 108),Z1876,Z1876⟩,(R u64 Z3090 64),Z4590⟩,⟨⟨Z1118,Z5663,Z1118,Z1118⟩,⟨(R Z2187 u110 110),(R Z6845 u111 111),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3503,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4880 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1163 71),Z5715,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,Z6892,Z2252,Z2252⟩,Z3572⟩,⟨⟨Z267,(R (R Z5064 u20 20) u84 84),Z267,Z267⟩,⟨Z1388,(R Z6014 u108 108),Z1388,Z1388⟩,⟨Z2668,(R Z7134 u111 111),Z2668,Z2668⟩,Z3863⟩,⟨⟨Z549,(R (R (R Z5164 u20 20) u84 84) u127 127),Z549,Z549⟩,⟨Z1723,Z6360,Z1723,Z1723⟩,⟨(R u57 Z2940 57),Z7654,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4240⟩,⟨⟨Z917,Z5452,Z917,Z917⟩,⟨(R u104 Z1962 104),(R Z6650 u99 99),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,Z5783,Z1212,Z1212⟩,⟨Z2415,Z6918,Z2415,Z2415⟩,Z3642⟩,⟨⟨(R u71 Z326 71),(R (R Z5084 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6068,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7227,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4020 u76 76)⟩,⟨⟨Z621,(R (R Z5188 u20 20) u84 84),Z621,Z621⟩,⟨Z1758,Z6428,Z1758,Z1758⟩,⟨(R u121 Z2959 121),(R (R Z7792 u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4336⟩,⟨⟨Z1046,(R Z5502 u127 127),Z1046,Z1046⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6720,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3375,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4950 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1280 121),Z5830,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2550 121),(R Z6990 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨(R u65 Z424 65),(R (R Z5103 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6148,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2818 126),Z7320,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4113 u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z5267 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6492,Z1822,Z1822⟩,(R u57 Z3031 57),(R Z4420 u127 127)⟩,⟨⟨Z1079,(R Z5565 u127 127),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3433,(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5020 u78 78) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1341,(R Z5872 u127 127),Z1341,Z1341⟩,⟨Z2613,Z7043,Z2613,Z2613⟩,Z3800⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z5138 u20 20) u84 84),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6232,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2863,(R Z7529 u116 116),Z2863,Z2863⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z859,(R Z5362 u127 127),Z859,Z859⟩,⟨Z1894,Z6572,Z1894,Z1894⟩,(R (R Z3119 u116 116) u128 128),Z4630⟩,⟨⟨Z1126,Z5678,Z1126,Z1126⟩,⟨Z2196,(R Z6861 u116 116),Z2196,Z2196⟩,Z3521,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4899 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),Z5745,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z6897 u108 108),Z2262,Z2262⟩,Z3591⟩,⟨⟨Z271,(R (R Z5069 u20 20) u84 84),Z271,Z271⟩,⟨Z1392,(R Z6024 u116 116),Z1392,Z1392⟩,⟨Z2674,(R (R Z7154 u99 99) u108 108),Z2674,Z2674⟩,Z3875⟩,⟨⟨Z556,(R (R Z5169 u20 20) u84 84),Z556,Z556⟩,⟨Z1735,Z6380,Z1735,Z1735⟩,⟨(R u57 Z2947 57),(R Z7693 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4266⟩,⟨⟨Z943,Z5464,Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z6668 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R Z5788 u127 127),Z1235,Z1235⟩,⟨Z2427,Z6922,Z2427,Z2427⟩,Z3651⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z5088 u20 20) u84 84),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6092 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2767,(R Z7250 u99 99),Z2767,Z2767⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1762,Z6446,Z1762,Z1762⟩,⟨(R u121 Z2963 121),(R (R Z7813 u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4380⟩,⟨⟨Z1054,(R Z5508 u127 127),Z1054,Z1054⟩,⟨(R u104 (R Z2079 u72 72) 104),Z6738,(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,Z3384,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4964 u78 78),Z87,Z87⟩,⟨(R (R Z1311 u30 30) u58 58),Z5835,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2576,(R Z6998 u111 111),Z2576,Z2576⟩,Z3738⟩,⟨⟨(R u65 Z431 65),(R (R Z5112 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u32 32),Z6168,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2827,Z7334,Z2827,Z2827⟩,(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z6506 u99 99),Z1832,Z1832⟩,(R u121 Z3046 121),Z4504⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5580 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z6812,Z2151,Z2151⟩,Z3447,(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5045 u78 78),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,Z5968,Z1358,Z1358⟩,⟨Z2629,Z7058,Z2629,Z2629⟩,Z3823⟩,⟨⟨Z500,(R (R Z5143 u20 20) u84 84),Z500,Z500⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6252,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2875 u127 127),Z7569,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨Z895,Z5376,Z895,Z895⟩,⟨Z1920,(R Z6594 u116 116),Z1920,Z1920⟩,(R u126 (R u121 Z3156 121) 126),(R Z4645 u127 127)⟩,⟨⟨(R u7 Z1132 7),Z5693,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R Z6872 u116 116),Z2213,Z2213⟩,Z3534,(R Z4855 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R Z5751 u127 127),Z1177,Z1177⟩,⟨(R (R Z2318 u46 46) u61 61),Z6901,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3608⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5073 u20 20) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1398,Z6036,Z1398,Z1398⟩,⟨Z2683,(R Z7184 u108 108),Z2683,Z2683⟩,(R Z3988 u76 76)⟩,⟨⟨Z566,(R (R Z5179 u20 20) u84 84),Z566,Z566⟩,⟨Z1743,Z6400,Z1743,Z1743⟩,⟨(R u121 Z2951 121),(R (R Z7716 u99 99) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4284⟩,⟨⟨(R Z966 u84 84),Z5476,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z6704 u111 111) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,(R (R Z4745 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4923 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1265 121),Z5807,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2518 57),(R Z6957 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨Z387,(R (R Z5093 u20 20) u84 84),Z387,Z387⟩,⟨Z1496,Z6114,Z1496,Z1496⟩,⟨(R u126 Z2803 126),(R (R Z7274 u99 99) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4068 u78 78)⟩,⟨⟨Z657,Z5220,Z657,Z657⟩,⟨Z1787,Z6460,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7827 u99 99) u108 108) u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4390⟩,⟨⟨Z1067,Z5543,Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R Z6746 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390,(R (R (R Z4765 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5000 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1317,Z5860,Z1317,Z1317⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7006 u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z453,(R (R Z5128 u20 20) u84 84),Z453,Z453⟩,⟨(R u96 Z1580 96),Z6188,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2837,(R Z7386 u116 116),Z2837,Z2837⟩,(R (R Z4133 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5311 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u40 40),(R Z6524 u111 111),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u121 Z3059 121),Z4554⟩,⟨⟨Z1108,(R Z5586 u127 127),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z6818,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3489,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5053 u78 78) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1370,Z5988,Z1370,Z1370⟩,⟨Z2657,(R Z7091 u108 108),Z2657,Z2657⟩,Z3835⟩,⟨⟨Z518,(R (R Z5151 u20 20) u84 84),Z518,Z518⟩,⟨(R u1 Z1663 1),(R Z6268 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2883 64),Z7604,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z908,Z5388,Z908,Z908⟩,⟨Z1924,(R Z6614 u108 108),Z1924,Z1924⟩,(R u126 Z3204 126),Z4700⟩,⟨⟨(R u7 Z1141 7),Z5700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6883 u116 116),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3548,(R Z4859 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4873 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R Z5706 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,Z6889,Z2246,Z2246⟩,Z3568⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5058 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1384,(R Z6002 u99 99),Z1384,Z1384⟩,⟨(R (R Z2664 u99 99) u116 116),Z7128,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3859⟩,⟨⟨(R Z543 u76 76),(R (R Z5160 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2920 104),(R Z7641 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z914 u84 84),Z5427,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1953 104),(R (R Z6638 u99 99) u108 108),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u64 Z3220 64),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1206 u32 32),Z5765,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2347 u111 111),Z6909,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3620⟩,⟨⟨(R u7 Z316 7),(R (R Z5080 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1424,Z6056,Z1424,Z1424⟩,⟨Z2735,(R Z7211 u108 108),Z2735,Z2735⟩,(R Z4008 u76 76)⟩,⟨⟨Z615,(R (R Z5184 u20 20) u84 84),Z615,Z615⟩,⟨Z1753,Z6420,Z1753,Z1753⟩,⟨(R u121 Z2956 121),(R (R Z7752 u99 99) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4316⟩,⟨⟨Z1032,Z5495,Z1032,Z1032⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6714,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3359,(R (R (R Z4752 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4941 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R Z5816 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2544 121),(R Z6980 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R u65 Z418 65),(R (R Z5099 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1533 126),Z6132,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2813 126),Z7308,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4088 u78 78)⟩,⟨⟨(R u7 Z716 7),Z5249,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z6484 u111 111),Z1818,Z1818⟩,⟨(R u57 Z3021 57),(R (R (R Z7849 u108 108) u111 111) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4412⟩,⟨⟨Z1075,(R Z5558 u127 127),Z1075,Z1075⟩,⟨(R u121 Z2121 121),(R Z6760 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5015 u78 78),Z141,Z141⟩,⟨Z1337,Z5869,Z1337,Z1337⟩,⟨(R Z2610 u116 116),Z7037,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3783⟩,⟨⟨Z486,(R (R Z5135 u20 20) u84 84),Z486,Z486⟩,⟨(R u96 Z1634 96),Z6212,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2855,(R Z7518 u108 108),Z2855,Z2855⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5326 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z6560 u111 111),Z1879,Z1879⟩,Z3091,Z4592⟩,⟨⟨Z1123,Z5670,Z1123,Z1123⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6846 u116 116),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3505,(R Z4840 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4892 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),(R Z5716 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z6893,Z2256,Z2256⟩,Z3581⟩,⟨⟨Z268,(R (R Z5065 u20 20) u84 84),Z268,Z268⟩,⟨Z1389,(R Z6016 u108 108),Z1389,Z1389⟩,⟨Z2669,(R Z7135 u116 116),Z2669,Z2669⟩,Z3864⟩,⟨⟨Z550,(R (R Z5166 u20 20) u84 84),Z550,Z550⟩,⟨Z1724,Z6362,Z1724,Z1724⟩,⟨(R u57 Z2941 57),Z7659,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4248⟩,⟨⟨(R Z938 u20 20),(R Z5453 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1963 104),(R Z6652 u99 99),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 (R u62 Z3266 62) 64),(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1217 96),(R Z5785 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2417,Z6919,Z2417,Z2417⟩,Z3645⟩,⟨⟨(R u71 Z328 71),(R (R Z5085 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R Z6074 u99 99),Z1461,Z1461⟩,⟨Z2761,Z7229,Z2761,Z2761⟩,(R Z4036 u76 76)⟩,⟨⟨Z625,(R (R (R Z5189 u20 20) u84 84) u127 127),Z625,Z625⟩,⟨Z1759,(R Z6440 u111 111),Z1759,Z1759⟩,⟨(R u121 Z2960 121),(R (R Z7799 u99 99) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4340⟩,⟨⟨Z1049,Z5504,Z1049,Z1049⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6721,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3376,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4951 u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,(R Z5831 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2551 121),(R Z6994 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3733⟩,⟨⟨(R u65 Z427 65),(R (R Z5107 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1544 126),(R Z6154 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2821,(R Z7329 u111 111),Z2821,Z2821⟩,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z723 7),Z5275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z6496,Z1826,Z1826⟩,(R u57 Z3032 57),Z4474⟩,⟨⟨Z1082,Z5575,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3439,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5026 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1346,Z5956,Z1346,Z1346⟩,⟨Z2619,(R Z7049 u108 108),Z2619,Z2619⟩,Z3801⟩,⟨⟨(R Z490 u76 76),(R (R Z5139 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6240,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2864,Z7530,Z2864,Z2864⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z864,Z5368,Z864,Z864⟩,⟨Z1897,(R Z6576 u99 99),Z1897,Z1897⟩,(R (R Z3120 u108 108) u128 128),Z4632⟩,⟨⟨Z1127,(R Z5679 u127 127),Z1127,Z1127⟩,⟨Z2198,(R (R Z6865 u99 99) u108 108),Z2198,Z2198⟩,Z3522,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4901 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),(R Z5746 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z6898 u111 111),Z2295,Z2295⟩,Z3593⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5070 u20 20) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨Z2677,(R (R Z7155 u99 99) u111 111),Z2677,Z2677⟩,Z3881⟩,⟨⟨Z560,(R (R Z5170 u20 20) u84 84),Z560,Z560⟩,⟨Z1736,(R Z6386 u108 108),Z1736,Z1736⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7695 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4268⟩,⟨⟨Z958,Z5470,Z958,Z958⟩,⟨(R u7 Z1992 7),Z6672,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320,(R (R Z4734 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1239 57),Z5793,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R u7 Z335 7),(R (R Z5090 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1484,Z6100,Z1484,Z1484⟩,⟨Z2770,(R Z7253 u108 108),Z2770,Z2770⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5198,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1763,Z6448,Z1763,Z1763⟩,⟨(R u121 Z2964 121),(R Z7817 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4382⟩,⟨⟨Z1058,Z5530,Z1058,Z1058⟩,⟨Z2083,(R Z6741 u99 99),Z2083,Z2083⟩,Z3385,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4976 u78 78),Z88,Z88⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5836 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6999 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z436,(R (R Z5113 u20 20) u84 84),Z436,Z436⟩,⟨(R Z1577 u32 32),Z6172,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2828,(R Z7359 u111 111),Z2828,Z2828⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5306 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6508 u99 99),Z1833,Z1833⟩,(R u121 Z3047 121),Z4508⟩,⟨⟨Z1103,(R Z5583 u127 127),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6815 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3454,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5047 u78 78),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1364,Z5976,Z1364,Z1364⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,Z3824⟩,⟨⟨Z503,(R (R Z5146 u20 20) u84 84),Z503,Z503⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6256,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2876 u127 127),Z7572,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z897,Z5379,Z897,Z897⟩,⟨Z1921,(R Z6596 u116 116),Z1921,Z1921⟩,(R u126 (R u121 Z3157 121) 126),(R Z4646 u127 127)⟩,⟨⟨(R u7 Z1135 7),Z5695,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2215,(R (R Z6878 u108 108) u111 111),Z2215,Z2215⟩,Z3545,(R Z4856 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R Z5752 u127 127),Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6903,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u7 Z304 7),(R (R Z5076 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1404,Z6040,Z1404,Z1404⟩,⟨(R Z2689 u20 20),(R Z7185 u111 111),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z3992 u76 76)⟩,⟨⟨(R Z569 u16 16),(R (R Z5180 u20 20) u84 84),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1746,Z6404,Z1746,Z1746⟩,⟨(R u121 Z2952 121),(R (R Z7728 u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4292⟩,⟨⟨(R Z967 u84 84),Z5477,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6708 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,(R (R Z4748 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4926 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1268 121),Z5809,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2535 121),Z6972,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3679⟩,⟨⟨(R u1 Z389 1),(R (R Z5094 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,Z6116,Z1497,Z1497⟩,⟨(R u126 Z2806 126),(R (R Z7276 u99 99) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4076 u78 78)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5227,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1788,Z6464,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4392⟩,⟨⟨Z1070,Z5548,Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z6748,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3412,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5001 u78 78) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1322,(R Z5861 u127 127),Z1322,Z1322⟩,⟨Z2596,(R Z7012 u108 108),Z2596,Z2596⟩,Z3775⟩,⟨⟨Z456,(R (R Z5129 u20 20) u84 84),Z456,Z456⟩,⟨(R u96 Z1581 96),Z6192,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2839,(R (R Z7392 u108 108) u111 111),Z2839,Z2839⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1857 104),(R Z6526 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 Z3060 121),Z4558⟩,⟨⟨Z1109,Z5654,Z1109,Z1109⟩,⟨Z2171,(R Z6827 u116 116),Z2171,Z2171⟩,Z3498,(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5054 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,Z5992,Z1372,Z1372⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7103 u108 108),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3837⟩,⟨⟨Z519,(R (R Z5154 u20 20) u84 84),Z519,Z519⟩,⟨(R u1 Z1672 1),Z6272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2885,(R (R Z7614 u99 99) u108 108),Z2885,Z2885⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z910,Z5415,Z910,Z910⟩,⟨Z1931,(R Z6620 u111 111),Z1931,Z1931⟩,(R u126 Z3206 126),Z4704⟩,⟨⟨(R u7 Z1143 7),(R Z5701 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),Z6884,(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩,Z3550,(R Z4862 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23399 ok23399)
