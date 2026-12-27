import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 7010456383720266088468) (lf 57349)) (node (lf 6375596059) (lf 837755296490422296) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 8855464075059188760628) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976631447) (lf 1103466580496564236) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1663115) (lf 3408183) (lf 738672809240461334) (lf 1663115)) (node (lf 6912663591) (lf 1053954470104891416) (lf 6912663591) (lf 6912663591)) (node (lf 5570601027) (lf 1116994970222854202) (lf 5570601027) (lf 5570601027)) (node (lf 12913288357382309134366) (lf 1103486374122078256) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1812127763) (lf 3457387) (lf 7231979448788838760480) (lf 1812127763)) (node (lf 103915728511147) (lf 1026906483658850332) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 128649974775872) (lf 14027399365) (lf 14027399365)) (node (lf 8121032805) (lf 7969714090555602108424) (lf 8121032805) (lf 8121032805))) (node (node (lf 31337759285257) (lf 918833289358835764) (lf 972868785957175334) (lf 31337759285257)) (node (lf 1482805) (lf 900814489917128748) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 1026937269984690260) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 666609717644263436) (lf 974931) (lf 974931)))) (node (node (node (lf 1204363) (lf 3227927) (lf 6493992585651732906004) (lf 1204363)) (node (lf 35736342732825) (lf 954857684640038936) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399648939) (lf 963870381587300406) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769429) (lf 1103478675661520916) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 855766399552307222) (lf 7527046280383705464964)) (node (lf 7046832167) (lf 125351037239320) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 1053944574500405306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510223393) (lf 1103496271069052996) (lf 6510223393) (lf 6510223393))) (node (node (lf 46732801155093) (lf 3449251) (lf 765702103586127908) (lf 46732801155093)) (node (lf 4228259887) (lf 9150539909450900865052) (lf 4228259887) (lf 4228259887)) (node (lf 12175328513094792527882) (lf 1117024657037197376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857656139946) (lf 6789149491433807593480) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 87421711769747) (lf 102263910301754) (lf 972874283515314224) (lf 87421711769747)) (node (lf 9002857885867424759956) (lf 9150666019036560490540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823360118984) (lf 9372062998708729348180) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007221) (lf 6051252709085342334988) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 7674638249566820237332) (lf 9463472261)) (node (lf 2886000675) (lf 100059853537304) (lf 2886000675) (lf 2886000675)) (node (lf 12685058205) (lf 8412670160794827784246) (lf 12685058205) (lf 12685058205)) (node (lf 136903762026697) (lf 1103473178908606496) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1302667) (lf 3424597) (lf 6272640667264605274138) (lf 1302667)) (node (lf 10920940896786848202760) (lf 7379472334386467536924) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 117111747289221) (lf 1026930672914726976) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 7231754255613330292744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7822230220957683957892) (lf 109960491499544) (lf 7969849213937586257956) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 1026930672914923592) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090855) (lf 7010591485112017682440) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1279039888305635348) (lf 126450682822667) (lf 1071957873766760504) (lf 1279039888305635348)) (node (lf 101717107957911) (lf 963869282075672628) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 1144039658134208608) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 747674510937079820) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4899151881) (lf 3244331) (lf 1071938082557460500) (lf 4899151881)) (node (lf 99517413499043) (lf 126450682822680) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551833775) (lf 9150611981338590085174) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060556353690) (lf 1103489671851704356) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 5436088337) (lf 3342687) (lf 7969732118148251156512) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 9150395794262824747036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457663258818) (lf 116554675683392) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911075) (lf 6124994647185017716744) (lf 16040911075) (lf 16040911075))) (node (node (lf 117659959222418) (lf 918820095219302428) (lf 792724800862027814) (lf 117659959222418)) (node (lf 131953275027600) (lf 837764092986343468) (lf 131953275027600) (lf 131953275027600)) (node (lf 6375989323) (lf 8412670172889455689804) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 999873891047030792) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506840682637) (lf 1117009265149542484) (lf 121506840682637) (lf 121506840682637)) (node (lf 31339772813337) (lf 954862083492184116) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 9150639029324633423974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991297) (lf 828739304229896204) (lf 991297) (lf 991297))))) (node (node (node (node (lf 548869) (lf 3162383) (lf 6125039689778361270292) (lf 548869)) (node (lf 10805829787) (lf 954848888546885656) (lf 10805829787) (lf 10805829787)) (node (lf 136351858475188) (lf 9150620987438333214772) (lf 136351858475188) (lf 136351858475188)) (node (lf 1777753) (lf 1103478675124649996) (lf 1777753) (lf 1777753))) (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 7453232285785140805654) (lf 81000833945388945089052676)) (node (lf 127005875364007) (lf 116554675683352) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235326147) (lf 9371846811632964010042) (lf 15235326147) (lf 15235326147)) (node (lf 17114587343) (lf 1103492971728814136) (lf 17114587343) (lf 17114587343))) (node (node (lf 12013707411) (lf 3285391) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 103915460059277) (lf 1116978477548437532) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 1035953265466703936) (lf 14027399305) (lf 14027399305)) (node (lf 8121032777) (lf 6493992579054663139336) (lf 8121032777) (lf 8121032777))) (node (node (lf 48930482233353) (lf 100059853537291) (lf 7674638261661448142890) (lf 48930482233353)) (node (lf 1387137825643986964) (lf 8486457131592242069548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553310987325458780586000) (lf 1117009263874277460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 6124994649384040972300) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 3408153) (lf 738671709728833556) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 1116987273641295896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911276699) (lf 1053942375476887606) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 1103496267847827476) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 253969) (lf 3244363) (lf 7674755344256643710998) (lf 253969)) (node (lf 3825606693) (lf 136347495694360) (lf 3825606693) (lf 3825606693)) (node (lf 117111478853827) (lf 9150611983537613340730) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 134704133898320) (lf 7181492323) (lf 7181492323))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 7969786163542802956324) (lf 83418980840614172431630340)) (node (lf 7449468971) (lf 1035913683048071196) (lf 7449468971) (lf 7449468971)) (node (lf 15772246211) (lf 8412634141893413404744) (lf 15772246211) (lf 15772246211)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 10537361555) (lf 109955995140107) (lf 7969849224932702535736) (lf 10537361555)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 1080978823360086160) (lf 1080981565830070358) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800679) (lf 7010483400919983849484) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 828743702276407316) (lf 10000375941)) (node (lf 15235063971) (lf 1144014369366392856) (lf 15235063971) (lf 15235063971)) (node (lf 35738356244535) (lf 9150539923744552026166) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006221000) (lf 1103486373048336416) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 1695903) (lf 3359063) (lf 6789167515727921758234) (lf 1695903)) (node (lf 58827831877675) (lf 8412490002516081475612) (lf 58827831877675) (lf 58827831877675)) (node (lf 7822338331541218279556) (lf 1117002666804314176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 5534689829625983565832) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 47832446984211) (lf 6442647563) (lf 882795693897973796) (lf 47832446984211)) (node (lf 4362477615) (lf 7822230229749414133804) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 1117002666804510792) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 7231979435594699227144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88521223397525) (lf 136347495432203) (lf 999903577860980798) (lf 88521223397525)) (node (lf 105015642841255) (lf 1053941275965259828) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522516036) (lf 1144040757645852768) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 7969759128750899150860) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 109960827576452) (lf 3375405) (lf 6125039690877872898070) (lf 109960827576452)) (node (lf 125906229502117) (lf 139646432968728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298398) (lf 9150639002936354357302) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810645) (lf 1103503965503078436) (lf 1810645) (lf 1810645))) (node (node (lf 11879456909) (lf 3424613) (lf 7010510433512864399392) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 819740900531290140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 1080980466318344256) (lf 1646665) (lf 1646665)) (node (lf 130857387704486) (lf 7674521149379438624776) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 13745439023113) (lf 85771235885084) (lf 7674674288259443916838) (lf 13745439023113)) (node (lf 3959857203) (lf 900814488306450476) (lf 3959857203) (lf 3959857203)) (node (lf 1712335) (lf 1026932871938179148) (lf 1712335) (lf 1712335)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 8117288054694580748428) (lf 1080981567642140758) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66524816023607) (lf 8855392017465150701620) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 9150666053121420951658) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 6272568606372032331796) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 7010483405318030360596) (lf 286731)) (node (lf 10671579287) (lf 1035913683047514136) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 7822257256844736544822) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603545) (lf 1103496267310956556) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112709673787525) (lf 3522875) (lf 7010555464011580047382) (lf 112709673787525)) (node (lf 126456052433063) (lf 1117009263874179096) (lf 126456052433063) (lf 126456052433063)) (node (lf 14161633475) (lf 8855392020763685584954) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915261587614) (lf 134702523285560) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 14161207443) (lf 3359091) (lf 7969741127546529169444) (lf 14161207443)) (node (lf 846773498580123812) (lf 8633977032190565351452) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119310502109321) (lf 1144039658134208576) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098538) (lf 7453223270889304653832) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 84628054252196339615170568) (lf 1026920779927552054) (lf 7010591507102250238000) (lf 84628054252196339615170568)) (node (lf 101716973740181) (lf 9371909854331165917228) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 9150611997831264501844) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 7674521151578461880332) (lf 2007219) (lf 2007219)))) (node (node (node (lf 872488965) (lf 3162395) (lf 7674593213570546450452) (lf 872488965)) (node (lf 88521290514576) (lf 954862082686615576) (lf 88521290514576) (lf 88521290514576)) (node (lf 855787295844221082) (lf 7822320307239519846454) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426767385) (lf 1103472078725873686) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 385055) (lf 3178833) (lf 6272613645666841002010) (lf 385055)) (node (lf 7046897701) (lf 1117018059967332376) (lf 7046897701) (lf 7046897701)) (node (lf 125908377182403) (lf 9150639005135377612858) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 134706147213416) (lf 15369789603) (lf 15369789603))) (node (node (lf 99516339626117) (lf 85771235328024) (lf 7453313358275015016484) (lf 99516339626117)) (node (lf 11879702699) (lf 1144000075715575836) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 954873078608461896) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 6494019600652427411464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12550660251) (lf 116553870213131) (lf 7453367412465659838520) (lf 12550660251)) (node (lf 34638307581975) (lf 8633895980591412068404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 8855473100950141190230) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 6125057699778824273932) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 12013887651) (lf 102261024309272) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 9150548930943806783542) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967087259) (lf 1103500666699710496) (lf 14967087259) (lf 14967087259))) (node (node (lf 1140957193) (lf 3227993) (lf 8191120065332397817882) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 6715425576528734748700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172896167501956) (lf 112156629106752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 134155788370084) (lf 6124985639985762959368) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 84023517546408279848181766) (lf 131950724382744) (lf 999889284209819684) (lf 84023517546408279848181766)) (node (lf 7583834161) (lf 9150395803058917769260) (lf 7583834161) (lf 7583834161)) (node (lf 936861435992506508) (lf 8855464086054305038408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735727) (lf 7674728314962298044424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914386186389) (lf 954873077803057159) (lf 972891875701358672) (lf 103914386186389)) (node (lf 855785096552530086) (lf 7822320306140008218676) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510599237843) (lf 1117024657037197408) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114579134) (lf 7674638245168773726220) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 1138699) (lf 3309873) (lf 7674566193072293806102) (lf 1138699)) (node (lf 1026919682631049378) (lf 109957605818392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738356228129) (lf 918836583665762362) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832803997) (lf 1103483074916057126) (lf 14832803997) (lf 14832803997))) (node (node (lf 14026940553) (lf 3359079) (lf 7010555469509138186272) (lf 14026940553)) (node (lf 24741897609229) (lf 9371765730346996776988) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 1026938369496236096) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 6051225685288554807304) (lf 7047274597) (lf 7047274597))) (node (node (lf 31338296188951) (lf 94567328645164) (lf 8781478932684030279718) (lf 31338296188951)) (node (lf 12148170915) (lf 94564442964012) (lf 12148170915) (lf 12148170915)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414157133615890572) (lf 136347495694343) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362543157) (lf 9150548929844295155764) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419557713788950) (lf 1103463281693196296) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 7969714097152671875092) (lf 1138821)) (node (lf 14966579351) (lf 1144000075715018776) (lf 14966579351) (lf 14966579351)) (node (lf 1414164371814563866) (lf 8486340043499488362550) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882121) (lf 1103464382010146836) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 112711552835717) (lf 3440961) (lf 7969822184643240591382) (lf 112711552835717)) (node (lf 2617548809) (lf 1053959967663112216) (lf 2617548809) (lf 2617548809)) (node (lf 55530505183301) (lf 9150548933142830039098) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338081) (lf 1103503967247908926) (lf 6510338081) (lf 6510338081))) (node (node (lf 1220629) (lf 3506547) (lf 6789167521225479897124) (lf 1220629)) (node (lf 846773498580074636) (lf 954848889352650780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 58829174317131) (lf 1144040757645852736) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962027) (lf 738665112659066888) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85231410240267290920763402) (lf 102263910039610) (lf 7969849220534656024624) (lf 85231410240267290920763402)) (node (lf 103916265447573) (lf 1144008871808598060) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 8855491114249139077204) (lf 132505178579145) (lf 132505178579145)) (node (lf 134155586912434) (lf 6789095450437302304780) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 1409392645) (lf 3293467) (lf 7674611227969055965204) (lf 1409392645)) (node (lf 10805821584) (lf 1080962874132037656) (lf 10805821584) (lf 10805821584)) (node (lf 12685107381) (lf 918834385984782390) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297449857048) (lf 1103500666028621846) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1187979) (lf 3293521) (lf 6125057707475405668378) (lf 1187979)) (node (lf 7046832137) (lf 1117024657037197336) (lf 7046832137) (lf 7046832137)) (node (lf 125908377215173) (lf 918844280247222336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 6051162634893771505672) (lf 15772442819) (lf 15772442819))) (node (node (lf 810733704834072708) (lf 102263909990424) (lf 828752498369429540) (lf 810733704834072708)) (node (lf 11745452199) (lf 9150611967044938924060) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920055308) (lf 9371900862525073948744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361578709332567834702) (lf 7674638242969750470664) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143888236565) (lf 117657073008704) (lf 909828286778523704) (lf 18143888236565)) (node (lf 93696104703966975552176150) (lf 9150422829054728552500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761491) (lf 1035953265466703968) (lf 1761491) (lf 1761491)) (node (lf 16712106200) (lf 7969732107153134878732) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 188423) (lf 3457321) (lf 7969930269934786052116) (lf 188423)) (node (lf 3557138469) (lf 116553870213144) (lf 3557138469) (lf 3557138469)) (node (lf 105015911309471) (lf 1053942375477149750) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967005339) (lf 1103473179177041956) (lf 14967005339) (lf 14967005339))) (node (node (lf 2214731785) (lf 3211615) (lf 6125057710773940551712) (lf 2214731785)) (node (lf 129204227498147) (lf 8412526031313100505116) (lf 129204227498147) (lf 129204227498147)) (node (lf 15503909065) (lf 1080976068271767616) (lf 15503909065) (lf 15503909065)) (node (lf 61029942616103) (lf 7969660047360073564168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 118209782145171) (lf 819740903416971292) (lf 6789194543922755797030) (lf 118209782145171)) (node (lf 97318457409680) (lf 7379517379178834346028) (lf 97318457409680) (lf 97318457409680)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 909801898499457032) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223348365) (lf 1080973871060746312) (lf 88521223348365) (lf 88521223348365)) (node (lf 855784546461073558) (lf 9150485879449511854132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510599237829) (lf 9150621013826612281444) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040481) (lf 7231952416195958210572) (lf 1040481) (lf 1040481)))) (node (node (node (lf 614411) (lf 3473717) (lf 6493992586751244533782) (lf 614411)) (node (lf 1026919682631049348) (lf 1144024264971190296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362477601) (lf 1026922976333267002) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701855) (lf 1103500667102363686) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7674638256168252833928) (lf 3539303) (lf 7231952427191074488352) (lf 7674638256168252833928)) (node (lf 1351106279510458380) (lf 900805692213428252) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933703852041) (lf 1117010363385823296) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642341) (lf 6493974564656153624584) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 48932092846103) (lf 1116987274916986924) (lf 882796793409601574) (lf 48932092846103)) (node (lf 12282388627) (lf 1080958476085624876) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 8412679184486756958292) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 7453151215494289850380) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 4228128799) (lf 1117021359777448042) (lf 4228128799) (lf 4228128799)) (node (lf 8120639541) (lf 1080962874132398132) (lf 8120639541) (lf 8120639541)) (node (lf 14967054551) (lf 1103496267042521096) (lf 14967054551) (lf 14967054551)) (node (lf 3260681) (lf 6051225691885624573972) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 7969687075554907602964) (lf 90117)) (node (lf 4228112407) (lf 85766202163224) (lf 4228112407) (lf 4228112407)) (node (lf 12416630964) (lf 9150611980239078457396) (lf 12416630964) (lf 12416630964)) (node (lf 14430134423) (lf 1103469879031496716) (lf 14430134423) (lf 14430134423))) (node (node (lf 1155085) (lf 3473719) (lf 6494001593950499291158) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 1080976068271767576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 1144016568389730362) (lf 1614019) (lf 1614019)) (node (lf 14967038159) (lf 134701986414640) (lf 14967038159) (lf 14967038159))) (node (node (lf 5570256915) (lf 3506539) (lf 855771897110446112) (lf 5570256915)) (node (lf 97318390292621) (lf 1035913683047809052) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 131948912312384) (lf 14564270277) (lf 14564270277)) (node (lf 7047258185) (lf 720650714149552136) (lf 7047258185) (lf 7047258185))) (node (node (lf 48929945329673) (lf 954862086377865268) (lf 999890383721447462) (lf 48929945329673)) (node (lf 1387139475112869924) (lf 918828888426643500) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192781) (lf 1035944469373648980) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899)))) (node (node (node (lf 1335435) (lf 3277079) (lf 7010501419716539875348) (lf 1335435)) (node (lf 53328528777241) (lf 94564442800152) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648923) (lf 100062001102902) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332377) (lf 1103483073708097556) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 7527046286980976582794) (lf 3408201) (lf 7453367393773962166294) (lf 7527046286980976582794)) (node (lf 3825524745) (lf 126450683084824) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 1080966172667281466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 1103500669115629636) (lf 1859683) (lf 1859683))) (node (node (lf 46732801187861) (lf 3473785) (lf 6789194542823244169252) (lf 46732801187861)) (node (lf 7449485359) (lf 9371900838335818137628) (lf 7449485359) (lf 7449485359)) (node (lf 13893214411) (lf 1144046255204073536) (lf 13893214411) (lf 13893214411)) (node (lf 130857655943338) (lf 7010510420318724866056) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 102815008792731) (lf 1026922978950807610) (lf 8781623053369664536624) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 9372026947921477763116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 941365585509941392) (lf 1026938369496318038) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 6125039685380314759180) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 792714905257377812) (lf 10000343173)) (node (lf 11208532131) (lf 900819985864507416) (lf 11208532131) (lf 11208532131)) (node (lf 12684992669) (lf 8486457137089800208438) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962530504) (lf 1103475377931894816) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 1433739) (lf 3473749) (lf 6789149501329412243482) (lf 1433739)) (node (lf 10920940896786848186376) (lf 7527046286976412385308) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 125907840311429) (lf 1035937872303685696) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 7453115184498247565320) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 954862087519248516) (lf 112159514787864) (lf 8191210142822503530532) (lf 954862087519248516)) (node (lf 16040583343) (lf 6715425585324827770924) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 1035937872303882312) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 7969822176946659196936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1279039888305635340) (lf 128652189450304) (lf 882809987549134910) (lf 1279039888305635340)) (node (lf 105015777091751) (lf 98962489475124) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1053968763756265568) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 6789167508031340363788) (lf 1810621) (lf 1810621)))) (node (node (node (lf 79791760533807327459983364) (lf 3260715) (lf 5903651740395191353366) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 128649974513688) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551833759) (lf 9371972910223507357750) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060556288154) (lf 1103492970386636836) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 5436219409) (lf 3514795) (lf 738678306798600224) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 9371756723147742019612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200129730) (lf 1026937269984591936) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407143526567) (lf 6493929528659879837704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117659959279767) (lf 954848892238331932) (lf 7010591501604692099110) (lf 117659959279767)) (node (lf 131953275011216) (lf 7379535393577343860780) (lf 131953275011216) (lf 131953275011216)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 1071931485487693832) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914386137229) (lf 117654187327495) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279136309) (lf 8412670159695316156468) (lf 66524279136309) (lf 66524279136309)) (node (lf 9002984002601856041108) (lf 9150666050922397696102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 925793) (lf 855760901994168332) (lf 925793) (lf 925793))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 6272613642368306118676) (lf 155655)) (node (lf 10805829783) (lf 963856087935844376) (lf 10805829783) (lf 10805829783)) (node (lf 16644513974) (lf 9150666023434607001652) (lf 16644513974) (lf 16644513974)) (node (lf 53332287348821) (lf 1103483073171226636) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 81000834017446539126980612) (lf 3440955) (lf 7674593214670058078230) (lf 81000834017446539126980612)) (node (lf 100067236438178) (lf 1026937269984591896) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663171) (lf 918836585008037946) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 1103496270263746616) (lf 17114587295) (lf 17114587295))) (node (node (lf 14161191059) (lf 3309935) (lf 6789149506826970382372) (lf 14161191059)) (node (lf 103915728511141) (lf 1144000075715313692) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270217) (lf 1053967664244621376) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 48932092911641) (lf 100064886784054) (lf 7969786166841337839658) (lf 48932092911641)) (node (lf 1387139475112755220) (lf 8634031084182186917932) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901283135817486237712) (lf 1144030862041153620) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1666396739890462770) (lf 6272568601973985820684) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597603) (lf 3424537) (lf 6494001592850987663380) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 819754091852234776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911211163) (lf 1080963973643763766) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 1103503964429336596) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 385041) (lf 3293515) (lf 936831192845123606) (lf 385041)) (node (lf 3288637449) (lf 139646433230872) (lf 3288637449) (lf 3288637449)) (node (lf 125907571876035) (lf 9371972912422530613306) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 1103503968992739416) (lf 15504023779) (lf 15504023779))) (node (node (lf 99516339626131) (lf 3383707) (lf 792723701350400036) (lf 99516339626131)) (node (lf 4228243495) (lf 1053928081825988636) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929895) (lf 8191102041038283653128) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12550643867) (lf 109960491499584) (lf 8191210153817619808312) (lf 12550643867)) (node (lf 34638441930791) (lf 7822239241346715402292) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 1117010363385905238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800663) (lf 7453205258689818394636) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 7231979442191768993812) (lf 11074117765)) (node (lf 11476983971) (lf 102258876825624) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956091) (lf 9371900852629469298742) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354006204616) (lf 1103489671583268896) (lf 136354006204616) (lf 136354006204616))) (node (node (lf 1695919) (lf 3408215) (lf 7010528444612839030810) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 8633850931400998748188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 1144024264971190336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 5682263782215928414216) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 84022336846697872777953286) (lf 9328918552) (lf 909817291662245924) (lf 84022336846697872777953286)) (node (lf 4362477613) (lf 810742497369554988) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 1144024264971386952) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058063) (lf 7674701293364533772296) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88521223397517) (lf 136348770959424) (lf 7969930296323065118788) (lf 88521223397517)) (node (lf 105015642841239) (lf 1080962874132135988) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 1080992560946430048) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773386943) (lf 765688909446594572) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 109960827576452) (lf 3457325) (lf 6493974572352735019030) (lf 109960827576452)) (node (lf 125905692565637) (lf 918844280247222296) (lf 125905692565637) (lf 125905692565637)) (node (lf 1144019321196232862) (lf 9150666024534118629430) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1810637) (lf 134701181108260) (lf 1810637) (lf 1810637))) (node (node (lf 14026940557) (lf 3457381) (lf 7674593220167616217120) (lf 14026940557)) (node (lf 1417261) (lf 8412535038512355262492) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 1117009263874179136) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243941) (lf 7969669054559328321544) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 31337759301653) (lf 1026906486276390940) (lf 7969822193439333613606) (lf 31337759301653)) (node (lf 3959873587) (lf 918828887084367916) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 1053954470105055308) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 6051198665889813790732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8117414157133615939732) (lf 126450683084811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655833) (lf 9150539922645040398388) (lf 3825655833) (lf 3825655833)) (node (lf 52232775720983) (lf 9372063010803357253738) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 7231844334202947633172) (lf 286739)) (node (lf 12819095707) (lf 1053928081825431576) (lf 12819095707) (lf 12819095707)) (node (lf 32439015923739) (lf 7896044233139708969014) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348809) (lf 1103500665357533196) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 95118293082253) (lf 3162431) (lf 7674638250666331865110) (lf 95118293082253)) (node (lf 1035927981531652258) (lf 1144030862041055256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 1103489673596534846) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 12013756563) (lf 3391859) (lf 8191102056431446442020) (lf 12013756563)) (node (lf 792728653582860428) (lf 8855337961075482624028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311039013001) (lf 1053968763756265536) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545428901930) (lf 7674584199774221926408) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 84628054252200188107210760) (lf 1080963975456096310) (lf 828759095439196208) (lf 84628054252200188107210760)) (node (lf 103915996995749) (lf 1026915279752134700) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858317001) (lf 8634112170965712289876) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 747678908983590932) (lf 1409359877)) (node (lf 88521290514576) (lf 963869282075574296) (lf 88521290514576) (lf 88521290514576)) (node (lf 855787295844155546) (lf 900819987475267638) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103971162662587912732344344) (lf 1103483073842315286) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 647199) (lf 3211601) (lf 6789122479731647971354) (lf 647199)) (node (lf 7046733833) (lf 1144039658134208536) (lf 7046733833) (lf 7046733833)) (node (lf 117111747322053) (lf 9150666026733141884986) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525670533) (lf 94560952975371) (lf 7674674287159932289060) (lf 117108525670533)) (node (lf 11879702695) (lf 8486529180390187106332) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 8412670170690432434248) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 765686710423339016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12550627475) (lf 116557561364544) (lf 7674728341350577111096) (lf 12550627475)) (node (lf 93694038668630720082395158) (lf 9150404814656219037748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745107) (lf 9150621006130030886998) (lf 1745107) (lf 1745107)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 7674728321559367811092) (lf 13221798021)) (node (lf 15235113123) (lf 1116994970222805016) (lf 15235113123) (lf 15235113123)) (node (lf 69823216705591) (lf 9371909859828724056118) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832787659) (lf 1103503965234642976) (lf 14832787659) (lf 14832787659))) (node (node (lf 2214731789) (lf 3277145) (lf 8781415875692177211418) (lf 2214731789)) (node (lf 102816082665643) (lf 6862999529118679597084) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430052547) (lf 1026932871938015296) (lf 14430052547) (lf 14430052547)) (node (lf 1099004218327990436) (lf 6493920521460625080328) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 84023517546408279781031942) (lf 136348770959384) (lf 1071946878650482724) (lf 84023517546408279781031942)) (node (lf 91882494649641645491191824) (lf 9371756731943835041836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990906280989769868) (lf 9150611991234194735176) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485287) (lf 7969876220142187741192) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 121506572230805) (lf 109957605818375) (lf 8781623070961850581072) (lf 121506572230805)) (node (lf 855785096552530070) (lf 7896107282434980642868) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311307530437) (lf 1144046255204073568) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203706269886) (lf 7969786150348663422988) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 106507) (lf 3375413) (lf 7969714098252183502870) (lf 106507)) (node (lf 1026915284114751620) (lf 1026930672914726936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356162593) (lf 954865381221597242) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 1103489671985922086) (lf 14832738461) (lf 14832738461))) (node (node (lf 11879587985) (lf 3408231) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 26941055082509) (lf 837755296893321244) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 1035945568885194816) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161895) (lf 6272586614173472079880) (lf 7584161895) (lf 7584161895))) (node (node (lf 48930482233367) (lf 94564442800139) (lf 7674701309857208188966) (lf 48930482233367)) (node (lf 12148170899) (lf 1026915279751872556) (lf 12148170899) (lf 12148170899)) (node (lf 16040714443) (lf 8855473095452583051340) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 6789068428839538032652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 136347495694347) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 1026919677798645812) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610110882003) (lf 1103469878763061256) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 720657311219318804) (lf 1204357)) (node (lf 14966841503) (lf 810742494416699416) (lf 14966841503) (lf 14966841503)) (node (lf 1414162721943142426) (lf 9150422830154240180278) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106505241) (lf 1103469879568367636) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112711552966797) (lf 3547567) (lf 828744801788035094) (lf 112711552966797)) (node (lf 7046750245) (lf 1080981565829988376) (lf 7046750245) (lf 7046750245)) (node (lf 55531042054213) (lf 9371909862027747311674) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288977) (lf 134702925938750) (lf 6510288977) (lf 6510288977))) (node (node (lf 46732801122323) (lf 3539315) (lf 7010528450110397169700) (lf 46732801122323)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 12175202411205714526218) (lf 1080992560946430016) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407411765419) (lf 8781388844198808289288) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10404098780955983101962) (lf 918836587893719098) (lf 855780693203468336) (lf 10404098780955983101962)) (node (lf 101716973625493) (lf 9150611975841031946284) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 9150639019429028773972) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040053) (lf 7010456379322219577356) (lf 2040053) (lf 2040053)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 765693307493105684) (lf 2483134469)) (node (lf 10805805200) (lf 1116991671687872536) (lf 10805805200) (lf 10805805200)) (node (lf 12685107373) (lf 9150503894947532996662) (lf 12685107373) (lf 12685107373)) (node (lf 119311441764553) (lf 1103472078994309146) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1302673) (lf 3342673) (lf 6789140494130157486106) (lf 1302673)) (node (lf 7046897673) (lf 1144046255204073496) (lf 7046897673) (lf 7046897673)) (node (lf 117111478853765) (lf 954873077803057216) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 6124949611188743929864) (lf 15772442787) (lf 15772442787))) (node (node (lf 954848892909928580) (lf 4295163911) (lf 8781478931584518651940) (lf 954848892909928580)) (node (lf 12819226795) (lf 8634112140179386712092) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 963880277863219272) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 7969786148149640167432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888236557) (lf 6442975239) (lf 936849884542795832) (lf 18143888236557)) (node (lf 93696104730989123407757334) (lf 900818886352961588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134467) (lf 1053967664244621408) (lf 14430134467) (lf 14430134467)) (node (lf 16712106168) (lf 738667311682322444) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 319495) (lf 3522857) (lf 8191291198819703324692) (lf 319495)) (node (lf 6778363941) (lf 117653516058648) (lf 6778363941) (lf 6778363941)) (node (lf 140200551866551) (lf 1080963973644025910) (lf 140200551866551) (lf 140200551866551)) (node (lf 14966939803) (lf 1103475378200330276) (lf 14966939803) (lf 14966939803))) (node (node (lf 3288473609) (lf 3244383) (lf 6493992592248802672672) (lf 3288473609)) (node (lf 129205167038635) (lf 8486313007608072929308) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430101699) (lf 1117004865827602496) (lf 14430101699) (lf 14430101699)) (node (lf 13208400242012188368994) (lf 666607518621007880) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 118209782210711) (lf 837755301926486044) (lf 7010555472807673069606) (lf 118209782210711)) (node (lf 131953275027628) (lf 7822239236948668891180) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436465227) (lf 9150666034429723279432) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 7969930263337716285448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638229) (lf 1026932874555457612) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515577) (lf 918833286473154612) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 9150639028225121796196) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040449) (lf 7453313345080875483148) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1155211) (lf 3506485) (lf 6789140491931134230550) (lf 1155211)) (node (lf 1368103) (lf 954875276826345496) (lf 1368103) (lf 1368103)) (node (lf 11806208975238511067168) (lf 1035930175722225722) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 12913288357932668993614) (lf 134701315325990) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1204243) (lf 3359083) (lf 7674674284960909033504) (lf 1204243)) (node (lf 1351104630041640972) (lf 954848888547180572) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729796874249) (lf 1144031961552699456) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 6789122469836043321352) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 18143619751945) (lf 837768496066019380) (lf 909818391173873702) (lf 18143619751945)) (node (lf 12550824099) (lf 1116987273641459756) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 8855401042256591503444) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 7674512144379207122956) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6375612447) (lf 774704900767711256) (lf 6375612447) (lf 6375612447)) (node (lf 4362543129) (lf 1116991671688233012) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881943) (lf 134699302060040) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 693635713455046676) (lf 155653)) (node (lf 6375596055) (lf 900805692213133336) (lf 6375596055) (lf 6375596055)) (node (lf 136351858475188) (lf 9371972909123995729972) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967038103) (lf 1103472078054785036) (lf 14967038103) (lf 14967038103))) (node (node (lf 42334217805837) (lf 3522871) (lf 6789149499130388987926) (lf 42334217805837)) (node (lf 100617059360931) (lf 1117004865827602456) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624713411) (lf 7896107285733515526202) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1103486374658949176) (lf 17114587351) (lf 17114587351))) (node (node (lf 10134659219) (lf 3539307) (lf 999887085186564128) (lf 10134659219)) (node (lf 103915460059301) (lf 1053928081825726492) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 136347495694400) (lf 13490495625) (lf 13490495625)) (node (lf 8121098345) (lf 6125057697579801018376) (lf 8121098345) (lf 8121098345))) (node (node (lf 48932092846101) (lf 98965375418420) (lf 1071947978162110502) (lf 48932092846101)) (node (lf 1387139475112869908) (lf 954857685445673004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192777) (lf 1053958868151566420) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 3293463) (lf 7453223277486374420500) (lf 1597579)) (node (lf 53330676293661) (lf 1026915279751708696) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399583387) (lf 1026920777310011446) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 1103486372243030036) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 7527046286980775231620) (lf 3162443) (lf 7674728322658879438870) (lf 7527046286980775231620)) (node (lf 7046897703) (lf 128649974775832) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115943860034904068) (lf 1116994970223116346) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 134703328591940) (lf 6913040483) (lf 6913040483))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 7010555471708161441828) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 963856088607408156) (lf 3154468903) (lf 3154468903)) (node (lf 13758980291) (lf 1144050653250650176) (lf 13758980291) (lf 13758980291)) (node (lf 129207784521898) (lf 7453232278088559411208) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10671595675) (lf 1080966174479351866) (lf 1071953475720249392) (lf 10671595675)) (node (lf 9002857884217955877012) (lf 9372062976718496792620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855378520966094717072) (lf 1035945568885276758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 6272613637970259607564) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 7010591491709087449108) (lf 11074084997)) (node (lf 11476967587) (lf 100062001020952) (lf 11476967587) (lf 11476967587)) (node (lf 851282596235411612) (lf 8634031089679745056822) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 119311374647496) (lf 1103478676466827296) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 1695883) (lf 3490133) (lf 7453232287984164061210) (lf 1695883)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 1053952271081603136) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 7674476113383164837896) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1237015) (lf 116557561364504) (lf 855774096133701668) (lf 1237015)) (node (lf 1450033) (lf 810742495222071340) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 1053952271081799752) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090831) (lf 828737105206640648) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1279038238836817932) (lf 131948912050187) (lf 936853183077679166) (lf 1279038238836817932)) (node (lf 105015777091735) (lf 1026919677798383668) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 1080990361923141728) (lf 46734814781461) (lf 46734814781461)) (node (lf 16376365244) (lf 7010528436916257636364) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 110510650499205) (lf 3309867) (lf 7010456384819777716246) (lf 110510650499205)) (node (lf 125906229436579) (lf 131948912050200) (lf 125906229436579) (lf 125906229436579)) (node (lf 860289795624386718) (lf 9150620988537844842550) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120960373571738) (lf 1103496268921569316) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9731940489) (lf 3375461) (lf 6494001599448057430048) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 6863008536317934354460) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 126458200178888) (lf 1035944469373550656) (lf 126458200178888) (lf 126458200178888)) (node (lf 15504007335) (lf 6789077433839769534472) (lf 15504007335) (lf 15504007335))) (node (node (lf 963870386419851410) (lf 963856091493089308) (lf 7231952430489609371686) (lf 963870386419851410)) (node (lf 1466419) (lf 837764095133827116) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 8855401037858544992332) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 5534689831825006821388) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506572181645) (lf 117654187327499) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543159) (lf 8486457135990288580660) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 9372026979807314968678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925761) (lf 5682272796012252938260) (lf 925761) (lf 925761))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 6493974571253223391252) (lf 548871)) (node (lf 12819112095) (lf 85768349646872) (lf 12819112095) (lf 12819112095)) (node (lf 16644513972) (lf 9372062981116543303732) (lf 16644513972) (lf 16644513972)) (node (lf 48934106603593) (lf 1103489670241091596) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 81000834017453136196747268) (lf 3473723) (lf 7969741119849947774998) (lf 81000834017453136196747268)) (node (lf 126455515504802) (lf 1053958868151468056) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728707) (lf 9150503897146556252218) (lf 1728707) (lf 1728707)) (node (lf 140202699579599) (lf 1103500668310323256) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403111059) (lf 3342703) (lf 7010510435711887654948) (lf 10403111059)) (node (lf 97318390243469) (lf 900805693824106524) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013061) (lf 1080989262411497536) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 7010501413119470108680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48932092846089) (lf 100062001020939) (lf 792726999885283370) (lf 48932092846089)) (node (lf 103916265447603) (lf 8855392013067104190508) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901350691461298487312) (lf 8486529211176512684116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 7231799293808627335180) (lf 2007267) (lf 2007267)))) (node (node (node (lf 873787397950750852) (lf 3490073) (lf 6789149498030877360148) (lf 873787397950750852)) (node (lf 87046201075363972919820304) (lf 98960341893144) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 102816351084699) (lf 1116992771199598646) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287234073) (lf 134700107366420) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 253963) (lf 3342667) (lf 6051252716781923729434) (lf 253963)) (node (lf 7046832165) (lf 1035953265466703896) (lf 7046832165) (lf 7046832165)) (node (lf 117111747289283) (lf 9150620990736868098106) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 1103512765085892696) (lf 15772459235) (lf 15772459235))) (node (node (lf 117108525670547) (lf 85771235328007) (lf 8781442902787499622436) (lf 117108525670547)) (node (lf 7449468967) (lf 1080949679992864796) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 747672311913824264) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102815008776339) (lf 112155286831115) (lf 855785091249979448) (lf 102815008776339)) (node (lf 34638441930775) (lf 819754094670823476) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 1144031961552781398) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7969714092754625363980) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221601413) (lf 3326241) (lf 7969849205141493235732) (lf 13221601413)) (node (lf 12013854883) (lf 900822184887795736) (lf 12013854883) (lf 12013854883)) (node (lf 35738356211759) (lf 963870382258569270) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967087315) (lf 1103492970118201376) (lf 14967087315) (lf 14967087315))) (node (node (lf 927837191354318986) (lf 3178841) (lf 7453250302382673575962) (lf 927837191354318986)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 954875276826345536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 84023517438318590189256710) (lf 128649974185995) (lf 936838889426518052) (lf 84023517438318590189256710)) (node (lf 7583703085) (lf 8633886968994110799916) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 8486529204579442917448) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 855758702970912776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 103914654638235) (lf 139646432968715) (lf 936856481612562500) (lf 103914654638235)) (node (lf 100617327796375) (lf 1116991671687970868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1117021358502264928) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114710238) (lf 6789194529629104635916) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 13422895236) (lf 3506477) (lf 6789122477532624715798) (lf 13422895236)) (node (lf 125906229436549) (lf 954873077803057176) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019320927797406) (lf 9372062982216054931510) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810589) (lf 1103512761596231716) (lf 1810589) (lf 1810589))) (node (node (lf 10805715081) (lf 3506533) (lf 747685506053357600) (lf 10805715081)) (node (lf 26941055131685) (lf 8633895967397272535068) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1144030862041055296) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 675614717875765256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 48929945346069) (lf 1116978478823964700) (lf 8191183122324250886182) (lf 48929945346069)) (node (lf 12282405043) (lf 954857684640202796) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 1117004865827766348) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 6124985642184786214924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414157133615939724) (lf 131948912312331) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120639543) (lf 9371900851529957670964) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822162) (lf 9372063014101892137072) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3350935) (lf 6789077440436839301140) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 7453205263087864905748) (lf 548883)) (node (lf 14966579355) (lf 1080949679992307736) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814629418) (lf 837769592691966006) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 1103503963892465676) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 112710479126669) (lf 3309887) (lf 792716004769005590) (lf 112710479126669)) (node (lf 3288653861) (lf 117654187327512) (lf 3288653861) (lf 3288653861)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1103496270666399806) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14161240211) (lf 3424627) (lf 747687705076613156) (lf 14161240211)) (node (lf 846773498580123788) (lf 9150485866255372320796) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 972891882211803272) (lf 1080990361923141696) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630361895557480490) (lf 7969732104954111623176) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84628054252200188107194376) (lf 1116992772475125814) (lf 7231979457584931782704) (lf 84628054252200188107194376)) (node (lf 99517816152213) (lf 1080958476085887020) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 8855473099850629562452) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 6494019607249497178132) (lf 2483101701)) (node (lf 10805821596) (lf 98962489376792) (lf 10805821596) (lf 10805821596)) (node (lf 846779546229620890) (lf 8412616117599299239990) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103972048106303450790821912) (lf 1103489670912180246) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 647215) (lf 3244369) (lf 7010483408616565243930) (lf 647215)) (node (lf 3825606665) (lf 1080990361923141656) (lf 3825606665) (lf 3825606665)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 5682227753418909384712) (lf 15504007363) (lf 15504007363))) (node (node (lf 117110136348821) (lf 98965375057944) (lf 7969822192339821985828) (lf 117110136348821)) (node (lf 12819243183) (lf 8634103132980131954716) (lf 12819243183) (lf 12819243183)) (node (lf 44535388872717) (lf 8634031099575349706824) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 6789194527430081380360) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6862900449933387776138) (lf 117653516058631) (lf 882806689014251576) (lf 6862900449933387776138)) (node (lf 93696104730989123407855654) (lf 837768491032854580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7674755343157132083220) (lf 7231862348606289805445)) (node (lf 8338730055520019054755) (lf 1144016568389681176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 96111964126363120197550110) (lf 1026920777310273590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832722075) (lf 134700912672800) (lf 14832722075) (lf 14832722075))) (node (node (lf 3288473613) (lf 3342681) (lf 7453277323980437848090) (lf 3288473613)) (node (lf 129204361732267) (lf 810733699129049116) (lf 129204361732267) (lf 129204361732267)) (node (lf 15503794371) (lf 1035940071326974016) (lf 15503794371) (lf 15503794371)) (node (lf 134155788124324) (lf 6789068426640514777096) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 100615985488019) (lf 139646432641035) (lf 6789167522324991524902) (lf 100615985488019)) (node (lf 132503030849709) (lf 6863008545114027376684) (lf 132503030849709) (lf 132503030849709)) (node (lf 990904631520952460) (lf 8855473093253559795784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485263) (lf 882780300735184904) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 103914386186381) (lf 109957605818379) (lf 1071975465952804952) (lf 103914386186381)) (node (lf 828762948696850582) (lf 900818887963639860) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311307530389) (lf 1144050653250650208) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040505) (lf 792710507210866700) (lf 1040505) (lf 1040505)))) (node (node (node (lf 221195) (lf 3391797) (lf 720658410730946582) (lf 221195)) (node (lf 1026919682161262724) (lf 1080973869248479256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592289) (lf 963872580610555962) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911))) (node (node (lf 14027071633) (lf 3424615) (lf 792721502327144480) (lf 14027071633)) (node (lf 11068262641749675245580) (lf 837755299040804892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57729259970569) (lf 1053959967663112256) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 6051252706886319079432) (lf 8121032807) (lf 8121032807))) (node (node (lf 31337759301641) (lf 94567328907308) (lf 7969849215037097885734) (lf 31337759301641)) (node (lf 12550856883) (lf 1035922479140831276) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 9150666036628746534988) (lf 1827023) (lf 1827023)) (node (lf 16175186128) (lf 7010429357724455305228) (lf 16175186128) (lf 16175186128))) (node (node (lf 2214846491) (lf 136348770959456) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 1035926877187604532) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384979) (lf 1103483072902791176) (lf 14564384979) (lf 14564384979)) (node (lf 3211529) (lf 675621314945531924) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 6125057704176870785044) (lf 1335429)) (node (lf 8191210140627843104918) (lf 94562295316504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 900819985864589366) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882073) (lf 1103472078591655956) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 7231979443291280621590) (lf 6346382602072256233604)) (node (lf 3825606695) (lf 1117010363385823256) (lf 3825606695) (lf 3825606695)) (node (lf 55531042086981) (lf 1026922976333529146) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 1103512763341062206) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 29139004497941) (lf 3252619) (lf 7674611236765148987428) (lf 29139004497941)) (node (lf 3288719403) (lf 8634031075386093895708) (lf 3288719403) (lf 3288719403)) (node (lf 99740291179273090748661770) (lf 1117021358502264896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 6272640657369000624136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10404224881745549475850) (lf 954865384912748602) (lf 7969930285327948841008) (lf 10404224881745549475850)) (node (lf 103915996881045) (lf 9371972904725949218860) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 9150666041026793046100) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007269) (lf 7453178237092054122508) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 6789194534027151147028) (lf 4630618117)) (node (lf 1335331) (lf 1144013269854748696) (lf 1335331) (lf 1335331)) (node (lf 12685107357) (lf 7896161326730020814902) (lf 12685107357) (lf 12685107357)) (node (lf 136903762043093) (lf 1103489671180615706) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1433745) (lf 3375445) (lf 7453223280784909303834) (lf 1433745)) (node (lf 10920940896786848202788) (lf 6641602571436743295004) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 125907571875973) (lf 963880277192015936) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 6272523563778688778248) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 954862087519248530) (lf 4295163915) (lf 7231979450987862016036) (lf 954862087519248530)) (node (lf 16040452267) (lf 9150638988642703196188) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301387) (lf 8412679177889687191624) (lf 121510062301387) (lf 121510062301387)) (node (lf 110621361578709332299202606) (lf 792708308187611144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 15944730714125) (lf 6442975243) (lf 972878681561825336) (lf 15944730714125)) (node (lf 105015777091763) (lf 918833285130879028) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 1080989262411497568) (lf 14430134419) (lf 14430134419)) (node (lf 136905573990584) (lf 6494001588452941152268) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1122313) (lf 3162411) (lf 936830093333495828) (lf 1122313)) (node (lf 6778429477) (lf 6442975256) (lf 6778429477) (lf 6778429477)) (node (lf 140200551866543) (lf 1116992771199860790) (lf 140200551866543) (lf 140200551866543)) (node (lf 14161633435) (lf 1103483074781839396) (lf 14161633435) (lf 14161633435))) (node (node (lf 5435957257) (lf 3277151) (lf 6789140497428692369440) (lf 5435957257)) (node (lf 102816082649251) (lf 8633886960198017777692) (lf 102816082649251) (lf 102816082649251)) (node (lf 15503909059) (lf 1144026463994478656) (lf 15503909059) (lf 15503909059)) (node (lf 108203214782563847118798886) (lf 5903633718300100444168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 100066162565266) (lf 85766202163211) (lf 7674638259462424887334) (lf 100066162565266)) (node (lf 1080961229026328720) (lf 8412535047308448284716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376005711) (lf 9372062992111659581512) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 936823496263729160) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506840682645) (lf 1117004867103031372) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953558581) (lf 8412634130898297126964) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307415701) (lf 9150666049822886068324) (lf 119311307415701) (lf 119311307415701)) (node (lf 991345) (lf 7674674273965792755724) (lf 991345) (lf 991345)))) (node (node (node (lf 1269899) (lf 3522869) (lf 7010501420816051503126) (lf 1269899)) (node (lf 3691372583) (lf 112156629106712) (lf 3691372583) (lf 3691372583)) (node (lf 1597507) (lf 1053944574500143162) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 1103512761730449446) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1543675923) (lf 3391851) (lf 7969822190140798730272) (lf 1543675923)) (node (lf 1351106279510409228) (lf 963856087936139292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57730333745161) (lf 125351037239360) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161893) (lf 7010483398720960593928) (lf 7584161893) (lf 7584161893))) (node (node (lf 31338296188949) (lf 98960341893131) (lf 7969930279830390702118) (lf 31338296188949)) (node (lf 12550824083) (lf 1144008871808335916) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 9150548947436481200212) (lf 62128917192783) (lf 62128917192783)) (node (lf 16174940336) (lf 7969660049559096819724) (lf 16174940336) (lf 16174940336))) (node (node (lf 2080595991) (lf 810733698323546136) (lf 2080595991) (lf 2080595991)) (node (lf 8120705081) (lf 1144013269855109172) (lf 8120705081) (lf 8120705081)) (node (lf 14564384919) (lf 1103463281961631756) (lf 14564384919) (lf 14564384919)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 6051252713483388846100) (lf 286725)) (node (lf 6375858207) (lf 918820090991050776) (lf 6375858207) (lf 6375858207)) (node (lf 136351858475188) (lf 8634112153373526245428) (lf 136351858475188) (lf 136351858475188)) (node (lf 999917878962176150) (lf 1103473177566429196) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 80999653353768227677749252) (lf 3359035) (lf 7010510428015306260502) (lf 80999653353768227677749252)) (node (lf 127005875298467) (lf 963886874261880856) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 900822186498523194) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 1103489673193881656) (lf 14967038111) (lf 14967038111))) (node (node (lf 10403094675) (lf 3162479) (lf 1071944679627227168) (lf 10403094675)) (node (lf 95119232770189) (lf 1080949679992602652) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 139646433230912) (lf 14564335817) (lf 14564335817)) (node (lf 7584161865) (lf 6272631650169745866760) (lf 7584161865) (lf 7584161865))) (node (node (lf 31338296188937) (lf 1116991672963498036) (lf 7010555475006696325162) (lf 31338296188937)) (node (lf 11363446580124630417428) (lf 8412670155297269645356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53331750363153) (lf 1080980466318442580) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 5903633720499123699724) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 3326231) (lf 7674584206371291693076) (lf 1335443)) (node (lf 53330676293657) (lf 1080958476085461016) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276715) (lf 1035927976698970166) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 1103489670777962516) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 139275) (lf 3195211) (lf 882787997316579350) (lf 139275)) (node (lf 7046750217) (lf 131948912312344) (lf 7046750217) (lf 7046750217)) (node (lf 112713432342723) (lf 1144016568389992506) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 134703731245130) (lf 7181475939) (lf 7181475939))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 7674638258362913259556) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 1026906483659112476) (lf 4228243499) (lf 4228243499)) (node (lf 15772262603) (lf 918844281589432392) (lf 15772262603) (lf 15772262603)) (node (lf 1071985919098699946) (lf 7674593206973476683784) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102814874558611) (lf 1116994971498381370) (lf 7674701319752812838968) (lf 102814874558611)) (node (lf 9002857885867424645268) (lf 819754092523339828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080978823360118928) (lf 1053959967663194198) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 6789122472035066576908) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 7969822183543728963604) (lf 13221568645)) (node (lf 12013838499) (lf 1116992771199516696) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 136354006221012) (lf 1103483074513403936) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 1433759) (lf 3539285) (lf 6494019610548032061466) (lf 1433759)) (node (lf 58826892337187) (lf 774704904257503260) (lf 58826892337187) (lf 58826892337187)) (node (lf 8412670172896167502018) (lf 1080973869248479296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134550210374361710628) (lf 630578721601978376) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 47832447000599) (lf 6442647559) (lf 7674728330355460833316) (lf 47832447000599)) (node (lf 3288719405) (lf 7379508371979579588652) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 1080973869248675912) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192090799) (lf 8781478916191355863048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1279039888305586188) (lf 131950724382784) (lf 972881980096708670) (lf 1279039888305586188)) (node (lf 101717107859607) (lf 1035926877187342388) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1117019159478976608) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7453250294686092181516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9664798852) (lf 3326251) (lf 6051252714582900473878) (lf 9664798852)) (node (lf 99517413499013) (lf 136347495432216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019321196298414) (lf 9371981917422762115126) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 122059885199514) (lf 1103500666968145956) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 10805715085) (lf 3391845) (lf 6789149504627947126816) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 819740898383806492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 126458200178882) (lf 1053958868151468096) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911015) (lf 7010438362724686807048) (lf 16040911015) (lf 16040911015))) (node (node (lf 18143619768341) (lf 85768349646859) (lf 7453313359374526644262) (lf 18143619768341)) (node (lf 3691421747) (lf 9371783753541599313964) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 9150548943038434689100) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 5682263784414951669772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6936696433977169445004) (lf 117657073090646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737953558553) (lf 8634031088580233429044) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834291348) (lf 9372063008604333998182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 794689) (lf 5903633724897170210836) (lf 794689) (lf 794689))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 6789122476433113088020) (lf 155659)) (node (lf 14966595743) (lf 1026906483658555416) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1103492968776024076) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 95117487743109) (lf 3506491) (lf 747680008495218710) (lf 95117487743109)) (node (lf 126456052375714) (lf 1080980466318344216) (lf 126456052375714) (lf 126456052375714)) (node (lf 1859779) (lf 954865382027067450) (lf 1859779) (lf 1859779)) (node (lf 140202699579551) (lf 1103503966845255736) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12013723795) (lf 3482023) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 103915460010125) (lf 8412616103305648078876) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 1117018059967332416) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098570) (lf 7231862342004387381256) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 84628054252200188107210772) (lf 100064887046198) (lf 828755796904312874) (lf 84628054252200188107210772)) (node (lf 101716973740197) (lf 9150539918246993887276) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 8634103163766457532500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 7453160222693544607756) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1089541) (lf 3522841) (lf 7010510426915794632724) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 900818886352863256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 855787295844221098) (lf 1144014369366474806) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769369) (lf 1103469879702585366) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 647179) (lf 3490125) (lf 6125039693076896153626) (lf 647179)) (node (lf 3825508361) (lf 1080989262411497496) (lf 3825508361) (lf 3825508361)) (node (lf 125907840311491) (lf 9371981919621785370682) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 134705073422430) (lf 15369789635) (lf 15369789635))) (node (node (lf 117110136283283) (lf 85763786211335) (lf 7010591500505180471332) (lf 117110136283283)) (node (lf 7449600047) (lf 1116978477548699676) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 7896161336625625464904) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 8781397851398063046664) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671579283) (lf 112159514787904) (lf 8781505964177399201848) (lf 10671579283)) (node (lf 31339772698647) (lf 8412535051706494795828) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9150611998930776129622) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 720652913172807692) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 855765300040679444) (lf 11074183301)) (node (lf 15235080355) (lf 963872580610506776) (lf 15235080355) (lf 15235080355)) (node (lf 69823350956087) (lf 8486466144289054965814) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967087307) (lf 1103496268653133856) (lf 14967087307) (lf 14967087307))) (node (node (lf 1187857) (lf 3211609) (lf 7674611231267590848538) (lf 1187857)) (node (lf 90068884532267570048622602) (lf 9371720694350722990108) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8412670172895966150788) (lf 963882476215304256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134155788370116) (lf 6051198663690790535176) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 84023517546404981246148614) (lf 128652189450264) (lf 972867686445547556) (lf 84023517546404981246148614)) (node (lf 62126769446957) (lf 8855247897879028072492) (lf 62126769446957) (lf 62126769446957)) (node (lf 990906280989769924) (lf 8634103157169387765832) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735759) (lf 7453367386077380771848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86322065875085) (lf 139647305891904) (lf 972885278631592004) (lf 86322065875085)) (node (lf 105015642742935) (lf 1144013269854847028) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 1144042956669141088) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114710206) (lf 7010555458514021908492) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 13422952585) (lf 3522861) (lf 7010483406417541988374) (lf 13422952585)) (node (lf 810742502000967812) (lf 963880277192015896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9371806279240076607646) (lf 900822184887844922) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 1103475378334548006) (lf 14832804045) (lf 14832804045))) (node (node (lf 11879456905) (lf 3539301) (lf 6789194540624220913696) (lf 11879456905)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 117654187327552) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 5903651732698609958920) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 18143619768329) (lf 94562295316491) (lf 828753597881057318) (lf 18143619768329)) (node (lf 12550840499) (lf 963864884029161516) (lf 12550840499) (lf 12550840499)) (node (lf 1695947) (lf 1144026463994642508) (lf 1695947) (lf 1695947)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8117414155484147122316) (lf 131950724382816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66524279136281) (lf 963869282746941492) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 1103458883646619656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 7010438369321756573716) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 7674566191972782178324) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 1116978477548142616) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371814629402) (lf 8412553067204515938358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348761) (lf 134699570495500) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112711552868493) (lf 3350935) (lf 7010591492808599076886) (lf 112711552868493)) (node (lf 3825524773) (lf 1026938369496236056) (lf 3825524773) (lf 3825524773)) (node (lf 46734412161093) (lf 963872581281824826) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1103500668712976446) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7748434236364146507923) (lf 3473779) (lf 8781397866791225835556) (lf 7748434236364146507923)) (node (lf 846771849111306380) (lf 918820092333621276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 1117019159478976576) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 8191093033839028895752) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269787) (lf 102258876825611) (lf 7674701315354766327856) (lf 1269787)) (node (lf 103916265447589) (lf 1116987273641721900) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595529) (lf 9150621005030519259220) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 6789167512429386874900) (lf 4630585349)) (node (lf 88521290514576) (lf 1026919677798285336) (lf 88521290514576) (lf 88521290514576)) (node (lf 855786745484361882) (lf 9371846809433940754486) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048137830297584074776) (lf 1103496267982045206) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 81605370723245044590002182) (lf 3260753) (lf 7969714100451206758426) (lf 81605370723245044590002182)) (node (lf 7046897713) (lf 1117019159478976536) (lf 7046897713) (lf 7046897713)) (node (lf 112713432342661) (lf 9372062984415078187066) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 5903588682303826657288) (lf 15504007331) (lf 15504007331))) (node (node (lf 117110136283269) (lf 100064886702104) (lf 8191183121224739258404) (lf 117110136283269)) (node (lf 16040468655) (lf 8855464061865049227292) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104516) (lf 9150539933640156676168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438291503) (lf 7010555456314998652936) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1286173) (lf 117653516058635) (lf 7674755362948341383224) (lf 1286173)) (node (lf 93696104730989123407855638) (lf 837768493180338228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 9372026971011221946454) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543862660726840) (lf 7674584201973245181964) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 73735) (lf 3408169) (lf 909808495569223700) (lf 73735)) (node (lf 1351717) (lf 109955995140120) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 1035927976699232310) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967005387) (lf 1103512761327796256) (lf 14967005387) (lf 14967005387))) (node (node (lf 5435957261) (lf 3162463) (lf 828747000811290650) (lf 5435957261)) (node (lf 102815948431523) (lf 810733701276532764) (lf 102815948431523) (lf 102815948431523)) (node (lf 15503843529) (lf 1053954470104891456) (lf 15503843529) (lf 15503843529)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532435) (lf 810733704162213916) (lf 765703203097755686) (lf 118208171532435)) (node (lf 132503030833297) (lf 819749694476828716) (lf 132503030833297) (lf 132503030833297)) (node (lf 990906280989720716) (lf 9150620998433449492552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773485231) (lf 7674755336560062316552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572230797) (lf 109960491696200) (lf 121506572230797) (lf 121506572230797)) (node (lf 855785096552431766) (lf 8412616116499787612212) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 117112149942421) (lf 8855473108646722584676) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040497) (lf 7010591487311040937996) (lf 1040497) (lf 1040497)))) (node (node (node (lf 352267) (lf 3424565) (lf 6125057705276382412822) (lf 352267)) (node (lf 8412526040113556504708) (lf 1117002666804314136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 102261024358458) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 14027202705) (lf 3457383) (lf 7010591498306157215776) (lf 14027202705)) (node (lf 1351106279510458404) (lf 9371783744745506291740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57730333810761) (lf 1080981565829988416) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 6125039683181291503624) (lf 7047274569) (lf 7047274569))) (node (node (lf 48929945346057) (lf 1026915282369413164) (lf 855775195645329446) (lf 48929945346057)) (node (lf 12282388643) (lf 1053936877918748716) (lf 12282388643) (lf 12282388643)) (node (lf 1958095) (lf 963886874932985940) (lf 1958095) (lf 1958095)) (node (lf 16175186096) (lf 7231790286609372577804) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214846487) (lf 139646433230859) (lf 2214846487) (lf 2214846487)) (node (lf 3825639449) (lf 1053941275965521972) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1103489669972656136) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 5903651739295679725588) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 6272631656766815633428) (lf 1597573)) (node (lf 1318945) (lf 900814488306286616) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 954863182198341686) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 1103473178103300116) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 7969849206241004863510) (lf 7526974222789667537028)) (node (lf 3288653833) (lf 1144031961552699416) (lf 3288653833) (lf 3288653833)) (node (lf 97926090784102505085681668) (lf 1035930175722487866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288929) (lf 1103492972534120516) (lf 6510288929) (lf 6510288929))) (node (node (lf 46731190542357) (lf 3408249) (lf 7969759141945038684196) (lf 46731190542357)) (node (lf 3288719399) (lf 8855392004271011168284) (lf 3288719399) (lf 3288719399)) (node (lf 12175328513094859710474) (lf 1144042956669141056) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 130857656139978) (lf 6494001586253917896712) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10404224882845061103626) (lf 963872584167505978) (lf 936845486496284720) (lf 10404224882845061103626)) (node (lf 9002857885867424759972) (lf 9150638997438796218412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178546321) (lf 9372026969911710318676) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007253) (lf 7969687071156861091852) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 7010555462912068419604) (lf 4630683653)) (node (lf 2885984291) (lf 837769590141796376) (lf 2885984291) (lf 2885984291)) (node (lf 12685058221) (lf 954863183003811894) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 1103472079396962336) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1695889) (lf 3391829) (lf 738675008263716890) (lf 1695889)) (node (lf 10920940896786177097736) (lf 774704902110019612) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 125908377247941) (lf 109957605818432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069))) (node (node (lf 954862087049461892) (lf 9328656408) (lf 7674701308757696561188) (lf 954862087049461892)) (node (lf 12819226791) (lf 9150666010240467468316) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 9150548940839411433544) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361574202983892762670) (lf 8781442887394336833544) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143888187405) (lf 9328918592) (lf 999900279326097464) (lf 18143888187405)) (node (lf 101717107957927) (lf 954862082686713908) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 1117018059967332448) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 6789149493632830849036) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1677860873) (lf 3195179) (lf 999880488116797460) (lf 1677860873)) (node (lf 55528894341157) (lf 125351036977176) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 1144014369366736950) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060556353738) (lf 1103486373316771876) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 3288604689) (lf 3318163) (lf 7674584212968361459744) (lf 3288604689)) (node (lf 129205167022243) (lf 8855247889082935050268) (lf 129205167022243) (lf 129205167022243)) (node (lf 117661570236610) (lf 963886874261880896) (lf 117661570236610) (lf 117661570236610)) (node (lf 13208400238713586335782) (lf 6051207670890045292552) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 117658348609682) (lf 85771235622940) (lf 7969786164642314584102) (lf 117658348609682)) (node (lf 1080961229026328720) (lf 9371765739143089799212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 7449747535) (lf 954875277631717452) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 972852293282758664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914654638221) (lf 116557561462868) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825655861) (lf 9150503893848021368884) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 9372026978707803340900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991329) (lf 7969822179145682452492) (lf 991329) (lf 991329)))) (node (node (node (lf 1400971) (lf 3359031) (lf 7674584207470803320854) (lf 1400971)) (node (lf 6912598055) (lf 1026932871938015256) (lf 6912598055) (lf 6912598055)) (node (lf 5033730115) (lf 1080966172667019322) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932668928030) (lf 1103483075587145776) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1812111379) (lf 3441003) (lf 828750299346173984) (lf 1812111379)) (node (lf 97318390292645) (lf 85768349941788) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 126450683084864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738633) (lf 7674566185375712411656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48930482233365) (lf 98965375156276) (lf 936839988938145830) (lf 48930482233365)) (node (lf 6863008549520194945170) (lf 7896107278036934131756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 9371909876321398472788) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 4228112411) (lf 819740897712504856) (lf 4228112411) (lf 4228112411)) (node (lf 8120639513) (lf 8634103146174271488052) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 1103464381473275916) (lf 14967038163) (lf 14967038163)) (node (lf 3195149) (lf 6789095454835348815892) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p40705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f129b5c34325914da60c4822aa6cf082c42946b98d7200b2435c87903d3243c43541e783d21f0c0f347b98c7e1ee27d5cfab037606e47bc4fab9f5606f480a52ed83fe016c1d892eca6cb1a449b1c5b90cc94d863a187d2912b237c44a48ad912e22b29afc5990a9d4d763fe8831924a20c29adc0fd02ce052a9acc7e5045d4d5e10580cca6ab00ac2675353848609ca42fc85f05a1478e03f91e2a6a30cf43b3534f808a01aa034c01d00d14d360768238a697083c11c534981ce08e29a3c20b04714d163ec8b0a901f15dc06640b7901e02da9a1c0412419489e0229226a68303dc98f533f81ee4cf62b580cca617007403352aba556022a572cae5089e2bca941c50500d520860209282901b015c05b8057101a2474410930b02954cee3b7858aa673032c26f533788e608a299ac6db2667244c479533181ee4cba453c927114d4cbe03f833101994cb62fe815ea6570d5c06646818f921a02994c0bf04714a6e05b929b02994c9e19980cca64b13bc2c45323a58208ba990c0bf01960d6298fc56901994c7605f8360a63702042b380f701994c66018808aa62f22c42c5531581d21df2989c59d0199204e40980b6a623015c0b7814ca61f02ec0638358a61b1c34290530b87520a2a8ffc69723fd24a63fb88b49013202405b49139252244c3c553098906137a983c057006e13d403153058d2e163a943c0b7250e08ba432c8df10c94c0e19b8766a603032c2d452ff843217ec0af489f923a227a97ec10524ed495692a92caa5574aac05b52fb848a09ba405c80b016d47fe05b858f23fe202297cc3370ee94bde0748358a533090c94c52f5809e090c1375269820a49a2978c05701a24bc2979c7b508194bc6043806325df1fdc40052ed8202052a165c41105954bae20683d2a5d301dc165488992522222973d29d10914b96021920ca5c722ec44b8806a5c3219446f8804a5bf03a41868358a5bb0e6c20652b380f603a418692b2a5b703cc11c47ed8fda22ea96cc04700d92c7696c811d02422c7296cca8d0246284a96bc333051521664878858a5ab02ec95152d3866649aa968c7db0fce373a408c811016d22fe49488bea59f0da41c252cd81de4a8a965c369070511be109846e902f205c49387f4a59315b406652a981ca4aa2938c0bb018249c293bc21724ed4b1e0768230a5730da495c528d859a217e05b928d10bd2176492885ca58b142403752c384360332428c91d10a14b0642487f7923a1fda95fc0430a1601b295ec16f04514aee02c80b72536054a95cc3832492105a443c92b110d4ade07a8238a56b083411c47ff924e1ffa93cc78b24f22392959c04b01394ac6493885ea55f07d40dd92ad816e0224955c809124a1ff2954c07b008202723f6c0b70fda204a953c80d016d4a96076927aa547010c03352a18102159c066529fa53602da438c871016d4a7648e8820a537208448e880c90e3203c90f814a8fd71fac438481d924a2072939c0b724e61fca94cc33f07860a2a41bc909106d4a5e28084caa52b084c2355293867611aa948c1fd02954a3e19f83d4909f24944274833924e20ca931c0bb24c54a36493880aa5170cd42355289908a08aa943d27310894a1605d8358a50703940334853820a0572411c8231212214a940c81d124a1fca93fc84724fb249c40b527b808a019a93cc92b122109e603f827890ab1fac42a48fd925223f293bc3c502b909e619d82e484e309c400e8278a4eb14440365273924a2022938c049013949be05d80bd08dd49b619f926b84860a2a934c21702b9499e19f926584860a32931c0bd08d54986023806aa4bf007c8f9c02b04dd11a602391f288cf11a40638466a4bb1d243e748858f3e12cc33785de8fe31fc44425249a492221a92dc24d049e1e6292cc79b0c821ee292bc0950aad495648f8875925221d2928c7a124a1494e07a8236a4a30db41d0524f843611ac0658690a49b4864016524b809609ca43fc92b10fd49264958872876f051c1db4915922a1e2a460c59d0ef120b649088c08f771e6c3dd47ef8fde20b2923c0f306b149163cd87b88bdb17b445e88c992562322921c43108660dec1715241a47a1e6291fc83f10ef248443b523d804e00a435e523b84a60cf4171523986760b8291bc33905c516ae33585270a9d16862d080bf0b5548d63d6844f076948ce30692318b5e1722917c01b00521322916c247048a10d2915c431086a01fc122833b05c548a630285ff022d489e0778066a44b0e540848138a44710ec21a4893924a224a910c0bf019208ca90fc9091045487621c836f073d486e062802ca433091c1248798a42f15bc26f52158eea1df4909c337242315e4066520f81da082c119520d81da019a905c0ed0a2201a246bc92511ad08ee082813a846b08ec05d8234a4132df421d8c828f7b1e6c3de52078ad616a2902c0c7046d480e077806aa40303cc1b051ff924a22c28fec3370ec947ee1078232a3f315a428091f7890613828f7c56923dd47d62b4850909c147ce078850f00d147c62b4850909bd47be28485a8a3db09b4132802ca3d71e3c8f4c67323cf110c3e251e58ce61f128f1c33d05c9478612582e091cf24a447351dfa3be361c3078da8a3bf18543108d7aa3bb16d42db802ca3b70dac2248414a3b3476430a8619197d476665e862b19dd475e14083e50579) (ReplayFast.packedGroup 6 0x52ae339809b03e1300660087050dfa300a600cc0b0e023002a54c6a50d89529e2d7860b0b9523c647888e4a94b16e43304143820e06d209ec143003604f2a51c40107a552862d98884a93f0cec236549d8b66177aa4dc0eb0b4d526624584e0a92f1b0ca4ac8e311fd524e10492b689a31ac413186d0898f131c00f84d0a92303ac050548f890a1322a46c367291721f41c154898f2a1b4aa43c6690b661782a42c7870d85520e1b78434a90322fc47386c30f0a1722a3fc5b30bc951f613483a4a8f712e42d885e2890f1e4c36886cf00a6121c26454798b621782a3bc36d074521a647d8868a8eb12fc3695473a4924b3aa38c2db244551be3968712a8db1ab438f546b8cd6149c32f54698cda519e0d58660a8cb1ac401654638942227445954618d621abc016545f8b66197a995c3552655517621d87c4a8b71d4406649eb826a0e924e0c9c113d5516609181c4a8af107c3e2545585b61c82a29c6ad0da1514616d842e93831f9c4e0544f86d2106aa26c24505c5512e03c807728931a9c38a446f867610ac237544780f2158c404544580f6039c0665443803609baa20c7c30a9d50fe3358664a87b120c28184dea6674ccc36e53ab84524eac043543b809a027aa1cc39b009e09d2a1bc20f01ea4cf2a1ac03900b2034ca18890b286720743fe5431837e021aa17c7a10f3a09d2a16c6b30e3d225619084731022225422a542b8082027aa14c3370ee615b43b054278d0650962dc865ea847084408681b4a843021c9d5822aa83f044c1b781b4a83b17dc32f541b84220572a0cc799243200b43578276a82f080c1d8814aa82b041c10481c90369504e24186052741504606b803d0a6a022aa07c1b5022a197aa06c51300dd502e3b985a88d731aec35c54098052042408584e7280f1b843cc54058d7a1e62a01c0c70471500633887c4a7ff0f049fec48f091a1e629fdc1d904694fe6220839e90bf01dc193841110bd1e2e3c58414a7ef122426453f58ad213829f9c13f0ce207b29f8c29b1eb14fbe0209203061a02842cc8362a7db1d3c3e653eb866a0d629f4c335248d4f9e1b6839ea7cb142c03553e38aea139a9f0c55d10114f7e010815ca7bb085c06653db806213bc29a93d980c64f5e9778088a7ab08640ae53d38eaa1f329e8c7cb0d214f3e10b8238a513207494453cd8d5a1b3a9e5c217066a0f1423253c98e861c8a9e3c33706b14bb6430929d25d94f1610692daa7870ca495353c18196168a9dfc21b08c94ef62218316a7770cd410d933ea773086c90853b78276050c084839ea76b1acc39253b38c7616c444253b18e8a03329b5c21726d54ebe36b84e0a75b08ac04493ab8ffe211a9d4c48909994e0e2bc9382a4230d0c90853a78d5a1c929d2c81910014e8e960822aa74315d426f53838f964e0a9cfc83103354bc63fb8819253a4bc4031539d86d210529cdc53501114e6633785e0a72f15a426f53958d3a08aa9c9c549272315a42d1538f83c61f129c6c0eb03ca152c04f538b890613229c4d21904e54e1e3cd87c4a70b4ae409252e78d2a17ac11592e702994c5e40493168f1722443c5538386861d929c0c02704ed4dfe2e38126a6fb120c27352ab90a24aaa9bdc5e90dae139a9bcc66f0f894dde013826ea6eb486413b51f78aee47da9b9c7e910e54dc623283430f994dbe2b484e6a6b716643be53259162162298cc7cb068611b2988c7f10f154c36075854901414c1624184cca5e3049c306814ca55f077c0f087c4891312242438798a55708042ae92a692570804404492790fe21ca492c0f50b4524860b79290923b01cc955491b81a64aba165c0770595246606e9324922b1574982490f80f24c32340c5650d01243603992f0921707dc9ad490983ee4c42483c0732631018e02b8062833301d40cc408b80e6022a046c07301190b3603b82cc833701d40cd419f80ea067a043c073010d147603c851c8507016c141415380b2054a0a6c0590299053e02c814e82a301640a8414b80b2052a28dc0790a35147e03c851e811301cc04442d180ee0b42290c0790a410b3e03b82ce833b01d40ce47b98f361ee247ac921122923a649088f49057248441548e3924223a200bc91d002d234648e88d09033247440c4809924a2022452c925120d226e49288a49123226c448487d913621f2437c89b10dd216e44d885a905f226c41748c591c62312457c8e3115d210e47188429203243c48048f7921e23da475c90f11d51fa649587e891f724ac47d48f1925623c244bc8971219238644b88e091ab225c46a48bb912e22ea450c8971141237e46f890a91bb242446e48d39212234a425c90910952276493889c8f17246c3c5491792321e2a488c9170f151fa6488878a802f1fa400b529182020164948523b80fe48ea91bc07f246d48e603f9238a44b013c91251ef81e247ba052c07b0149028603d80a08da31e7436843a38f420e8a1d2c7a1074914ae040852a85d301fc17442e180fe0b82171c07f05c50b9603f82e4a3c301fc8f042e780fe0b9a2f0c79f0bc1027e03d809e813b01ec04e40a380f6028a367c79d0d9d1b563ce86d48da71e7436945e78f3e179a2f1c79f0bc5177e3cf85de8bcb1e7c2f243a18f420e821d3c7a1074d0e7e3d0839e836b01f40da521d8f42487290bc48b242d480e0229202a417011c905536d861e)) (q (ReplayFast.packedGroup 6 0x6fc9d256058a4e1c7a94fc3b106564a7aa87c09b0aad3bbe21e846a9d9707f4a874eb784ba4b2a75aceb51d9a3acc0dd8eca9d6b3ad475b81bd1ddd3ad60df81b91d694e9604493a5024d57be21e95eeac0714b426744a1806e018c250889d0fe9580635286c2abff04842e755fda6e60e0a79dc29505323ceaa45d48b295157ee44e849eabf33b740bc8efaabef05c476455f582ce3b927f3cfe7030e05bc0bd8fec9fcf57d480781751fcd57d60b4818120d957ce141882302a53ba677481671dad57c614a8f3ca957110ca5555ef8cda06ac0f555ed90ea0e12af5c16f02f63fc2af4c2a11e11579e21c87c4a3cb11048f255e59dee0a8477c55e3854e0ae487255e185fe0d62aefc66d0f89577609092cf10f62314aa455dba0863b4c153902aabb3550496755d7a21e0a9c78955d5853e0a64891548984d252241cf55d385323d72a9fc7c12a7d5746033801d0515573e3c9879704a957361ba95cb887610c2ae4c2112659571e33681f0ab530104ad45275808e49d2ae2c01f004a00ac8ee85e2ab87156c29788a98a36127c44f88a8ab83486c27055bf8aee1382393c6b30e4d56f687a829f21d94ca60649328ab7703fc0de819aa9a3496c14548ab8a3a1cec46f88aa9073104417788390332001400994d0907320e441b886510060b2c0038086ab7310f48f254d1863a5342adbc059040a2042adac4930f3156ce05c848500a200b2ad8c325050556be088860302c956b60e78142ab57080c0a954278cd6148ca1355a981ca01aaad3c1d102855696ad187989133172c4168898ab4715cc38b84930a555686480870eab3f23ec439559d8fbe1f743f08d0296375674acf8a0f02422c6aacfc11d02462a2aaceca3715b2047c5f1559b82be00840665599851a008c06655978e921f32acac5b10f314dbe9b78514ab27010c03648858c822212ac8c49b0b9e230c46388eb10fa1b243c38386ab1f126caa2c6a70d851e063c087832a8956362dc94990cbd562e10694c8ab13149c2aa55878d561b3aac2c8af11d9523e36886cf00a6523aa42c87711c652141c254978e5a1a9ca4b870eab070dcc09783a4ab03110c04d8314aaff12ac25e802caafb013405253b5810201fc9da557ba2aa459c3869170aaf30fb4140916eaaef1a9c362948ba91623baabac031123955ce03d807f04d20c5aab8d001134d55be8c78fe105de464a1d6c3ad221955b60a38f8caad7047caa450a5888e1f3a7c8c08100fa19b43314f8da14a3e442978f8ca14b14c429990a4aad3008c14555678f261b42ab2c49d122f245cab1c8c50b9155864628916aabf1d043bb4fffa01e3ffc0dd8f72aa6754cc43d555d8f3e1f127d4cfe51f5210447c2555b8d8a55664758878aaaf0d9c08e8384aaab0d9c1c255538e7a237c4085551a00e06ec7b54f8580f601f47c28fa8aa9f1d243bb4fcf85e20bb47e7554d9f6a0bbc892554b84b63ff635386c49fcb01fc7fe8fe5037606f48054fe59ffa01ec03f8f6f03723e924c1c6a705921c424b1c63d24892516040807d0cd23f9249ac963130624d409189449307047c08e898292c724c44ab812112c50ede3d983b6aa9316bc30885caaa8f402476682a7203555162e59543870a550643e88c6a7e701ec010801900fa4fcc0f34fe58b6619927c2d54107623f9483181bf1f094f7e06093deaa8301ec03e90af1ff606fc7ca553fa85e0c5aa9ec901111954ee47586c2aa73096ca544ffd80f601fc03e8f97216206fc7fe5537810201f4a9ac5b90d0a199aa93c08100fe4f227d4c07b00fa3e6e7d48f9a93df1f7c3ee89ee9f53549c80881bd1f51222644488809f373e6c85a5533918a172aa98c7df137d54be040807d26c54bbe018806325de241aa96c9cb0fce27d2a95c7e7134154a63a18778a0031f7c4d04f9ba00206fc7cd5527837206ec7ba4fad837a3eb2a92c33904960a32a91d3072a434a040a5551f86664992a8ec04d0141546e4438414aa3309441298798aa2f1e641298434aa2b01dc18e8810aa275244221809eaa2303dc2d3550f82024a6aa86c52b2a1719aca52550980f215844045507857253b48b7550587960572a81c603091a139aa80c17702a153fe0748303014153f607994fb841a0332a7cc0f329ef083c06654f58aee1392a79c33105fe53c612282e0a9db53b479e82a322c153be7f08039209153b615b829d056a3cb26aac6ff0df23552a75c77b29d353a4a7587d70fb63482a75cded0fca3492a74c7dd0faa1f8469154e789a600b2a72c5b928cd538e35386c8a9c3014c9d454dfa992033403e8434a9bb14c42978f76a9b73df40bb8f64a9b315dc3e643bb81ea039c7bd43b387661e0c1dd54d78bf2123c3e686e109c1535601885310111534617794d090cf225c43354d3809e04faa68c08725c24ba2a67c6e70525533641b88030111532e0fe8101033125d619a846492e325c43f38974a6ff00fc9bf54c980fe0cec06654c78b8e18ca40bc4f30b8e205c03154c588521a1423354c381fa04047b34817902e049a94dc05925355306029802ca97f1ad43cc54bd812e0c52a5dc31d047e0bb41664069819602fc034828ca97317f4a5bc211021a0592a5ac5f9296715d427254998ade526294fc1f7253e0542a58c36d08820e82a57c21308560cec23254ad88021ef21b1c0e901410d6e1b180bd06b5) (q (ReplayFast.packedGroup 6 0x2cf43b986e89c6f089c4fe4e2f8f361f14710d51906020ba470dc33d0eed37ce29185991be53826125833905d137ce0408d9f2d3a1f443f187d90fce348a6f7c01d00360ba406381b49b3f02f405d82e9004e06d2046c66b0a4602343ce87c506025a7a6aac10702812b4e30f86210c1634fa08dc61f0c1629ba046c5232d4219ac2ab8b370a4a14b4046830102352b4630a8a868237148c040969d0a4a13343e8935b2d2d0236040969d28460bac3e2879b0fa22b44046811b0efa0cc41748027049603340a081f304125a9470d80391aaa06fc59187d51641046e3ec87e31b3d0236266969d28460bac59e833105d2009c12580cd02820824b528e1b00720484091811b011a200494e8ad30a063aaa59ec319048a09d2569ce771d2a505c71b4ad181025a743e287d105d62b441988b3c95a31e44b4e942305d2009c12580cd02820f640f982091c365a9401c8d55037e2b8c5698ad108a63a5434b8e989aab393c7298e491c5e390406b855d00b20cac48e4b3d81025a743e8877d2d2a5a4a59bd6a10cd6148c29282c50102145c29682eb087606cc21582d70f8a1e6c3ce87d12d4600b4067802f1aaa03dc07a80f10b36167418c969504ae013c7158c011be22c4c59b8b3d037e5a9a59ece45057237ca59bcdef05723822589c79b02462cf459b86a70e2a23fc47186c909362c4c3828b149be337c415c8e209c57395474d8eaf1c2e3a0c6fd8eb103f60c8402b8565123935563ce879b058a155c24a805100a6011c25b831901e60d5caba8c012d4a386c6aa8e2b2d4f2c843828b1e9c5706fc6f982b31c7d3556aba8123167a2cdc59fc6a70e2a23fc471825d0d912cde3ce879b0df62cda37ccd550df22cfa59ec79d0f362cd458886ff1679386e7158e290d2e386ab52ce111c2a1a5c70155759caa3abc34b8ea89c4b38ac7148e251c3e37c42ae80d7040e0cacaba56a18cd6148c18383030a7e0c2404c80972d420204b4e87c50f361f44b5196a52d4e5aa66c487d51b155a9e3cd969d0fa25a9cb5580c70672050cb5456ab85d2009c12581412d53387c70e82951c415a9e0918b2f0faa2cc2b52cbfb0faa2ff2b51c2d303620332b50c3032d3f0204b4e87d10efa5a5eb4a96969d573aac349869d1ca55a7619d821301995a6e3ce87c4ad33172c1ed878907095a5e3ec87e30fce1de43e98d22ad2b0cf43b156938f8a1f4c3cd87e72d253aae72886971d555a4e5e696918faa2f3ab25c209046522ae2b188aa90730c8441c550780ba541aa10c0d328414b9e0fd92e690bf07fc42f53ef81d24fba094c03f0251578e06e964aab8703b403755bd88fe570aaa6d5e32b793f3e7e7954caaf31bd4abc536981b24da2a04c577281159863ca9660a42301ec90853cf81e64f3ab0cc03b2c31575615195d4ad1f0cccae8568d8402067aac4c66b2b1156563cf95949aab1bb46aa539b81ae4e6aa7ec33529f959fe1078690a86300e4a1853db81ae4f6a165c327059524560708914921f158c4874681840e1a02486c031121959c6336967eacbf19a4b38424d849a597ab1ec55b2c7958d60749634ac3f00e4b0f550f8ce6543ab45c20b02bd572608695c88dd71baca5454cf8682533a98cc21b2631544e0759512a9cb19b4a72541b821a506a929c20f24a5242e02c890a920f0344483566b86de59aaab9c43f2ae54e36024938ca4771c6491d51e186724782b43d6792d0e0282b42d68505c55a2629585b3090a1792a33c52b00561244a3382e6ad0f007400f82e3019614aab42c33d2d070cc43bd56818ade14aa34cc699045559fe0d58662acfb19843cb8434acf701d403b944eacf302f405f82e3005614aab3bc579067a0332b3ac5750bf250f2b39c25f05f559c60d59646acdf1eec92286e9067e0f0c2ba85f9287a49ac369566d86ea0f42aa4c1212a9159ae21c842eaa731bc4a9c566986660a42b33c6f104b60afca54966591ce215a094c5c70251598e013801b04e959862188437087648eab2fc3bf051d5976121828eacb70dbc21c8430acb303ac05156578ae60cf438d8760ab630904ad856558d0a5292b29c04f028142de8dc91c10e1a463a7d6c49d29c53e7e7cf8fad216d3b260c28ec8aca303bc1b0564f886a0bfc915564d97ae34cc0918b0e8df71c1c3828d528df31bac37d86f91aad48460729210ac9713e434e858ea8570394a155649848a09cab23c5b30cc1591610a8142ac87035c2af891cac831adc016563f89064e5ab1ec47f0a5e146a91bc24b246d58ee3e6846aac73043493b5489887e5222564d639157a0974564563984b2096c56c475f8ebe33843078d048ebf182c30a8cea8ebb1d74065875eac6f0b6c1885635860658ce026809cac633b640ba8ff2ac5f184430b861d1b1158b6037806d017e007c26f562b8f3e1e6c32556298cde1792a8ac1cb013d4ba60fb80df2535219697488652a294eae0df80d327553e7e0df81b91f3d589e29d9625a90e1322b11c205029558863358552ac3f06fc0698088ac3b206441a53a58072034c9d2561b8f261792b0cc2f30115585e33e88e1104d5856196891c8fdb1fb42c651db8592476ab09c8c710fa0e2ab08c25f07163d5eaac86ca9d8b3d5c2998ec4ac1f17a4348560d8d561b42af8d5f11e5947963d091e4923701d448d560ba88e1fcab04c8750715581e3379478a74b) (ReplayFast.packedGroup 6 0x3412b4fc5cb2d3b182492256919a3a1f9c6e64c0d981a1f84b484c0d981a1f6c5e65695ad2a5a5e3ef87e117855a565fd87e717995a4e19882e8acaf03c403555b3805255d600f813ea92f007c13a546f8b360332a27c5bb00594c5e2068e5ca5a3116c3e940f581ea07b2924c8c511d948ce24984850d9d47ae12982450da13abe31086251a893aae25a95869d33247c43a88bf070a3a563c485ca9d0703d42d44e5587e2584c2e54e5381ee0d82720c79b0f31374e09181211431046e311811a97a72f4c3068bee996b00b41be8bcb8b7a1e62482c7d516152246091812114051f5e22f87d08e27038c98b43058ae61de2046c08d01361f5c18284430e260c6412282e906761f445d647139ba6020429285230cd6026c3eb8e41034a065c1828443058a145c198932f05d203cc07b801d2956155c08c84951b861f143ce84cd175a1f443e684470e52595c38988ff120a20b4448944f196a17342d784d91795390622181ef0cc2170472083191c930914027802c9c830cc4174801d027d374e2e483059ba619ac1824dd38102148c3eb809b088606946e982e91c370cc470d4e2b9c561f6c3f38dc09c5734443ec8cfc9907320c3ec8c769c3f1f6c5fe4defa89e49249654dd3848a4cac18c47d78cd606ac182d1eb0cc1023604683051ba6145c3eb8ddf9bbe37963ed87e71b15377e6708dcb8fb233b23ebc2c50fa21f3422387290f1632d43eb4db78fce360a65ac713120a22449ce8c8f0fce31ca3ebcbbf0fce2f823c5cd850fce339a182c08d1ba6382433586610b821e4c3c785ad294a148c29280810a2e1e2c1828af31b965a543eb888d005a091436984b509bd1f5e16282eb0f8a1f5c3f287db196a36dc6ef83690dd21a9c6f287150f5e11da3ebcdef0fae31fc67b8d0d06d21eac35388f511fe1c526f7cd11241233ec35383690e2a1ba447f8d190f5e23d25d6cdef0fca1f9c5d64def9bde1f643eb8d029bdf348c3f18d069b9719ac29280811bde223401682450f8a0c046e54def8cd6148c29287c506020c246f7859909bd37c667d8bcf8fb233ba579cbcf17fa1f6c5e143059ba60c1428b866b294a19842d6878f1be20b143e887cd088e1ca438988ff120a20b4448939d17962bcc3f287e7194537c616287c50fa21f3418084470e521c4c47f8905105a22449ce8bcb15e61f9c57a81230b964d6c3068c8695e731dc5798123294d2f2e63a87e7192d0c1628b85230cd6529433085ad0f1e1e4c6e983050b912ed624d92328b9317243f287e717f117265e187e317950c16acb87c50fa21f34180830506121ca436882c50e2623fc471882d0b921f9c5f98e2b26b62f522e4c905112223fc4168447058a2f0c5da8bc1082a182c1b585c9174e125423185570b3a53223c5c08d1ba619ac33094a50f162c6e9688b1a9b971df429d86d296372c6c680478b97921e4c3c785ad0cd60b143e287d10f9a0c14223878b1b87370c3f387e51b95370e68087e31a351e2e3a486d11be21f9c6d38ca11b861e2c6dd4df198fa33d46858d130f170da43d786a50f1537be2ab877926b60cf4266801d05d12fde25a86d297932f243f38bf69ba719ac600c6610f1e517258ec3dd2aa92c6e3ec8d1e96270f8caaa488d8986222e13586d28df30974814447791ea23fa20cc2090199023604696a1032e19ac29180810a2e1be46cf8def2d3a3554589879d0f8a0c0418284190fa22c6c1628b1d167e513c445888d111e21dc480884308ee51bc600447786d22cb46c38dd31a06048c2258385038211dc81f4b3f994e1f6c63b4b1d9b9e1f6c6804419976e2f0c5fb82c50a2e1f445fe844b08322234480946f17f22c6e3be853b0da92c4e04085231b3e5a747049423032e19ac29282c50a2e2c4c6f88e41163614ec59f8b1d1c92387a59fc2c5032e508c7048b131bde35542cc8b3f1c9237043ea8dbe9c931a9c38a89051122513c65387d519492cfe6c28b2b1b9e36ec6508d451a02048c24d844b20952c6e1628197284638245898def0aae12542668b1b163a2cfc70fcdc10fae36f258ecdcf0faa373258dc557092a37bc6aa8e091b3e0b1429682eb26b60c043e280671c3e2c7459f8b1a9c8302042918d9f2d3a1f42717cd890fc23382715c49b2b1e48cc3778da49c4b1f846804df18102148c6cf969d0fa237c2710cd8b0fb633826f8c66b0cba38bc5d687d718031f946834bad9ba61f6c6814b13976e2fcc5fb86a70e2a2414448841b06ca0dac1ec8bac8df30234335843b08561f143cd87d12d521e743cd82d7085606cc21d96a10a46149416280810a2e14b417586f92d4600b406780f701ea03c42cd859d005e0c64b4a8257009e38ac6f88b1318011be63ce879b05ae10ac21681b308760234b50866b0a46149404085170a5a0bac2ab84952d4600b4ad98053008e12dc18c83572d2a388472086f925ae4bac1e38e251c8b04840918a0c9c4b387471682b11c451be63ce878d0f361ba470f8123164e2cc459686f9292d387e6fe8e1f00b63892720cdcd0fba372a710cbf317ee2ff45fc8c01292d37ce1118a5e967b584c2e74b378fce1f7c675408d966e367c6f7808d0a76148cb50866b0a4a37cc59e4bcf8fce2f3a5e9c61f0c162f4a5e7c7d9179d2cf659e879d0f8a0c1436a4b3d9b3e16a46f7865d167a1f047104b3d89be1f143c68e092b1a)))) (q (q (ReplayFast.packedGroup 6 0x23d65d2967d0cd6565cb5d808d010223d4a0c94989597595420f87d091eb59f43358ba52d965accacb808d162623d456e8acb166a2c1459d8aed04be1a94b73887911d607a436286c90dde1254b7b8b1091eb19ac3e687292d965acc28b8ad911ea1a9c38788ff10ee238c56d8abf04be5bcca71859929792b6e3f38adb158d23d63e687292d965accacb8b3315d62c0435487b106ce1f843878b3911fe1f449c396e111e92b6e12f96e715d12b66acb851715b22af4b7f8ada96272e94b3e96b32b2e023428b8b4d02462c4c5d88bc716ee344c614825f0d4a1ec41b3838910f221cc47587e9295216bc37786ed19ea33143dc8d1c978f048cb59866b0fce52143e89387083e19842d68c59163a21ec462969e9763342c3f38dba9627048c33587cd0e525accacb8b130fa24e1c20f86610b5a2ec45e38d09184a1aa43d8836708ef11dc3874bb182465acc3f38bb1178f1a9c38788ff105a5a7a5d8c1232b2e315458e887912021c3c3548db89627048cacb8bb116261a9c38788ff10ee5ad45bd96c518592c4e6878d09184a1aa4ad08b129763565c3f09698969b5accacb852301022f1c3e8845d08be03342ce8c0717622d345ff877d04e259a412d86f1050244525e3d5970a2e1f3439496df178a2d14b7f8bc6adbf1f9c28b96df17e62fd4b7fc6a70e1e23fc471953887df0fbc51654658daa1b442619464974b2e946ef56fd86ce0e0a97cd2f90ef94c0e981877ca83319aca0c56fb86ea0f525d2c081011a59f433596bb174a50643ce87c52df65be4b5056fb8b72529421187990d565262b7cc6452489506625a85990d9e1e54a0c56d78cba1e62a0cc79d096a155c36786d50f26012ca0c4ba5acfa19ac5d296cb268b5b5c9a28afeadaf1f6cb6b520581e648141ac56f78b324d6c2ab834501060bf2b72cc5d2dca2e5ab65c43d03565b2ab79c6a729c612542ab87750efa020c39483450e1e21a417e4e1b812a386a5d2cba516353a5674a8388974b0234b3e8af30cd65a8c5d28e2aa4131f646114ba58246145cb798ba504be5a84b7b86a710f22404387872911d6538c24d92090fb25ba465f56f7adba0e2a904cd0710f221ec47588c529c6529c24d8df10f72332a5d2c40f174a4e1c90487d916e15bce28b87db0fce2e6412f86a707e20e2c43c88eb1202538c387849b0e525bcab7ad5432a915bce3ba85991a9520be463882f03295bc60a388c7105e063ab77c797086d1bfe37f958eaddb0894b75c22114695ba62cc8774adcf0d9c1ee8382adcb0d9c1ee825f07055b862d696e0ab43568443c56e38e521dd2b70c41f0cc15ad6acb96b4adbf1f9c5a55585ab0a5512457c8af0a555b761ed87baadb7012c05256d981de0d62b6bc7e716615b561b383e3070556d624895b4974b2e943ec8b96ada718846d156d18ae61dd2457c0cb017e22bab67c6a90e661c3ab66c0f706b15b2e33096c98f1e1f12b62c25f06ce0e22ad2c5730199386e09f81ee980316b42e549279c360b8a457c359060914de025809e811b10ec040808d180214dcad28927270e195421984350f2a0dec1ba96c52d924fb499580cd115e0c52b64d5a508d95b1605d80c90a56007c242809f062e5b0e3678274924f5a94a428c010a2e5a843e896b3088e5a5449396bfad8a5af63ef87e115fd249eacb81232d6a5a646168d1706ce1ec414083df076a249caaa569982461f9c6e38c5d0d520f74b4c9554ad6b048c3ef87e1184633fc58986a92d3321e4480870f0e521f32b48d6bf120b1f8448255a5817a032c1aa852b062a007c04f490386220c54025809f115f03ac3be469b918a173a29bc08d087614dcb5295a51bbd14de16b808d180210ec34d95a52d6a2c6c162851715e638aca2488ff120620b445785372d222cc43ed8afead23145c1628e2b289223fc4168877024649143dd86092d3139061ba8e408a6f1f9c3ec8b0b19ba048c24e85368d37521434d808d05ae5af46008517058a5a84b4a96b32d225b1409196c90fce371c62e86a906ce0f74b618714ad93345c61686a90e2a23fcb63c87707be5552b48c7df0fc233fc57f8c230d52048c589959f0e291a6e162808d1802145cb5095972d661a6ca42d6911c4b1f7c712469bad2a5214b60869b02465b1659787e716111a6e34d8d0518ba36fc1b383dd28925b0eacf83848d371f9c6879449093a23fc481882d115e14de2e7869b0a6d5b0666d87e71ad952163f087df2d2a33f457f8c2319fe3344a24849d02460f8c376948511fd5afe5a087d9165d5ad6b5e96b505fe1b4424995a30a56159c3ba56bdad7a583401482ff060a14aab5ec6ab0da21b3c1358485243614aa182c56706095aee2e081b30cc15ae612e94a8ad6f159c29556b58efa1ddc2b39350ab4b1e6c3e893870f9a109c32995a4ad67116c3e84daf9b7e182c6d756b1893a48c2b40c375297d59f62459680980319b40d58c00a97b2c0424d8af8811b10ec33593872d420234335945d08761e44217967d0362148c040845d265652f406651eba3d60ba2b57c7e70fb22732b56c22504422a826f9cdf316015aae064846cad53089450956a7ad4e1f8c3ee8d88ad4f361c3ef8d9cad4b2cdc7174dd1ad4a1f943f087e71ba15a96b5287df0fba340ab52cd210fc63412b50d6a12d471f7c3f087d51a0d5a86b5087db0fce3752b50cd250fb2) (q (ReplayFast.packedGroup 6 0x349aa33c8ef10b6475a341c79b087a5004a7294672aea53943cd94670d065d8aa72c43d2f05519e3419466a6e702dc46e867c834f10f401381a6a4871ecc1b393728d07539421e879b0b7206aca8b837d06ea0dbc34197190cda1a1c9b2952f2e6202f492197512ef659f2ba8c2392ea152562d8863d292a1784028848309954e06027938096a709745a957838ce64e1abc0c4010f755dfe08c825707495dee339879b087a16c4a4a81332ef6545ab8bc4950d91490e21e81eb2692031c1069242a8d31a9c3885467a8d21e5c2d99466aa2f545c5ff54698cda06ac21e94690cca5064b6754678cda06ac21e843524565c5ca33921d28321004a4f577d90de23babbdc4ad2e015de6b7395591ff95dde0a39094accf0a04b3357758c46295abb9c0ed03e15dc643a8828aedf0a0436e576d8f9e5dae2bc87d0aed31a242918662ae2f10f4b8b8bfea8df0074013813e8b27164ca37576788ba1f3c19e966aaecb17349249544ae671bbca54572384be5bf2b86c1ab2e1955d621e81ab0cda5cccb9194690cca2ffc344868b06fa14acaba9348aec710f41b781ab2cb62ffc21a8253246e519c34487cb0dd25d869fe84e6aebf127459d5723803a009cb91575d887a5d6e3369386aeb312f413757578fc23342baaca5d2ea71f94553575183d607b4ba7c049027d5d3621e95deae97048459e574988061eea3c5c1210f155a1e367805304dd34be2d78916950f2a1c697861714d918363068d3b0c2229c2b3cc0bf0d21519e336866328ce5a1cb3c80c92de55d1e3168d36ae8b03242d157438c4e2f52b37c6ab2cdd5d062dd91ecae7f04440b0573d8b761e62306c60d0c4e2a52543c6130c5a2a1ab9dc13104da0e92b9cd17924ea3cb2b91c13f2e455cce0d5866d087a5ccab9bd57f0d9d5cd61e1842ea93f10d4a4f8430ae2f00740139716adeb0484b7a57338f2e17045ff801d2e2d5cc62369242aac719b4ab1572f8ae214aab96c5b929015cae3a785970ee95b1612296c4ae531aac3695727892e32fab92c12114ed5c8e0f581ef01ce0282b90cb371b115c7e00e802b09915c763ce86ab0f315c6e6b784971a955c6634294e4974f5c64b8943ef8c4218943148a7087d32e9c1f483ee974f0ff45d357198c46189c6a44d399b1618ac69c5717827e5c32b8ad57919fd5c4e5548a770c3e2a42515c3f5145628b41f48a3aa8330304a0c57118ad6148c2a756cf8ae21a421f1c3e32d9d2b4eb80842e84ab095416e80cc8c3318645698a6f152258bc6be46198c325c4cb8846199aee362430c8d30ae27183c3128d3aadc301f40118bfe87eb0fe41fa96e0ae2335243068daaae1f057c1eb4acb8ae22b2a519ca33146a18745f74a338c5e1854519570d887a4d24218820d03d55c2e198970981d20d72b83c431086601fcb80570580fa01fc2194a6f8c5e18543158a6ea7e702e4060823927e5069e0d38bfeae075c0c30e86311a755c0e538861915295c061bd837d00595bfe03e807b03dd5bde3588254ade708e40f656e5819602fc1ae43f587ea0f741f98a46adc30f7c61656df8ce25a6a9a4c1eb269207bab67cc5d07ba3412b62c33105c55ad620187bcad3f0cf43e756998f4a1e9c626568f885e599691d8798abfb121429555a18f3a0dec3588798aac710f4b4d554386ca0e0aa5ec5d3248952562d8863d0bbd0f8e1f183f51845520637494578aee137aa0cc0c70436490a989c79d2b71495e90c826e9f0f0dd422d84309b770dd422d842e9b6f012404e41c1844607026c9c5671b1f48cc2954d09aab252a2442c8852cf92f8e0a38f86910b02345f185b3110a491431e921699cf1f6cb678cfe988b0ccc3bb4c43adca3412620c029003e04e261ec6b70f3130c602480e90139301e030819497ff10d4218833b05c52f9e3ca842e978f21dc4718389178e1b225f1cbe301192f963f38b2e97c719a42d986610f3e5a84a2b87d0978f125408c85e49763556c1c54bab86ea115c2174ba58f3e51725c7c119290d2e2e33485b31713014c02785e4857b599415e4b878fce36225bbc729068a1de25adc375086d2d361b395fc96775514ab188ec966b36fc3f38d0e966719cc92b4b138fc2183c6774b118fbe1f8467e4aed80a61332575c49d29012b762cc950e947b047c51e4ad981de5a3a565c5730f9923d63f087df16e11e2eaa185ce8d3716bc3f444778d3623b2046c081011a59f4292866b2d762e943e6872911ea2b6423b879d28321f14565878b2d66565c28b8aeb15da339465d86a90f622b72576d5972d662bac6db80810a2e1aa438788ff10ee5b9c12b946495d7145c6218c3d18621aa43d78add8e1e23fc4748ada88ef59f43358ba50fae2b6447a87cd0ea21ca4291808d0102145c23b8ce319ce2bb45b64477acfa2e9456c88f52d66565c04684771716363c6c98c4504be5b9c43c88eb2a7111de33587d70f9a1d4439496b32b2e148c040851715ba1f449c3841f0cc216b45888367162603342ce8aeb1b1a1aa423b4b13970e2e2435384778f6211da588c0810a2e2d6c6208aeda6262baa56ec0810a2e2b749898aeb0fc23642575c6a704be1c3ca4a96f295bb1f845c74ad991ea2e94b3e866b0f9a1ca4b5995972d760234040851716922f9c5f28bab0d521ec438788ff11c623a456c8be328322f4456dc6f70db52b66acb953917c9) (ReplayFast.packedGroup 6 0xc5c18c835505d12f365e697df87fa5f7a1ffc3ff14d1605eb2d820d293d446e22081f103da04ac88d581586da52fa17bc2c905ed57d67f38efb2bea3b52c09c2c92f9e6046acf8710afd3103489156f38b6a17928c3c7410e41446e03e802c9f9f01f403f84349f8b3f3c8c38fc505e6446a8c5c0b901825bca88fc0812fd13f4e10d84309f931d9c06386909f733ee48c58fd305e244a27dccfb905da0bcc7e44fb99f720bbc88f4b55889e112c5aa580faf6a601ac06d3630cc6602e2b58690b01302e40618358af1706a4bc558078b721e629b2d3650cc5601619883370e41600e356960d0e8253cc390580185921052ba2c0bb2e895ffebdb8776affb5edcbd557fb8422057abdfc6ad0da25fccbdf51f380a647cc26457f9af6e4f1a9cdc03d27355fde12282e6ad0f1e541239686afeb0dbc1d05631ac6206040b58eeaa887009ca2157f380a61b3abf4c48500593fce3ca86d09db35fa480c8ed902de3fcabf8c2811b055fbe0a697ed801e2022bf5c0fd02995fa6bf48eeb02f641cabf4c16702d23c02bf3c4c90d5e1b42bdcc0e92f715f9638682ccafc70f541e8821702bd5d063ce97db0f3a2f2cba057e1867e0a32befc3f907fe28b2b67d6cf0cc95f761a18766996f15d42704c6d996e112463657c58d5a51b439282452f895f6e1b68798afb314942a757d7a7ea56fc3bd57d5ae5e19920d2c1a50cc15ea6bda8798af3b5e74bd457c9af921df2be9c44b181d5f460198062ae071c344554f359e6a545a537ca6f2e055f3e12c92caaf9b0f54be5c1110f315f2607492f906b15f1e3688795073d5f16392874705c15f0e36887950d5e1ac41d297c1825600b2bdfc6ad0e4a4bec36857bd88160e7abddc37106e600b2bdac3772f695ee6bdb8778a61b013498643c187821e62bdbc0bd017e1d9abd3c5b92f2d3cd6bd38f34af6b0de401657b38ad6168abd5d7ab0ef95ec68cd8f4d053e45dabd7c34105195eb6bd68a6d0c5e34c2bd6c6290c4229c2bd5c5a30ada1ddabd4cc8108a630b2ba3c3a7074a0db42055135a2d644d414c8f42974f2e9cb8997471b115e46ac183a506e200b2bc7d7912f1d5e9e15582951e415e9609a83a6af4714349224f419e8a464c14f916e9b4316f41bc87989a7336847a08d38abab1e5c1e84c138896113c6094da19aba368430f8dd49e8318943108d4a94ab112452a4a879e8241140bd90f68237046c5434f35a2b2575479a4bcd979a0fc41fb8a66af435e84523c3e507f6291abd0cc2d07d6299abcfcc7308a6307abcec44f0896306aa76d4ed05760adc1528f1eaf3704240858798af330de41e85785af0a45641538f34af2f19b432f579586d20d9c60a57938472079a91ac28124695e461f883f91a095e3e5fd83fd1785217e120885eaf1b0a046e3578b8b821982bc2c2a105723c82515c3e914555da642e884487d30fe41f441d783ae1f12b4fc7dd23bd337e66f860f19be18a452d569986620d7266fccdf0c3a2962757cd9d157218446da4a8d9d5e34d43188a8c9eaf3d5c1c1565f997a30740a38a56ab2306ac33255758ede1fb25e6cbcd07f628ea89dc0bd017611b2898d11922761c3489855638906138aa8bcf0b22160a7c89154cb923e1edaa25c33508d9512622d925c9a571274695541982425642925d77d05f9068e21e845f034610c2695c49b1a55490e22e8e2f8ea21f3a5e3c45d2d3e10ba240c6710bc1069e550861d1b45005e00b9563034e1a0c5888dbe858f185416343f5848a492a0d3c7df034d0b1e3178a96834f490c00bc683290a1a0c00b96a0820755d41c140178206069c163951706ea5c64b4c9769002e38ba081c6832d421a0c163951706de2fec5cb837518ba069cb8c81031b550b1e163868329090b1e3ef81a7058e545c1ba879106ca1e5c341976907ea5e14338838310f223aca7184950bbe18ec3f38cc92b721264b6042c7834e545c1ba86832ed21f9c67c8b7b185a040e3d98017aa2e1e5c33883650d4e097c5e388ff06ea0dbc1be837b0d06558c21e840f2cbe06ac33294190a2e0594a2482c707ea19c43538bc711fe512c0db838310f221cc47587e929c6120424a85e50bbe04cc324840704ee42ec83d810300b2532c41a8017006e142c7855769aa2e0dbcbb45517aa2e069abc4c7992c831ad4b20535f89664d7abc3c61d15555c5e25685e491c722ec426487791c621dc1c5838302321e1cb8b85e4af0b097c3af57698d065a52b70c14720d928ae1fa8a2b07f62f32a8bc1ab087a1e7c2d995168d371a6c47241a78d06069cb504fad893a11dc7d641a7834e558c58881a72487558c3418b349c5f1f845b84e1ba5c616220d3d719034d310e3a495970eee2d369dd877490cb226c3fe475f8fce2dea1f1c31d10c9069e3419785034e521471796950d4e2cdc1f1875f0fc25a645b88cef1846097c2d78b4c8ebf36ac2d7875e966f10f40d58f868ebf31749218c42834f5e143418b37290a1f7c3f396950d4e33e43af85af087a06ac0d38f8719b630b424e83670f66245a59bc683166d069eadc8791035619b4bb4843d2dc2069c915843508622ffc91b845f003a094c70d8254aeff239c45f8ffd2efe172abc2c36f087a1a0c0d5922b1f0e5dee205921c8f5b1eb43d98dacaec716bc3538916aea30d9c1f096f4ae6349247d65575aab2538aa97c49d0936))) (q (ReplayFast.packedGroup 6 0x3022b92c79b0f425c945ec4d979b1a1e743cd87a11b2e300c0908ab09b2f363431086291b2d64d6b7f89349b2f1e745504d8d8f3a1e6c3cf8d971b221bd43848d8c9b2f1e6c3cf86f10e021c0c6cb84d91a6d36363ce879f1a6613646c64d798f3a1e7c3808d78b2671acc390593185b60b7c139576f8f625dbac97c743325b1dd4c198776b2576294b3487769b1f2b2c6c7568f885a1964b4759298d661d4c390592781260c62c92c79f08865002c91c25d07be0d9cabb59218bf2485ac8fc33f29a16476231815eb2375e6c01659198e524292c8bc049014964563f08a5cb22709a4b0659119296310cbaa566f8f9e59bc3e65835b06a00b2c22c5793089643e3a987ccb21b149cb38590b8d1e1f42c84c5790ae250b27e9c2151fa5641e3a986e89a270a041b583b498f72dd468982c918f564163ce92aeabe3640caf88f18b207640c14f82992255640e88a82ab22c1640634b822cb1ff015c06d831d016d63f60158023003a10f45695439848650e2c7dc5b3315163ce3cf86690f8960ce3e693bb0f9d1d163388744adaf0104c1945df80a2177a2f6d2310b5e17b28c3d6d7086942ce35991869baf63cc6eb81bd216563e6083810b0cc163de33885e4b1eb1d04a1658f3837e375a7cac1bf03723e52c78cdb3156e18446cb4c279a3231ec2298c26b1df0cfc14558ed85e214cc5c1576b8eba5dac3b058eb867a0ba2c33c7b10502619ac74c56909c90a76c7498eb053a464c14a916eb1d763ac156829b22b163ae89182a1221563a6c7482b705620a9488458e9853a0a5c15491609e6b53b479a429da256445414e9138b1cf19bc2f34f9989321b0a4cecf991ed925ee4ce812312f563969cb9003803e01aa7fdcf7d200606ec80c4f999ff606ec8044dd79f4e06e47cc4baf9bae63925aec25904b6300a5a1cb43175e09645ae4b4384ba096c5a14dd78dea1c043828dd6b1cb63946ee86f31bb1639637886fd1bc555a63818ddc92ef25ac4bb82f11fc94266ab480cc9e870a7c7e04eeb806a018a0c5d099031605cc0b88f4283174264772818b1dd542660c4818702de4262c71d25b051963860188086b1bf04040a658d78d5a635ac6ed79b0271636e90c9438b1b304040cd58d7b00a4cfac6ad51905c1503e109842b281d634e0b78ff4b1a3546491c506583f24192c67c5012c7d63360188062b19704440b255fd8ace57f2c64c0611db5105e1b58416abef08540da4feb8432058a769c17d2bed275e7f589d71da557de10f8fe72bee57d27cbc07700ea3e5a1d5d07b075641dac63c8a1100d5036078940cad870114b614b29965228441138b02b18b03b49a3539581c24e52c61c24b06720a2ac60c10525aa0572c5fd26b008a02f403358bd81de0ccc1b058bba692082c0f557fb821a5feac5cc043027d62de6dc8d8d0c423762c5ac56f0916139ac59c2b31da162c6c588227044a282ac58ca5b04462bf2c57d8af1a0e29a41118b0ab15f62bc5988221155562be1138225143162b6c4b86650cc21b4cc55c4852e5d1cfe2b2873eb153149ca1f58a7820a0582c52c3410521628e10b8162abdb0484af658a18cd259529aac05326aa09dac4fc55b0b156276143826eb13710e41d24b8396d61f9c5c158998bea1452a58c1352961625e3c986610cca124cb97482f905e173ac0ac7a1302962563378556b1271acc3744745a3ba177a182c3050e8a1c7a961c59d258512de2cc932b2b02543c04d8443096e0c64122802cb123014c88f549b8a7e526abd3c6852f4d4cee071933ab11f496c147582b806603fc0dc80d9033660ac031588d840a17acbf5533d84364cf2c45c5012825622607f81f503354f66279853327b1621e17282e104a61c7ac42c69503f64da240bc033102d620e2e3849e9217587ca19890a9fd705ec0b78feab1031ab4390587f8e861ddac3ec7430e41591e3349646b0f75504a5358798d665152c3bc1ab0f2e10c2b86c66d2e1961d621e8430b0e71c6c2955871a8ba005ac37c0d904524b04031586d89721b3ac35c16902ce3c0ac34c22120d1619e1b584490769619647388fd295251a412b82c50621618e0a3908eb0c31e7c3cc85d50749514621d9450b0bf12e4ac3585d8dce5ebac2cc16730b156463369590a6bf19bc9af573b88825cea908c21b242158de21d9636ac330354b0c543181a650c2bc5c66d2f155fd621c97f4a93b19a4a4e585b820a5a2a978c16d25e14a7e02d929e90e30164438489583f22252c2cc1f72fd5615e277803700c53b2e03a8ecab0ab011492658538d6a137ac28c7cd06861f42c27c04300d5613647386cab0971d6c3e74c4398864972c24c43f0f89611e02884c8a8b71d3ca2d5845866e53e2981d3030ee9610eb1890471e8605a484c5841817a02fc3b1583fb00a0d728c5c07d00f6462ac1ec07b01021552c1dc07d01021992c1cc159196e181ac1bc15907a960d6bda8bcaaf2701f403d80b901825e4ac19c0e5014160c635784b10d9d20e606a8838afcf5f9c36a582f81725eaa4ebc17b02ce3b8a4a0c9d70c5618bc4a049d7929618c44eb49cf8faa273ac16c79507a5273e3f089ceb05720cc3fa4a3f889628fac14c5670b45609e70486e9304b1d043a682e8b047110c339969aa80702f4a01582183e207b408394d2b03f014409f4c6d98da3492c0ec6b10da1606e01e9642b033) (q (ReplayFast.packedGroup 6 0x3ac2a597b29da70a6c1538f1a9da3352c75ed0d9054e3bd26a5c2b305363bda699c44b089e305266ac9430199326e1cb84028d07576c3418edb053e40ca4f0c11303691a0e34182a11da12766af889e12212276264ac0f1309d312e3608d329433280c3ed8a189607113cbe949f5989632542248cec93cf326c629844919f5266e4cf89810ad649144cd9745042a63ea4f0d5f1055a0acc14d8f1e93b733540428b02939f60143a3877693973f9cafa8ed31d9a05ac76e49c39386332c3f38d4a93871f6c3ec8cbe933f1dd43a094b52489266e31e8690933303bc930498f81de01ba4c5d48f098d2606a93992e92ff14043674977826a110433896fe92e3020403f87248867020403f807d086610dc3e187970cc925462cc895092d73e7c7fd49698fc2273ca9389c2870b0e144b2c7e12a61258633784bf3079257e03d807f2779255e00c802304e9254e4a989f5128a278431180c1017201ec01280210032008c4e58239044e257c09d8957027d257e03d807d03ce406408f896c92af19b488d4385870a54b24a8c08100f612d42a84943818a0304040807d26c90e16062802500420064011838532e6570249fc5f524890e161c280c5004a137c040807d248a17d42fc86668e4f0c9c4384683854e0ae4815438589b2031406180b900f601fc0118683070a491428386410a1650f439387c30f761004145893f2f260e6c18b835912e2442475e493f818603042328021017208e400c813b127e250c4c587e7131d250e040807b0aa20304010815f1f0a3ea47d5899f127255b44cd493f81860304232802102be02e411c893112be25944ad896912b2089c224814720dd1c9e26c8683070a4914062943d0a161eec92280c10042057c32080c5010201f439386910cc51c9e00c80c1017208e403d8023004a446c20080c308ca008409d925d0826030c011840105160304232879b0f8a561c1cb896b22122542209c0c301720d6421f9386870b496434184d92dba1c9c06080b904720064010813f00f601f40f38935070a54ac1b4898512ae08947f284131fed1c9e4bf89b9127e26ccaee8998870b030405c823900f601f400c8021027e079c49a872712860e1443d87e7118a252c4ef954913cd250e3f389848e4f25fc4dc893f2dea26ca341c6831e0e25c4a4197488d073c1c26c80c5018202e4040807b00420064011807d05d61a0c37092450a0e1904a1e8239027e15440f389350d9e09dc4bb8f1d13b626bc4a189611302097ccbd468385d63c1c06180c101721c9c341823733020d7c17584d9018a030401080190046491492c850b287a05040af89352b0e09dc75e90391fd2408617882ef20416606922997f8a0e1dd2805c28b0dd11c9e040807f0e4d3fa603f8fe520163fa40b78930b2fb01ec03f8314aaa3088408e900c9ff355447fc50ad9f4242b40de9006b2f7088408e9006b1db030405c8230a2130a9c15c82b3221121aebe7886b05ed57a61ba8fcea90701fc03e837524453e8e0de8fa2a04b01ec03f89a29e1303042364ebd80f601fc75e8f091d720bb475f4f0985de0bc478449a388760c524c8c0c3018211924b5c07b00fa079c4c8896b1f52268a4bbc07b00fa079c040902520a21b044bb8f789e3b01eca6e8f1ca07301ec03f8f6f1ed60bb47b84f319ed61b047bb4f1d810201ec2a8807f204e40e47bd98ed20a53b9e03f807d13d3116c5ad49d9abd23c124e3cf1d0e1a3cba4d2c1bb0455264e06280c10d212546060802102ba1bf438189c7132625444d289d908921ee4773814713d13c1e03f807d0872520a75ecebd1e0e0bcc79859798b72199acbbc5990f8612d42ab86d525664d6acbac6ab0d5e65ce3dc84e6b2e300ac014837eac3719bc25f961b28e965be01485bf287e65b6afb865eb2d700b40d99706b2d301fc04093a691171314445563785b610ecb1b9967862e6596074809eb2c71a143e65961a43a5fd40279930b2bf1f7c677595d8fbe1f7462d577d8fbe308a17ec2fd2efa1b22ca6c4f509f66534750595b81fa08140a6595584866172b89d7131b55654699386e8b26f09746c8593597e6096c5a54b9384ba09645c957138fce33e23f8c787070512de3f888f8830b061425b4bf18f3a1e7c3d08d8104ba2f820c2c18302fe05b40c2879b0f4210347198e47318a37d225bcbf10f361e84caa8a9d179a1e6c55499510f36046430499350f3e2a442e387a11476048c50b97130f3a2ac412e84d9156e1a9436388ef10fa4b2c52995ef326e103499484b6b2b3103474844b78f3a1e7c3d08e871cba09c4b31805304ea00ac26784b709996556caa879f0fbe2a22cabc7e114b565563109914b2a7644455159518fc62ae22d2c53f01d6159c2d2594f8d4a49e693c86c2b29b014cc9d594b8ffe587aca4cd3102462c32ca3c543099d65162a4943ab2871e743cd87a11806048c59c594184065faa5ecc0dd30ad2c563cd879f0f4234dc5ec8123162964fe442865eb27b1a349f6593b8f3a1e7c98259398aee1dd2c9bc78f041e082c3034ae196420484570593582321efc3e0879f0f4264d2b92c7e71b8d5b4e62e8d978fce30b26bcc74d0dd13026c22877497e330245f8879b0f3e35e46be4bf18f3a1e6c3d08d9717e2048454e4d978e025b4a6c6c59f0ef930266c68d970de21c04381972509b21e6c3d08ab70242) (ReplayFast.packedGroup 6 0x39942778e1900c61fdc3fd88b51c2638b47314e13861a38647328dfb0ed222ec48a8e690cb6384c71d4e198f361e8470c4e1383ea1e7c3d0982b2e9e3872707c8ab1a9e00dc6fd87bf0f821e7c3d087691c26384470284ef1bfe018c3fd88bb122a38547168e0f0cb638040f681f53056594c6fe4e2d8a5e627a709cdfb05d6300c01b879b0f42384c732941110021fdc0318e19830e4c5a709c0370f3e1e846ff8063121a1fd40db81bf0ffe594ca088e289bff1e7c3d0817b29a63a7a6a7c79b0f4234d62068bcd1c8d22ae02b878d06aa1dcc7fb88ab1c7e392c96f82ff006e3fec72187211a6a3944283962a9a6b1dcc72b83291c06392c3cd879f1a6a1864cb196a09a6b1dcc72b82eb0b32165cb5b911b1c9a07cc2b18533123922ae7fb8c030ee637ec3c6835505d61da473786d70dd215a488d80c1188622ac2cc84d50a0e34d47308ea325be090ca1781891c1a013c48681bf1c4d34d60f980570f1a00dc69a8303061a396c3908e6d1cce0ca481c81891cc6582c0314d358f1a1e6c3d08d3505fe090ca178721009e5adc2068bcd1d3e3a347448e0b02f600dc0df93d89a6b030402e87c10f3e1e841758e67062e38140c4824b121a00b40db813d00a922ae2b487bf0f3a1e343c887c10f4234d426f92170056007c38f92d704ea39b47308e6311560c0c1748e050aaa3f4c22c85331cd2397c696c7c91a5934d60f982eb0bd234d496f824325a650bc1d4815b005e013c6ff80630fe61fd440e87ff1c2605446a78e349c27385ca188e2c9bff06247094d4fa60e1fcc3fa881d0ffe054470c94311bfd34d62f481f31cd6398445598c30752056c718816f02a24a0498348ab9cda1e743c687c10f3e0c5c72d8721065240e4731847f0e1a353c69a849d115539be3b980570f1a0d54737951f051a5494015823d1cb61c849fa87731cda0ca403b82eb0b32165cb5b911b1cc607cc3868563251939be1aa936525be0bfc7fd93f50ee61e346018ff726ca0bfc390835525be3fec02b82eb0ed216642cb852b223607cc7378ea51d62385c7538e7b006e14cc2b196149cdf39bc1538e7c9cdf39e41538e731c0e39bc73a832908fe14ccb814e7980ae1b642838e791c0e39bc73a8189319a0ca4b0553659cd60a9c72c4ff78f3a1e7c7fb8501098d446e3ce87c10f420d5c995932f201701ec4ab83169fef300c6fd879f0f420bac29685990a922bb417f8e6b1c0a00c448388010fee37e47f4d81f1c393f9e3d0879b179a10341598e909f7b082c95b4ead8f361e842028a2b1d193a7e3cd87a1081a2f347114dfb9bf61e843ce96630f3610345e68e9105663972749c0dd09f2163c494806297e32fc40c24dfb80360d5c71c4bf18f361e7c3d08e9317e2182c30a8bea97e33a4c3cd87a11bf62fc2749c79d0f363a4c5f8860f04ba36fa749c79d0f361e7c3058615326d38f63cd87a1080a28ac6fa4e3980ce44526fdc60f17f537e63cd87a100c6060415993169bef4b8c2c54aed8f3a1f043cf83171ff62bb2601d11b09d21e343cd87a106aa37dc3b98c03080a28ac743993b23f200748054df79bf60e147f3911b1f7a13a43df879d0f821e7c1ab83550eea37e4750994d098e3f9418b8fe90aa5300e6fd8fe7223613a4601830d1fca39841598df698073f9c88a83551bf60e149a083a9223613a4601963f242e383474f8e3d1d25300e6fd84fd03e60ea488d84e90bd2056c7098e391806054271ecdfb09fa0d541c293410ad2446c274835727ba084c7098e3918063fdc9488e3c9d2737ec27e83550ee6446c274879b0f3e0d5c1758e930c963ab2749c03101a2015c1c2934103e6158c749891d1d2f14b49c84e938f221e6c3d0832f1d263a5cb1f85fd25d537ee7f3911b1f7a13a43ce878d0f821e7c1aa82eb1d4a3aa46fd902b098e64ec7f2877300ae14b429d801d003200bc0298e171d623a9c38f9341062e03442b182e903e6247422c832f1d35446e3cd87a1081a446c27a879b0f422f34748511b9fce44563cd87a1081a2f346fa50398a7e59f2815c79b0f4210145158e909ff700ac00f953e9fef07cc06484833276137c02980510bd25fac1598e1c9c731e6c3cf864b1c71384e3cd87a11fee10345e68e3298070bac274881f0ffe300c7094ff78f361e7c3d08175081a192c7464e138f3a1e7c75284c71fca14b44838e16980713a417584fd1806384c1868fe505663982601c4fd103e1ffc3ce879b0f3e1e840688031010e06dc15d87030e120acc6018d9132862cf2709c79b0f3e192c7094fe789d20d5c0374fbd89d23ef427684ef131e37ea7dec4e91f7a56a47f28ea509f637da7f2c04d32753ef62bd877509d21efc3ce87910f821e7c3d0835706aa3f942638fbd0aa60c5c38d84850ae64cbc266801d1fce0ba27f4c71b0f1a1e443e087a10aee120cc9d80cd2b7e0074c138fe79fa622127f2c4e91d4a13ec0378df69f7b1efc3ce879f098e014c2a9848509993eae3a098929f3f3e1489c916f05323d127c2cf85054e0a6c7854f85a2160acc7904f43acd2630c8594f059e86445415d8f049e870abc1588f2c9e83488c109842e9d7f3d047a18ebf05423aea7a1c2a705723ef27a0cfd51e863b1a6e9d4ed2f0a3d024cdc99b248a17e43224a3f947e2902571d54d2bca3c0a51ecdd3147a2b8a78fd68704e13c76a0689d89def))))) (q (q (q (ReplayFast.packedGroup 6 0x13c09d4c678302319c23196a0995f2aa43f38a6699571f7cc8a4c7996222cd23afc75f172d319e37398a498c7375c7ff4c27984e32bc2248c669833318c68884491955305e60b8c2508a631e260bc44f0896305a5b3cc27089e112c60c4b578bea1e625aacb5516ae2d842298b7c96ab2d545af844916cd37e62ff925a94ab28fc52a8a68947f28fc5244bf197e23c0487e817520e52fc6afc8177031a41b20c0c181003a61720c0c3410dce0604c5a857732161d9c38b8bf11bf20a42636d79d18d937ee611845318ed37e624580c10f42603a6b0ce651cc214d47024d4f81b24af2601c0bb00cd2fc6060818109161b9cc5a83410522056cc2e801d162a52643dc840c97bb10ec7a04b49811a4c3a58bca3d15252c56bda83d2957b056c3034a2194422c54562812115792c5608e811f1691288651089fb0246286a0d2c66d034929fea6e9052945728ac82a85331ef528ae29a852f1ef11d2e3ef8a1683030d040c0415182de05420c0c6e70aee3864c2e990b049e1c943b3408d811a44543a5879b0f4206042028a2b1c8e2b649528d3520560a6c73841818f361e842068b150e961efc3ce879f0f4206647238e23244e397458b8e8d2416503441081811a9e3a4474585570d8214d46b08a7f02422f7258bcb150332388c3a58e471bf606142f4968b0e96391c3c88e3307a617ac1068e8f0aea446a58acdfb1c291d2e0468dfb0f3e1e843a583a91c7a62e4046874b075238f43d0879b1456101410f87bf0f82388c58b81f117e2300c815850916292fc63d0879b0e960ea451584051c460bac58b8e0b011a38f46fd8e8b17e2385c7194bf1a862200c4258801253a06fc3cd879f03ee059cc2c93950bd23ab42858642962f1d2c1d4808d1bf11d2e04691151c1a38a45f887c10e96630c18b850b2b511d2e7068e2915da2c5c707808d0f221f041ab835507a638e400e8041051a0c5c3ba874b304a116488d4e29808a389a58bcbf1011a37ec1ab911525462c5a707cbf1281a383a5f8cdfb1c1e1e7c3d098b917e138662bb8e189c4f1e743d0824304e93866c2e86e70056139a706c08d222a38346fd83572546385e58b8bf18f361e842068bcd244e3a7c7468bf11cb92c5e10f87bf0f821e6c3d092ff15da2f34a06882124ea3a7c6a78e8f1c163a2c0f88557037e14d434b8b169c2b1e7c3d098b89c1f023488a4e0d9c1a1e6c3d0840d1c1d384600f84e09c1f02346fd87910f361e7c3d082eb07aa28ac71e8e0b1c6650d4c5c8e229c1b02343c88aed07aa37e64108e3c95db1e843cd840c8e4f01dc39341998f361e845e6408d9fce300c0cc808d030122ae02984ce811b02340cc8d3505fe3fec3ce87a112ae22ac6fd835706aa0bac3b48df915da14d46a7c79b0f42353a576c0dd0f361e7c3d092ef120e201c2068bcd29a62bb26fcc0dd0f3a1e6c3cf87a100a6133c29692ef120e201c2068bcd303e2bb674f88bb02d2162c719855926ad02360cc8d3505fe3fec4558dfb0f3a1e7c1758df9011a2bb402984e9099e14b42cc8e111c070344977408d9806066469a879d0f42255c45587bf0f1e0d540468e11268208241078660811b37ec4558d351bf20bac068808d25dd37e63cd879f0f4210345e694d31d3e3a2c0b48fbd1c6502360cc808d03031e6c3d0840d179a382a046c52d033234d417f8ffb115637ec3cd87a105d637e404681810a66353e2068bcd1d0d06063cd87a1081a2f34744408d8f7e1e6c3cf87a10f1e5cbcb5b8d4f011a19840db9415121a38a40c0840d1d1537e617f878d21661c84a8f87731cee0a9c7544d4f8a565cbc064808d036a198269ac79b0f4210345e68e5c83330c3469a819909d213bc7f28e60833334d46a7830d0606396c03b88ab06ae0d5470181b70396076471d8e1d006603fc2bd807b00ae1dd47358577308a37e4a22935729fa39a43f981f31c62397c2ae881d106220240cc816908a2052a701cd351a9e0c341818e5b00ee01ec45580571bf61e7c3d083550ed2381c70e80331c06007404c804d1cc238342bb984530ba39aca228e691cb237e40f9855d064a49ca706ce5b0f1a1c84736967d0abe398c23f8e009c070c341ab809f1cd634d42bd8d4f061a01ec4558dfb0ed2380c3ba855d308a39a2703c04902812c563ce879f0f422c54380964c9c071e7c3d0852d0136162c0a088b51c3a1fdc0198df89c0314bc716870d1bff22cc453851c9a6b0c3418188ab0f1a0d5473287730e4201ec3df878f1a69353e186830300f622ac3df878d0f1e0d5406e8e650ee61c8469ad039286e197a455c355115603640688e3f25be380a455cc031a9e22ac6fd879d0f3e0d541758d351cca3a8472792df05fe014c6ff8e111ff6580c9774d359a9e37ec3cf87a105d6383c70c8d351c9638346ff890d036e06fcb298e269a6b1e6c3d08d350f3a1e84029827504861e7c17f8ffb099e14b46fd82eb0ed237fc703965325de37f401980630ff622ec2c58e15016660ac7004e0785d606dc4868e07054e385a70ac769122a162c70a8559042a446a70cc79f0f4238fc7308e051c3224340db81bf1c3a384e02881409c1f353c3ce879f061a39840268e0f090a651a707cd4f061a398471f8e191bf61e7c3d087691cc6383c03180331fd1383e2ad87fb11762454af18e692cea399a6a7c8ab0ed200dc6a78e0f061a) (q (ReplayFast.packedGroup 6 0xc7c1928f751ee23dbc8fe8e651d6647fcb80842b083a02d4b2782991ed502d67b683251ede0cac7ba91ff0052008400d91fd065a3e0c0138dfd0e3202d47bf8cb51ce902d67b683251ede0cb47c1871b1ef21c2c1958f7523fe10ac7b3840f063e3dc402f8021063647f47328eb329fa3da472d8f7b016a02c407d80290d2e5a3441a883b0fee22b447085210a3e19f400494dd0bd250f4a2b8f7d09d23fda8ffcf6d00be0c6c1958f75064a3dbc1968f830052009c6fe82e90e321194949837917961d4c78051fd9eda0cb42bb8f829cb70cb47c1805f0ada396a8fac5730e2e543233dceb309f21a4c73c8f711f02051433d8eeb1ed60a9ca8f8f6c8cf715bc2ae81450fe61fec46b88bb0b1e1da43b58f8323fa1f1c33d51f180be057a6ffc55f0af63de4515902b0e1a11fc6ff4e7d83f639f288dc55f0ac63dec98d8f78a0e7080c02c814502de41cc88d87f30fee20740a8814b0bd2003c8368e191f05446e0a28fe59fca018a839c20300b205140018005006a052c7b5929d2a3e1b9c7c1906d8abe0cbc9534e3989d21a7471c8f7f0aba38c47c04e39891613a434e8609028a15ec6fe8f810a2a1dc471885910abe14b47c195a31c72195c7b5804520da3c04a0392192f765b0a836c0451bfa603c90c94cf20ab0a847b6502b828a15ec7bc8a2b0ab616227ffc57700be0cdc7078e649ff70cdc9644ff781b23fa60c480629fcf0ca4bf24e3f9f0238fc24584831eee3f9c7bd8551145613b45354fe79c7e03c48014e3f8aea35647b48cb709be17a42fc86051efa3d947f38f6d0dce3e0c7c083851fd239a471f8f7a9cd3157c7344fe980be0c6c1918fe89c7f3e041c2805f01e24d3c9938e3e9cd307dc02c81450d3a1dac27b8e690b1d3fa67328f709fcf3e0414d82a11ed6480c7b84fe589f63e02750c1731ef938d63f2891480bf017c315cf6d0c56225e44b8eb2828b037407081449c473db444bc2a71f0120361538f6c8563546417441459ed23564759405f8176031c02f880d2ba2017c40681451eca02ec1e38f7300ce01141588f6a80bf05147b280bb018e017c7598067003a01141458f6b078e0ac47b94145912e0514759880d00bf017c7c199550499225e05d80c7051600741218067049a3aca0a2c89701760a1c0a28f811d4e3dc4156927b1ed5225e05d80c71c6920367c08eb303e6031c15982bb05723dac7b98f7124d60f1c1e183a91eca3dd44068f690412491c7b394c305fe4a447b7881f082220cc0cf424d9ed60acc7c0405f9f0209347b4820b1eca536c0ba805f1ee509360c381891ee63df402fc0c7054e3db402f8f65078e17f4750405f82de3da40ba8f73028a536c02c805f041a3dd4197820f1efe15941048f6700ea07cc40988971f0208347ba832f041e3dfc3e485650176031c126873d0ed21db41b08f70849b03240638dfd0dae0a3412698e3049e2d5c711480d9d6620347c182b332aa3daa406ceb3101a3d0615c8f70901b3acc06c880d1ece08547bf85651e8207cc06380c100ae37f415982bb1ed63dcc121926b2a3e0ea41df86e50f3204547278f77260e548cbf687f2901b3acc40682431fc920360808f411d6620342af85631ef63de47f2848b03e6032406383851d6637f493583a92a463ddc02991f90a02447cbda86e51796137a406c10100ea07cc063880c9e833acc194832f06463dbc7ba8f711e823f961598f6a9e834b4c22c94f29e0315dc2734eb1842e0592756c321065e3dc47c180f70ada4c9a754c2031cbd3a9e0778333051a019c7b28f81008a011c79897291d4e3564077806f0a163dec7b48f7d0d3a05cc5504ea781de4b12752c0ef066638d2751c43f24a13a86145802702c13a3e07993569d1b156c23f851c85630ac47c04d598c563e0407692a5241a01bc7b5801d0a120ab4c2e8d591ee1366e284900323e918ae7b68f8118ce18ac7b84d598eea62f269cd3fd09c10ce619c8f6f00ee0ccc7b883411f06016418d80e30abe1dbc409880b112e20cc39d873d0e1a1f247bc8f7f0cb63d9ca618a8d8822067a008c00f002257ca389c76f0e251cd67c180cb017a157c2b285631ef63dfc7bc84d90bf23df439a90b30b511cd62fc84d92cfa581c34292451a721cd45468d591b9a187c6cd4e8b83ee07e47b283cf1ee93a2608797ca9d0f37f40898799004e0cfc371828c9cfb15748ff4e7b9ef603c473cceb31cef0ae47c04e7584364f42739c6e50f3139be0778f711f020a8415b82ad1eda3dcc94c8f6a9cdb1b647c04e69916a22c494e97ee9ccb03bc0664e63881e06dc0da4e6183f20c844044e5f80ee0c9c9534e0b8ab615742af8f791efe3e0c04098b5308a382c7b84e5b863e0c947b893311edd396624591f09caf0abc14c8f73078e3db2728c2bb1f01393e24494c09c9b3dcc1e38f649c9708640af4e438abe3e0a71fcf6b1c7b0ab47b84e3b81de3dc471cc2ad1f0138d6985828c9c63038c3b8858e9c5313a490b486786520b34433873a9c471e5c6fe86d72ec1385e28292609c2b14ecafe4e0f870a3e02706c8df1171382e3738f6d18cf0a847c04ba79f0218ae14d92271ed50fbe5d397ad07de18c43158a8883031b9c1a085770302319c27398b51c15319e70687b918cd38360c086e7068215dca4c84e11c1700ac24782930e4a118c3b34e05941228343108a169baf) (ReplayFast.packedGroup 6 0x54e3e6846e829f1c6cc7540b582260454739401180223db405a8896802302d475980110752009c96b885e816b02d436b801107520b447b280271ab23da40fb81531eea0ec47b6814f0516142419c8f7a82a7053c05a802100be135c7378f81019a0cd419f90551ee1053e00d806c816b00a40a784e1016a3dec2848152850739e47b840b5816a054e0a98eb2816b00a40a784e705063dfc2fc8f7d09c213a42f482d11eca02d407d80211ab214144118f691f023ddc0fb869d1cd205347c188271ffe22ec7b88e3920550a0e014814f09c2139c2de82d10cea054c759850b0c0d054e00883a91f022034013828e829f00441d482d11eca02d407d801b004e032c05f85590aea15bc2b482931efe3de47bd8f6d040a01e40a283b11eea053c94d815300d64ad4759816f1ed1054e7b28823112d053e2b48f7b028a0b447b280590ab215d47bf8205016a15bc7bc807910121fcc00880290bd2051c2f584e31efa140c2858f7730ae3aca008c2d11eca016405a80fb005200442ac85750ade15a42bb8f7f1ef23dec7c1820500f2051440992bb117617a42f58f7d029e138c27485031eee3e043b58e2c829f00442ba8f7f05a23d942ac82050ad23dec0a280fb016a15bc7bc80792576016440988bb1022237c2bb8f83017e006c36b84d700d63acc7c084fb0ed6163c33b873c8023006c38c80111ef6053cb2b8eb2829f217c0088f7b00521c6427084df0042017c0a980f726823fec9978734802300a438c84e10dae137c1688f65016a05140088f7f0bf23df44288eb31cee053ca6d84f91ee2209490f873f10aa1fe47b68063000e0a0a428cd591c7e05cc7b44011828a00a438c84e10dae137c2de85e905a23d9405a80fb1bfa08142ae92bb00ea00447b38f6d022639ca38cc7191d6621447b6873f10bf39dc7b8473f804e017c0a983330e7d214644b87198e32209c45d84e90042356428485050a163da47bd8f771efa1a748158e391ee2054c7ff8e428e330b447b2885f1eea21c405981f702a63da47b88d591d66214438c414f85a23d9407d85e90bf2536c0a74851867e2142438c85f1eea0b447b280fb0042052c4118eb302de3da47c094fd1e81217e1688f6501f6080cad5814b0bd2208c75994db02de141c7b48f7b1f02382c0a98f40904735642858ea11ed1054e1688f6500b202d407d802910be0cdc199833506623e0c7b68f751ede080c03b8153254e05147bd88230a0e3e0436c95b110aa14244128eb329b6505a411c4df09c217a436b95ab104656c242fc2d11eca02d407d802100be03349a08e65019e03cc7bd8eb31ed205bc0fb814b10e2487c00187f91fc921461688f65004e37f410281fd1efe3d9c32c81131ce60a3239fd11b1cb63e0a0a9d29d10a2054c9bd95b085a30b4439f8f7106663db45d388968e7f0b440658111021e00a40138dfd18ce3db473984e702b20a3a38cc29f1ed9164e207968c85a300841688e870a433db438c8f8088231c5c73d42d185a23dd47438f6d021a043c05f84110a42319c7b88ba71d660a8c7b993cb24460d62208c145082114860868f670a4208042c945218ade04347b38075016a15647438f6d00b602dc41b857701f6009c29082e9081e5a342c945219ef2156403a80b500b6204c456870b28da14822c9c5751efd14862ac80290036148428f847f0a5a3ddc2658505112d0b461688111021e37f4a0385928e33017c15082a71ee23994759459380520b442c9810d1ece07fc7438f6d021e0444736873f106e111c07d80270e3247f45468f6e8e33016c6fe870b0f321c6442f4e7b8a5619ac330485f90be3dba736cdfd10c63dfc2b08f791e0247d43cc48638c0a3c0239fc2d10b2604347b381ff1d0e3db402d80750222043c05a802100be37f405b8559019a218c7bf873f0ab63de4302940731691cfe168810d1ece07fc03a80b51d0e3db402d8593016e008402f8559019a218c7bf8f7b267e1cfa431c55d1ef603dc39fce7b1ee1164e010805f019e0514066856d1ef50b46010805f05a2033c0a280cd082315a47bd42d19f0604347b381ff1d0e3db402d8075016a0b4420880b711ba164c2f486050d023dfa2c9c10d1ece01d405a81ff1d0e3db402d84111022237c42a85931efe39b43e484471d0e3db4087810d016a009c02f873f0e1647f47b795b10752058a2c9c02927c51046087810d0aca158c7bf8f79245262d2168cf83021a3d9c0ff84471d0e3db402d80750222043c05a80fb004e37f43cc86b323fa3dbc120841110c60b443868f790b26483405b4593821e0434014802100be15642b2855f0a563dfc7bd859324524e5a431c0fb10c6483641b819ea3fb0ba4ae582e29d0f043c0888dfd0f32009c372828c816b47f405a8dfd1d0e3de4946920d1f054a360148027299e1b9c38b83792519483618d80b5004e0a2c7438f7923fa0ca47b7871d1bfa0de42e087989d0f47f405a831b004e145c906837925223dd41e78e87285a0a32743c0290dce3c042de8e87022d4a461bc91fd016a00a46fe832f064e3e0c7b786e70e324a365e58f00a41b02d418d8027051547f605a831b004e0a2c05a91fd1f060ca47b78e09065e3dd421580290042006cb8083cf23ff170408b51fd816a0c6c0138e5b8dce0a3220ec6e30f310cb6ae59237086d02d618d80290036008402f8f6d0656))) (q (ReplayFast.packedGroup 6 0x319e78186971ec12fc6ae9917e94ab04c452a4be98e861f3a5d3c74727612c7e21f97bb07491b0e24e86c289831304b144b13858a105256fd5590d8d2b4612e9576951b10fca3e4a5584ce00d251fc11f02422b5a4f5c9eb023e048456f49eb963e04745f449d5ac5e2754314862f1aed0d0604083412b490bb6040857129ed09f613e8fd51f760bb47e549d5ac5e36acb1786231af9270610492c6924324845548a910c162a720bcd84302f227047f681831dc927060bb816d1da924864908b13151124863108ad0912f03dc903418b83162fc244ac1232bb2173a449c66b10cf1e84c24485f8966639a42ac44113d5209640c81269047514cc56480d85be55fc9e6473f8c1e5ac239ac6490bc11c9e23492270ef91c6610d86908cf70b6c392462b826e2e2c01a45f78a4e1c92290c09d017a03ac2d582e288e303ac04e4455887a1e7ca0043bb8f2a0f420bcd63102f2063476443398aba081c40442b5868653ea157ca3f14aa113c2298a4a8507010c9f2427d84fa4634178912a84fb0bcc1779120849b0cdc3b9835e849714fca48801f2d6d051607093e080d319ac2ab4011828a02fc05e80b90022148202fc2ff06b500461268f690022051405c80691d66017c13e8f7506423ab47b88f7b04961c64411427d80d209f4759424d802205140348eb301e63dc418f83211eda3dd412682ab05063daa008c011028a02fc05e80b90a4205140348eb3055e3dac1dd80691d6615742af8f7f1f061b9c41242af8486051405e80691d660a3442f8145017a017c88d85f68507090c0348eb307863dcc15a83391ee100460348eb30022225c7b6827d849a0f0c7b982b5055e3dc47b58243067109360348eb324da093201ac36f313500460348eb31c4600d47b88011049701a475992d3049900d600880691d660aac14f80351ed6090c7b64035828a02f40348eb3053e0a2c7b640119eea05140348eb30022225c7b6827d00ee01e47b78f79049600d47bb98911ed60a0c1ddcf7b01ee0eea141c01100ee3dbc12580791ef262447b580691d660a0c1ddc2ab1ee10a0e0a280691d6603cc39a8f68806b09f40078003075200d47b28203028a033c0348eb310aa3dc407b80f31ef63da4277816f2a42018a13ec3a9006a3d941018145019e01a4759805710124a9c422929d050609f442f4283806a3d941018145019e01a475980570022017c7bd83bb01ee3da47b8892108e622547b38e631a9d09fe1218e4e84fb05140348eb3006a3d941d480f320e63da201ac14500d23acc546828301e63da401a818910cd00d6315827d075200d44498145050603cc7b480691d661cfc1e783c71d163dd47b9847104fe103c22a832f0bef1b9c7c1427f80d23acc0a2828301e63da413e83cf1eea1c9c7b794f31cae3daa13ec27d0bee3db213ec145050603cc7b48a8d0c0a3dfc0fd80f71ef615742fe8f7d0d3a01a475984f9006a033c02b827f0cf6136461989d504f919ee62b89c104fb09f4404427f828a0a0c0798f6901ee3dec54685fd1efa18147bf80350bd2033c0348eb300ae1b5c33d8f7904fe0b422fbc145151a02f46fe860329a100d61418a8d1bfa225c7b680351efa17dc92d92d7028a0a0c07b8f7b01e63da454680351efa17ec7bf8697112e3db442280cf00d23acc1e783c7101a3a2c7ba8f7308e208ba01ac14500d23acc14188971eda1fcc0798f6901ee3dec06780b9002237f427c8189006a615c7b58f7725a6090c1e68e4e912f01a444b48678bfa3df2141c069050521560348e78828b01a47598f8105723dc40a28f8090a31c34433480f866257820a2c38500d23acc008805f1bfa203c15382b3057605147b68f6b1ee64c9c969824325320efc7278f7709ea3ddc7ba8f830aea15bc2b484d71efe1f4c2a88a2b1a59203e1c2805f056f0cdc407414580d23acc15382b31eda547c7b540699f0201a47c18fff1ee2214415b8f8100d23e0c7ff8f71028a02f49329054856f3e040348f831ffe3dc43739054828b01a47c18fff1ee215dc7c0838500be03341a0905480d33e041c28011056e1b5c36c8f6d2a4a3dbc42a8f7b028a157c3b58ba71ed601141219265005a02f423e8483091601a47bb8f7909d238025d3ce3b1f020adc36b88551ef61b647b695251ede0e146ac8f6900be01a427485050a163ddc7be869d1bfe15bc9938e3c80d301ac0348e1090ab03c46cd42b79f020adc05f85690ade3dec7bc88551ee22e9c26b920324c23ddc2a894dd2e523cc42768d28974f0adc7c085691ef61dac6ac8f690aea3dfc34b8dc5056e15a4b714855856e0d1405f80cb1f020a841568f6d1ed6215426b934e856f3e041c280111bfa2e9c7b882a1055a0adc7b68f6b1ee60114121802d0906123424796c3071e1e625d3cf81070a017c0779327174e3db2546c01123e121c6022806c90ab3dc4146824310a30ab47b5482580be15d442f83330e7e5662393c727104739447b947279cee3dc4199880d1d1603641d4805f078e1c647b28f7b10461c9ca61807d2681208e07b805f0ab2383c993480d82de061c726473facd2547c7b580f31ed203dc7bd87358e320abc7b9471987520f1c1e18f6520e63dd201ac0351fee3da415580f31ee111be35686d28783057c0ae85f707810ce6199828b079e0f0c7b98f811d4e0aec75942d183f65422149c0f71ff5) (q (ReplayFast.packedGroup 6 0x4c0c995859d0eee14ec29f935106264d3c6ef8af31636270c90387db0fb2320c52e8a3f19ce567c9675207846a62bc51e901b202613d476648978f8610ec22192450f7256343438309284e16e4c1d87c1218227843cc8897061e1b542a4899f17592cae80d8ecd0572403244bc4d10cb6110c21d87c30aaa588436694dd112e2cac9035515a03661ac83a55098f2a3e7aa83ca6927531f6452e50c193c249040da43098c7a509c2dc87c33076110c21d87c128d662a4293868713c206d43cc801b0d5a4ea4ac485ab0612025c3918ba70b512b461b48ad09de7431c860829f1de530662dc87c30f821a14cb196550fa23064230846329ee197c2b984932b461c5c0da802729ae1b8435e99770ec153ee113822115e953de2dc86852caa508c30354ed9ce60f52a6ed32b29b943de34298a10fa2367e1098e8a8657411487b8167212d0c9e195832722a92cae6cf8312960b2c146808b2b04422a92a73caa714ca089450a4a05940a2be41138b0ca9bb3ffc3bb4389aa820e2260cc5b90d0a59543e887990426278260bcc17183153663a1996285631e443cb82b08d1b1a34a6c54db821e3ac2704c7950f2e546470498eb0dd10f263ca86e907921f3aa66d96d0cc9530e3f18d74934b07d44d24f6783ea3d9a73cc1051cf139be01b8e6e82a307dc0a854c18a4a65baa4dc3e530cd44268849902a92301dcc7f533b8abe4cea9f3c79327cd20e60ff8838a7cb0a7c9f251218a0e4dea746c52f1d193f563c68fd49d0f03dc89043cf879e3a1aa45c3032e150fd618383f4849b03dc12649ef8cde5c5a4b4c96913dd51f63599906a8f70344c66545f8ace526aa27c16d311950de0dc9888a86b18eca3d54178cd2517a721c1d91c8532562898c949f2f01cc7cb541581d66512a05c4412f8509561bd8254a5e303f4978540186f25f329f3c5bf2e592f4e2748bd2a7cb0d14a8353e18cd65f629e9c7a12fb54f4633597108faf1a2c3eb53cb86ee30f29dec66d2d954ec624196f2a6f715a44925371ac2e5faa9b2d2172c7e154a998c0e728754c6e2809390a62f039ca8a530ba932485c2fa8e730dd14bf6027924c934b034c4d252ef827204f4028949ca5db07f4c6f52e785de63823a2c04f005a04e4a69827709621d12964c33d0e365132962c17325cd4af62839390a56b081c3e495529fab1e5471d46ed867e0a42307c6a50dda183c7ea529789064a5a952d5971d924972582d2a50446089c58252a5ad52298a948c6850cd259f4a2f528d8cda61c293fc3e708920eda925c6852b1948a608f90189a271ec4689520d851a547cc0e46898d124fb27eacfd5246147f637a8281058147d69be8514a3e31904a50518d88864e1a1dbc36b076d45e616b8434a2a31a94bb7514b893a3f54b58512b897e561a7ead53b11851b6e35286ef0db537b62d98b8b271137ae09185ce933f267c9814de98d8a55647ea472d8e5a378c3998de88e5b1cb43978de09bcf379c6f6872b1bd544862b6940aa2370f440ae51178d161f32889c0cd0d124f4a851c753285941ce1e8991d07a941563cd9806a057043c1bf4fff86320c4c21d98ea9ff710fc1349746981312d4367460d98121df208dc11b0c1a34c4544861b1aed3fb60ed82349c7b051c71e4fe580a21774917813e9fab0da41c44fcb887a06ac5ff4f9f87a60f5419f98e29f07439c842816f1e413e0620093e69eff2da43f38b809efb0db4ba04f7ba4b65eba7bcc7b107692c4e2238b1292270dac4894f77807a127cc6380888fe3097c47388750fe21b127bac5f70f2662a27b9c3bb0dd13dc630596b09edf1ae4392490ba052438c7dd908122964534298890a9c170a641599178852f382c14b43b1a21644bc1d8907a9ddf17ecbfd446b8686086c3e5866d1dde06ac2354f6d83ee08aa777ceef03d93dae0bf93949ed305fc9bf4f6782f660aa7b2c5fb1fd53d5e3ca837906ee5cda57dc11d02422bea7a7cc410d7a48f400e81389e830da47ab45218d5a17dc2379589048a012c18385209e6312d436a4f2f8dda522a795c60702b2539a78bcf510a623d3a787cf8d21453c1602895b30999290e7828a4307ca295a782c3fb07d63072772c031007600f47874ed5a7fa137a769c01d004e04ea764c33f277d3af6013802b2e3e51942664eb3826204acb204ead80a24ea2753c39b29a53a860918b3c9d174dc43e84e87842e0cfc2324e79b14e4bf4c85815c999711242298cca9cef158434a867c9cdf13ccc4292c11fed39b60bf939524fe4dfa40bc0ff102d39a62b0851a83df013c02581ee8483090497682ca9cc71274bb24e5b8216513a25bcd13096e5dba72bc7112a7a1052728d3512fba10ba29cc4990dde561429c4e4d887e09a4bc84e4381ce38fe024809e9c7b04741f0818f2ee2555271dd3fd09c52ec612e8701176138e62e085bf23d9388e3d097bb0f31383e6098c209c173e7c1528f04852f3e7c78282a3052e3c6256fc25d15be0e2a6ffc527279137f635d85f69b3700f406981bb299a066a6bec027003609ca6acd24b0d89353e10d925c9a970b6c21d83169a5b19bc9c34d29a8a6014c9e64c6798ce46148a982991ec5319e7698f2f0566445a5f8cbf118ce3af469486972bad34a688982a71e2d319e6a582b305363cac34b8f2697e32fc487191510d2e45325f8cbf118ce0a6487686972305) (ReplayFast.packedGroup 6 0x33243ef8cbe9a931f9c3f08d48967716bc59d4d538fca32fa16fc79d05bd34aec5481b328d6149c2158f6f0e464ee42ce8091812258825f3c2db17ce19ea560c43d30ee56422fbd8052e111486290842b3151148629385f70e461acc9c14421a8d664343c9842085bf5d34cb486ad2e160b7c29044218cd6149c2fb940f0cc50b7e2fb84c305be10845774a399a6e34ac6a94a1f96d2287c51c822115815c5e1be836f02715c463a99878ae1719ac3e25703893a32eab7fc65b0e3d5b2e22e8de78eae1f3a69fcde71a7d55063428606a5c308240e48230859700ec178823f010e4b84165507582625f0278bc2870dd13b06082815e9d133a240af43b19e2e3b021d6d5412d95061e776818720e90eae1d883ad075641f2b79c17502e23c0ab75c2692f8d5b8e1348318ad970d9c1c349138b5e244ab61c13510aa1e5cc7b5137853e423a899d0dd226e1a5c8995087a10e05bc79156a98d4a34bab46c6f12c0151fe334947eacef3b448718f03053243b2b2bcae3037e3afa0f5c1eb2a26079ab2ac44301360c62940d28125d959360fd822aac7f04d422098f70f2e0e82794c2ab1e51546e3cc842d31a93766164951b11c9355eb1f8dd90e06355ab1fc6f70de2354a8abd15705463ccab19c71f0e4a0cf4c6a563186760ac2659c7e3196533562ca859d19a958bea92966cac571d4cb37562985023cb2b0bc2810dee3cb28ebc6f123ad585633885e6ac1755a414755a18f3a568465a55698d62090c368533f88c6642a8d1d2430f9e1dd43bb87cd08be4cfa856c45b17d13fe610d87cd08cd2e4e5c999349ab7356c7fc4f938ed61dc48d1441980fa10626add0ad037e06e47c94d51817201aa437c86f05ed1bee6ad87010df61c246a84d5bac1655a46ad560b8dfa1beab01c50525b157f6afc96072c1a132aafcd60d09990e266f58123071102d605a88709f3b01cc03c8f9c9c1b1f7c6de4ba397460d2c691473dab8238342af83230ede1cf2afac7bb0c8d57ce21d842e9d1b1c3474655f19aea1bf46b855e586960d445d052e38ab614c42c492e3011557868ee85e4a46b114c63f50a9ae7a60d2490c9d512413e3e7c783e507da33e27c7cc5107fa30827c6d7e11c4f5ebc3e744a38b8e00fc2514aef8f321b962e085bf00590f361e68ae707da2c221e6c3e507fa2bba05ac0b5317e0f3491a804500ce02f493285052bc2136496a40b5808a019c05e92650a0a090c05a82750d565b0a05ac04500ce02f493280b91c4e090c05a86e489231244c0a40b589aa02d401646e5808a019c05c80bd24ca62fc37283bf0736090c7c64d9f8f26367a7c6c4d523fe00b2787cf8d1e1e3e3c29a90a88dcb62fc0228067017a499405c85051c4e090c37284d52f6a2d4caf0d5872bc138164ea8e04abc3090c9a98275087e0e82aeecd0d0e023482ae0c55f0ede163a96ac10525aa057a91ac3c7317d477e079835e9ca7394c06595c09c27594c70986d28a9b1534a1d50b587ca48d2757d1df1d5d41961e187ce8d77177409e42d98d760b643905063a0c607f40fb82032169418e83181f503fe41ba831d06520c5576e21d82db062957662b99872a23b06cc8ff4af780fe59da495c07512552b96109842913c1225e572889715ed3ede88e8fb705de449aaa9c6a504ba554a92ad2550f6d4de63cf937896ff392c1ec43af910a505a1d6c3af07592d6602c805b211d2d4e021991a968f096c5a94a3996fe287c5ac8b471c7a2b0250ac9eb142a048c51c47138abe1c4a810d0210021474e8e9876d2339575e3e798450fa1574eb8e828c894f129c9f055d180ee0c7495355c181ee16a26f3c5e914de352430b8a768e5b1cb46f355ab8efa154c0749584962f2c5c268957e9ab30d2c12d8d58ab4b127423b86c29a7f29bc54e8d3f0c5a36aaacfc7950dd156162a996330a9d55b612e954d1a131bc46844f998dde1a947cc555588c2612aaa9c6f10d8d55361f88eb697a31a9412e86f11bd128c65188bd12e862f82518ca2f146a187c5184bd18c5a188c5e8553daa7a2f0cb758ad6aa7b54f4111822715a954f63f38a2caa771f9c65255318fce2aa2a95c7e51b0d54864d087e51946310c58d54ed8fca328aa6ec7e517f1301e3168c06a84f1f8c583534f89061a3427052bb8fbe4a3e3f08c7699132c0c6444fff95f2047452b4b138ea61f3c58999329523035c5484beda82a3ffa591c28d2a4a0ccc1894b17a51e1b3a51eca3d162e2c8c08e8beca51f518413586d4a40f1344b9b4b1581865ed458a4ae5912e2b925f5c0750ac24dca44bc89717d62c2a58ad28f16292fae2298ae695c3158c95d4a918a62156c48e4a3b94762b8408f811d17d528ee5488a17024628ea184c43b0886225418496a09b3f045cb204ce78f8253b220bc449082d225e225844915e122563e188948613110c21d87c30612225634296550fa230646cf4309887610fc221830912c6377c57993451636048c3dc88950f760f6c967887b118a225cb4e8dea912f270c24b88970fb2337244ac7b90fb61f9cb8d889519070fcc5554895ad3a225244bd72719a10c26221843f08761ee44b187bb248a0f6c30483091bbe2bcc4e18897268a225458dcc830fb61f9c6534897892a126cac38e2a861310fc2218963027a10ec3dc924506121f0c3dd83db284e16e4c1d958d0d0e225c9b18517175a)))) (q (q (ReplayFast.packedGroup 6 0x12bc36751b7ad0e1b428d9d0f70ef9445e9e88690a1ef16742ca80cca0f348f4bcd5077aafa5b5c28a50678d161f427ffc6e50ccd3f761c283889eff1bd4c5b4f738056007c1394f4faa4a49941884e57ac8e15c47064d4d9e9e6372384c7010e123532720d8870e4538362d98669299a041c3324dff8fbe2e4a6a4c0bb2cf135163a087749a870f441e9828902aa566a69ec46308c2165a665c79f0b661e62662c79f23ba5ea22cbc5970b3e0332661c4610199322600e843f04ce0e94642c049303131be22b8459019930de1e883d508ae4f7261ad5972d4130761b683d9181f5fecb2d4b0f826e2c3a5ebc48328ad2eee34882150cc92ea6374857530a52e062fe83d48bbf177c2f04b6996d236b43178a9e96d31854bc34a738b6629ca5b1c7e12bb92c3e097802c96070cd419b8f7295f35fec1ec41a9835247fa539c79f17164dd252bc321067129363ee8e0c94875004bf145bb8b765e2250fc1070275281614c8eec87cf14a438f43c9879230741e48ccb18dd0f266448449160630da17eccc91aa60bf41e4924307ce116cb59925d17d218ac4b1837508b61e7c2d98e41247a057cc7183d88c570dd410c8215065a0f6220bd6b308b652b488b8eef2cb50f9e66482fd082e5ad431e8cc905fa1e7c1e4866928ba37b420b84550fae5ad40b18a4d0c120f9a20bc2fd1aa60f2466484550f3e19a4a2e89450b66490c21c836f0c5637b4a688d2d0f320e9411a9583292a629c7bf96411a92105c65f965f14ae2be412d822320cd105e521973c87cf287c20b823508060f9c12d90dd140a08947ee4a4d986a29cc5878d4117ae37a469e4a438fce350c69d8c3314e20a040a39868882f30748db8af88793332417e896305fa354c664841717521e7cbc086891a922604521874907923b52521ca4318de2eec6618dff198a295c1b486f107ee55da521cb632ca9105e66497491a922ea46a982fd0f3e16cc344945521ee37b40b18a43311e105c6618c1d2cbe2da4140825b20ed105e17e879f1aa61a2487b8a4317523524a2a8ded149a105c4608b638fce2e046a1946b1a89290e3a492a52b3e3b5220bcd5305fa51545b190f70f3e058c34486690b66105c11a91b321821994c4b8a432d121e641c8940e96c73a2c3a18be908ca02f419a97b30ef1105e3348441026a4d240cb8416949b058c6378c87181e2d8c5268c8504b60d2c113814720ce4b6c83c4bd18892395a5d4c2fd1aa664946a48fff0cd2219cb8d91b317a21f9c6a18a7117522f52a2ac68b0fa2084cb23540f8fce3f727ffc94518852ea612e86a50de22ea25e8cbbb19863ffc5e851b7997a2eec65f8de914ad105e3f38416a3675cf457c51b18fbe29c26a6c6f51a9938f634287d09bd3088c30b8e3c975304746f44a2faed61f3a47dc8e511f651a21f3c3f117520f9c5174fdd94e234ec61982212dc13f6e1c78e4e9fb31d4c3e94ec58416058a761cfdd1d8614c42978fd89d8746c429a8fda87630ec4762852f0a6a3b0a7eecfdd236e14cc8d951d786c20c4a20bcc8714e230cc69d83e70892105c44483b69d2b03a41b04dff84ba2eea6f5ce8907b1356676983a485fb0bf4a074d2781d2028a4d5c0851ab10e26995877c85fb354c6ff82fd198226ac65f8cc90f365dd46938bbb071232e4adc8c4315f2330c091825d0de252a447688ef118a21f474a4389893a5d7457c8deb118623ac12e86c90f0e0e22693ccc91bfe10e4be082fd199237fc6a98cc1197e5dd4bae8af923ae32e46938b6904b626047d68cc4a3af047c52b4e55aab2554a693c2fd197237fc6a98cc1199226acbc88c43197a4f2466185af2b1a331217eccc92d3a0bf2586c25b2a720d2c477885b23ad0bf6664879b1aa637fc17e8b0d2b721f9c6a08bd53292349c69d85af04ba3952693c6850cd653642dc993e961b0bf46a98dff0fce35045ea8d272a5e5154b8c8685161a6524b598deb1866231c43e8b1ca8ab34ecb58825d1186231c475887d2d1a5b9ca2a42fd9bfe332421c82fd2f8319ac9c342fd9aa633246ff87e71a82349ca9796f92e325e44a6c8b0d1efe3514042825b05f95e46c9e91131e0e0dbc21c879b2656310c34294d90b72658c3e887992b4665e4215831104c2584e9fe86bca8ab30cca248d42a7931d0ca2a82db0f2a4f24911865b0f99552632a93c8a94723ccbb742fd86961a9c17e511786de116ca51511386de10e422f8fd30fa10fceaa483f32c2537fe8898d5319921e6c6ff866b2f2216e434294d90fa2565c88b979c9bff354c6ff9791adf23322ac6c6f12ebd445e10981b50b824302889cd53199219b4b7c8dff8d0a565cac648c18e86549c6ff97912f5a445c16a932b1182444abd6c7430a4e37fcc43833b17d15e76b3e8666af23032c05f80c922255dc63a187ccaecb1e84ba7c4410f89395e1648e56ae870f14c5157418aba1622a65caeb29955cf63f38b0cae5b310c4c8925cae4f310c3a498090eed5c6e63796558fce321aac0c79506e22fa491c987caac31aa4ab04305a3d20234b2a9581048a0c14961c2e931d60cec3e74305888647a4046997d2b021e343a18be9060a0b543bc92c30f995c263a1877490df21bc7fe4d539aa6351e66387e71a8d354e3f18d52a8d754e412d834b10df21bc477540f99761f9c698538386b203a40f64d4999821f9c6a04cc99a92) (q (ReplayFast.packedGroup 6 0x2ffec7596310f9d2c7e1308b1e96eb16ccbea96468c631f846114629802e323a052ccab014a18a43da96a5014a18bc318861d0c121f843da8cef197e528494896a096db18a43178ce08c4329643108a5c814b02947124b6b895e4f824edc25d2df926fe18487c4814b0294bbe478387061e0c3db497784462dc2491c221160d0296052959c8f4f0c5cb498318814b1f8405242b188721e9a052c0a51c5e0ac242cc36b07711e9ec3b836f243a5fd44ed8bfe85630fb465587a70f6e248c47b88590f6a1f7c4df8cbf00c25a846218cff0d525dbc8fe8729068a1dda052c7e105621ed4205897716da2dac1f68e2f014a2dd465583ed0f6a102c11a90ff044626fc670811f20925a847698c43051e5c525bac7df15fd276e1368a1e814b61a4c2f982504da597405295791fc2276c5ba4b6b887e55cc1348ffb291248741cf97cb16d541e625897ba96db25dc7178b6c95f7224457d8a5896db1ed41f696950f4e1edc48f88752d7a0f84655497785620fb43da840b1c5e41e422089772d3619c45b6497787da1ed420582b120f225dcb758017276e5fdc71791bd231e191c26c965d22de1f841408c7aa76f1ed4220840b2f8d41e63f09078825b04cc0969460a0f341e400b8e2f0f4e0fa43db891f10ea1ed43ef969516e25f3c63b507985623216336977496db192c8de4b6b887e5d1c6ac8c85276d2a3e93698c32cd50ac658887e105621e9c71783ed0f6e247c4738ffd0fbe096c5b842b1951e10fc5b587a70f6a102c71783ed0f6e247c4738ffd04ae5d1c1cf921d06e2606402493b70562622404f42b1817a0d5c158831096d71f8454787a70f6a102c71783ed0f6e41e448f88e71ffa095cbd291e504b62db4a658b6aa0f338bc3da87a708821edc48f88e71ffa095cbde97472ef60dc4c0c81e510cd2d1612e825b16892a3e71787a707d21edc48f88750f6a5a54588825d2da9285683c813a93d728544f58a8eacab00d415883a4ac37191c8de55c1aae6535e368940b8f2a5ceca054e37adda38da978c64923793936a3a89612caa586a4ffc9ff15cd2c1e5838227165937ceab9983109a21b542628e4c96032c04b568df319f9355e06892f096071a34a6b44c18f2e1302047c43f011d06b601081ac8c570ccc581445988b218aa384c7091aad038e07195c0a69f4d3cab14e098f223822973c0d125cd39de0118e7688231e4c208563f81c2627aa32d2a528c925de4bb963eaaaf175cb2f4f178d6e3c5a1f0c3e12aad2f9e21d8be6a3bf0cd48ef54c18cd65302952c6af25493e7603a8f9cac63109cb1854db8796536a4f7c5b513dd5a3e0ee85db02793806215968e896f1ec425b4bb18ab638021fcc3f9176139d62bc8e748e270c8c38953d9b2ea3022978c03d27b109560118254a41b00cc9784ded8f3e37b275ec3332419203603f880c9cef007475e4e6183f639da40bc183102d124e06f8e60828b07ec0a2441189261042219c43332d5628619998e2b13f07ecc80589bb2d2635a569d70515a52c065808a0f044e2c9a4ffcae9044e27fa71bce3715ad624e02893b69caf383429580c90286395ac46c051099d62263378866ad870bc45aa485589661922254c9772d8612a442a57a588825e92260c371161e1304bdd51d388721e84b35965b0fa25a3c3e74f9388be1174a6f4c019f26474a163cc010f31069e16381a6b0f31174c25587784ca35621b1c30d06c52d8e3ee8b62b0e719643cc58718eb61ba2c34c4b90da9619e0dd890c843b08d410e559f8f2e5344acf48518ac62142c2bd81903ca1e4c3ca81170432614e10b87d09fbb167c7ee408f84ce023c18c56eb887e102cb7558498362610c33187971fa5610e0d8866497bb4cac17f8bdc835b10ec014801b15a65c1c16981ad019942be4428662984f0e14995945b0eed2d9e5b38c268c0f03349ee868f0c0d3e8e28186069f2b170434581af0ccd26764ce8f951f4642bac1ac5991e6212d49ad92b300d160ae22f990ab04f09146ac4c4f8f46313ab9bc79506e20dccb9b5825a76662d49af511d86fa44727bfc7010f6a3dfac0acae50426050c1d0563f826a1104b1f83a1095312ec25497bab01f41d41d257ef88165fd239ec0e30e794ad62b292b4afdb0cd43bd57e58e921ba2bedc39f074235f46eb57d9992e18745284d5986e23562bbec7e12ef95f4e24e8cdca0ef596483b4c4f8f4a1e9c62757c3810a5f0abe6ce0d290d5f2e2588371161d5f0e08f8010af83633c3ba57978faa1f7c62f5791820a392abc3cbed0ef94dd63ce86cd26e95dd6221969aaed71e943d187e119e55cf678093e30f995c6e3f08c7eaafb5494abe4c1d88b610e46dd952518395c66bcd813aadcf1aac24194809c5f56741c296a3188638bab70c3c50fa138be3f087df0dea33fa230c4611c5d33162588cc4ad0f12fc36754258d0a5092b3cd7972845597e085981ea457041c915559b8056566ab2ac6af0d622c3aaeec0c701760d72a54c7950f261e747cf810502be031c10b94a8ab3700a400f952eaafb0a341998310998b1aac2628cc49c9b2c3c7264bed89a21b54a298becaaa71e743568da0aa5f0e14a56d57f28c21b3a622c28d2f5e3112a54c6b1051a0eeaa4ac74d05121ba2a2acf010ee9503e02598b50aa14f465948221044a2a8a9bac5d30f3146de3ca91b6a69321c496c86d4a54b) (ReplayFast.packedGroup 6 0x1a2c0da87351716191c49089ff12d60f3239acd7d22210f9e1d083a3046a1f0c132826d0e6a191c49095e12f8a1d0cbb883e71fd6196c8ff49ff846a3f7c8b5904721fa06fc4ff82811651530ea618d6c9bc301f4011801900f602e406093df051e08c4033840b13960a8c4984da78de2378230ecda70c3a2a92c44c4b9279961de62e8dc71e762cbaaf0c0a52f4248a682392292e251cd6132826d2bc2477425c8734b0eb362424e8d6caec71eccbb158618f4216cc42a8945187a2c3abced79d28f95906b209860b0d71f9449194e698c3318468758538cd622543e252299242191ca988b871ac648a45f257139612299c08f8ceaa9c72c0c5ab4a3992425c4a4fac9f50c32538c63c49f593ea28e28e7c7e50fce2cb26bad1cf1ae93186654844918c16096c1287e50fce36f2b89d5eb29c7538c47696a5118a48c4b895427a84e2bfac12ccfd0fc63432706ce572b6a38321e9c3d31c961f42a44c43f291124e63f287e314b924de49b89311f5224e2b68c5bd248153de34285b929ee3a2c3e882132da15f0ebe18a66afef3d9474557d58cda06ac21a989705ae2bbaae0d4532b82005aaf5d6c1093a5a92a71c6c929c61a946f055658d4a16bcab24ee9abd63ba25f1c23516f62c246168cdb19f253d40428be2af872dec5848cdb2f8633aab92d7251a2d49de616814719f1478e9ea927684f3478c13c87ceaf9f119451757cb994a112462e579f897651fab7ec5bd0c0249de93b87d0ac6f5d0cb7e4d4b86de00d4a3881cf1a9541ae34581a49df358dc0248d4a93af275c8068ef902d241aa2c1c5850b05407e2588b0e9edf408480f4f538fc218826d8c7b50fbe1f84b528c7919de5504307c60f19fd13360128081017260f4ac28599099925c6bcf89709b2b00b42948f6e87cf3d4c03f86b907ce00b26b9d4c10d7a601a39fcd731b621cfc6ca4ac798322482256c227158d063625695b5031a11c4a205515928a545236ec6a50db95e7e3c9983aae371f74b8d579d8ea6643c76487cea9ef1a149f098531d1537ee33494f70c76492a563c221158d358e1138221165d34ce6b18d331bf5595eb2b94f5044e2cbaa8ac6b9199553d653396571611527e2cc90a789666252787d41b293e085c2184a2ba89a11b621790a708d90ec651583b102d23c3a853c42f042610d2837d04f2142059c8814c699a3a113c6344a17aa2a285a794cf29214e3b6a808cf4d220605ec827432ba9ea63a43ba417da2ae5bca0b8c7db19fd05ae195816b02fa05c47f7416ba02205ac83741af835e198283cc4c520f15d96a0d8f652c8d5cee60b849b08955aae9fe921b2ec13e467c886e50cc1383e3de89209ae3032cb554d63994e341c2248c5e982716bcca749e793ce383c2298c1318e93046cb3831093eb358c6b88d90889727d4bcf844b089e30426b8c497093635c26b1c4990936358ab68c5f92f395b3e53487e7155514f633086670a7a5b4473d5657844608846825515955208945335269a83649a421854a9a7a229829dad6cf0cc1473e24e8d9c830f061c7a290ff02de426a75ad19f22fe0a548a64d698c060f52542cd81092e35a24cec4990936357a2ddd3b50b750a8e6318eb50546267253eca7d0fbe2a128e6c2692b81472ec3a81d32ec9460e54682691fe5423619994d0a0a3423475a4f29aa2a05ecc694d3fa3063ca427e84f109ee3d425e5cd3f1dd916ee35985ba94ff595c341474b8e9664422ddcbcb0b7600b2515ca2b14fe41428c1cf29230613cc2758f5ca3073d5427c91cc8a73021429c50ab8d5652a2794cf29215613b42778f5ea1573d6c27a91d0a14f61ac7764a75a6f2132a535c6b10da5160e53a8a6b0b0629c2846cd5b05322672705ce0b229134fe85584ef214d31ae62e87e318d516162c28aa70b0229f2541d08d1a7d16162bf858515054236537973a831b19bc2aa417582ea45ac0bb908482eb06340ba908ca2bf46ec8da85351fc144a68df8f610546460a888d6491ea5303eba18c0e867b0cf41704f538e421c8c04086b89e770a044ce4f29a39e472c27d8f529e2b3ca479d8f15053e44a2794d15f1e524442be3c0512e315bce02884ccad23515ca7a84832b0d46c64b5969094ef46c453b42a5854a42dab62c547098d4a1e02792190f324bf43578272a30b034c943517ba2163efc17891548a7b14f4b5b4187ade6061a8abc029003e04ea7acc051143d0b1e3d0811907220b1a4e3c7a11e0e0dbc577470d85fe5b1215dc7e3172d0a9615d8f59054a271a15dc2bb0546455c8c2870d22f5271e4e38f24af4b03641174f599eb23ccc3868f62aefb15d4984573bae7618b43098a9cae772aa430d8daaa3ab564c43883a6980330048ea91a10ede4742b2fd7f52cbe1e5435a86b7161e0e82b8ad4b329ea1f32b81d8a32dfb3fac3e8558f823e11de24d84772b1d55860a38c5ca94f529c2d787b306d65582b76c5752982137ab75c39f07425b56027823aad5b0cdc3b05693afc20f52b2fc5d50f3158c642b82c2a91352241349893074d55e6a3097b52b292dd62d98b75090a1992ab9d4bf2c825ea242ad48710aa51faaa0ccd1093a33825b6d953155518865b68620a99762d42a74ba58cde2e929f0c5b92a811e163c285cca76f476c5ca529180fe01ec18b500b80fe402a8fec4992e053fee4af932b324e033265fc6ab15dd))) (q (ReplayFast.packedGroup 6 0x11762f185e10d9a1f0cba343cd83a60db43d0971d0c923744b95976083df07bc21f81d308ba3e1c22d83cd0cb21f421e6c1d306da07bc22e845b1d46303c1ec8c1d0f420f3222ec1ef03a60db421f83a5048a4b0c0f781d306da10fc1d282ff30fe37420f7c1d306da1e840f78439183a116c7c397fb07b248dc35998731fb107be13c91e103a60db43d081ef0f26117412294f12472031c6f5445d88ba1e840e981ef23c25d1c35c85b3158e1c741ad8725175e22be8d09181052a453a392d90f0cae428a38ec4612ee21d0c32b98868d731e84ab381ee88bb1e840f783938b66191a0f7d8d11bce63520e9c3930872023c1b781ef18ca10d40e98a4e83df117404783931e0e319416b836f0f424ff483a408f83de0e4c1b784390b72023c21a81b306de3c1c3d0840b243a5fd49fe92fc811f31941c986b905a60b5c16d81ef06de3c1c3d08dd1305664f499580cd011e102c72d921d04d2310c9fe8c4e88bb07bc1c9840b06de10e478387a1243a5fd402782451cb659243cc92870d5a48aa158cacd04b62ce20f7c39306de10e478387a105625ef40d5866d086a48b40f78aef0dca564438e95b92faa3f2a158c3931e0e374462186b91ba20ac41c9911308ba1c24b958fdd184d1176392845d014a28e2392c8af0d730ac435c839308720dbc20597da8d730ac46f68c6a88bb0ac41c9836f08721e8422e947103665c2c39282670d711c9677c803488bb0e4c21c87a12e160e4c1588c6b1afa5b6c547836f08723c1c3d08c990d72013c6e887c517d21174621987f248e36c4392954908691c962158c5130ed1ae61c9836f08723c1c3d099310d721c9264cc43931e51c968c3872485630e4c635843904d23264c79840b056132661c9836f0f423c1c6358e390d5a1e62649c59723e921beaf28d212bca21ba646d36f09c528e6bd08a3898a31f9c62848fb91f63ff2635d77b07253196bf783928b3f167ca2d4c6199b6398c6754c519612345c79d8c2c989f4864a0247558eae1d540664c4986d61274bb14c138f420984133838f15dd2c7e58f802c97cb19b4ba74b3b9b1236fc6e68dab30ea2cea1c9c39317c7110459ac66d149f1e843e24a479b4e376a1b1c04b06c528e64908a38872737441c986850fa253642058895302a542ca7b496db04e4b0a48bc8f12a71244ea8c92c290df0d345bd461984d237ca260c4c12fb10aee30c82ba8e7f1e546cf439387265cb46e8469b8436119419a87768c331bf412d834d10de1a6a1e6c41d0f9d0e4e30c8393014a5b4a1c9c3930c3225b444980a50e7e245c1e6844918c233ac66d8d051a2e33e44898d1c93ff16bc305975e922f32b464c8cb1195232946498c8d122716bc305958c8e7f102ca4447358de21a9cc3294a28c330e4c4b6873f118227fc5f4844712261864b6983cd879a0dac63c9721122e1cd424e98f10d4a5a34472887f1a261bc452392788e6b1cd46b64917922e1bc4b924917879a5c84b6095eb15d62204b92836b0d4a344c48b8a478b5e3e3a489c3930e7e25b446089ff1b611cfe1c9896d13fe2ebc39f83cd1226291c59a8be3149e31225f1c89306d63abcb5387e32986371c6d5849d18252cd66d78d90948f244c39f83cd072625b44ff8c6b11260dacb538a47166a378c6da8d752d512cd63f194c31b8e55946d54a479b7e1f8c6ee4913948e1cfe4b6969f32ba0fb4b8d8c4f072625b44ff8baf2d4e224c3db891f117e1f745268aeb0e7e35943528912949f411c6284a479966329251cc40b2c3527fe1349452934f327c64b8a5113230a04c31496d872622be21f98f28d371f8c6524619aa763202260c62f0c2a293a1e6c3cd18a21ebc63243cd8f621ecc6d9439387260f343cb8619115e029433594c1307613047ef461987260f3445780a51ba21a247ef80a506e61e5c33494cd2d120e44bd08be287270f3430c8ff3072619acb4d46198f420f343cb988f06e61a6cb6d88af014a28e430c81651d62419a30cc395071e1864b9b8991132a25b44d398ed1f51186630c86432f4227fa51cc79530da5a44a5987cc915f0f34ac08dd08d370f341b987950f2e514c34d8dd10da622bca6687c3147204641c88be51f4d28e620583a6915f1214457469b8f2a1b4c4a29078879b2cd451c8dd11f9a1a6c1e697ad21f90f3659a8a39079a102c6e88fcd148e1a6e687869b19d5291e5238be29f9b0294bd68db094732cd420583cd0232374451c8fa717ca5304c1a84e29f4f02946828c2d1a2e33e46408ceb294e34725f2c0a5148e0294c8b8be51f4e0d2cb6087e7010a31746e38fcd050259a47df51ff84ca52b27d3c0a50ebd2cd620583cd046a37448ff9229166a5e843af8be326f25eb41ce90fd04b653d486e4be38ebe08d4c5399172d8232bc5f18be51ac602147d35229879a04dc0979515014947fe4a28137025e51846655111a1c642040b78f18a1fb02941f3875e8d371a6c5bd50478c1631727efd6a50ebe31e41f3869b985a345c67c8c8106d61ec4352869b2a710f9e3f38ca507ce37326f0c0f70b451836929860c94731d0c3569881139e53c4c0e82e08e6b182c6b343e79b8e51ac6df43cd9bc2102c1d083a30f86095c6e8823507ce35f47b983cd014a5e8459a873510aa191c49092288e6b029451c85b3290e5334324972b0a550f366be82352cba1d0cbd697712db6) (q (ReplayFast.packedGroup 6 0x28be0ac840d142128a621d845b2c5e36ea50ac7331609284e2f087b5179a17847178f530f6a5a54b5e87552d4904b63c9812d31ed28463c99508940316c4258983913eb1314258957892db5f34a43949d090a395a4b5d79b1c25254e26e802c92631a44c0585790ef122bebcc8e4b07ad225610c96468f0315b49a8475582461e0474c87b68e971d0cc4047259882395a35cc7c3063117ce8979163052a46422f2ce5126561dea174cc111c7e02f417443ffaa4a5cd20e9c4c5096255e406081d287fb1ed40a183fd07fd17863da845c8bb3514c05244bb840a4dc222ec1432d410e7e0a194e881eb024c07a439388b628ba0a1cbe30285074ec0480b901860314acc8392831b4dd4a3f414383a606340a1845b1c790e763e787d10be610720a1c18d0286374434295968727019c4ec41ef92ca54b20a1c14303de090c9338e2683df074c0f78143031a1e846e88461051a3b4ca3b83c31bf21f420a1c18d03a60db43d0839f02860e741cd83d502b25bacaca85b104920e4c22e82692c2511761cd804f0f424a1c05c980900ce374a0a1c39f03de3b4c8ab845d03a637440c6836d0f42050c50a86bd0032010c02893d3097664f42708d3d3131050e1cf81ef22ae06346e8993d02863cc42704143873e07bc8ab845d031a074c6e8933f028664f4295953488bb06341e7d4d91ba10e7e0c681d306da1e8422e843f151a0e941308dd1079e5364b6898071ae60e7a22ec1d3031a11741e744bbabaa5bf41ec445d83a6374422e818d06da1e8425d8f730bb216e462745d9a9b2063225dc45d031a37440e98461267e07bc1b687a10c96601ca9b985332c61b341cf95a30b2e5b6c0ac850b097638bcbe196c10fce0ec455444bb846a3ca465595312f8511760c688952e8d0f4e97b877c879f306434293e12dc249421cfc6850bb2658c23195a3036a65e20f7cdfb031b1e840e9818d06da307422d84391f0e5fec1ec86e725a21964739418d83de074c1b687a11ba206341ce804f07360e7c09d96eb0042042c6218f9e873f0e741b687a126f211720c6c1d31ba211840f7836d031a3b4c1e7828d24ba0f0c1cf843f2e4d0f3e0c681d31ba20db439295970e925f9435983d30bc20f3a1e9c1ef03a611841e980b918850f4e323835925462b1a1e7c43f12da3224608418d83a637440f7836d0f4204bc09b84bb0cde4de44338399031a41cc1e98463079e61843d081d306da4de41cc84611f3e0a342eb802321ee1d5225dc1ef03a60db43d0845d872638321f3cb7f0fa10e4e09b812f2a290ac61108225322109ce03f807b0172030c8eb41ef83a607bc13984391b7509ce1588893056237442f282b11ba2074c230836d04e60e4cb95935b261e602473243938f4238ea139c7a103a609cc3c98dd105621ae43a5845d28ee12ec0f7987d0726248411a83e688bb11843c9836d0f42499422e8a4287cf3b641f34755b16a51021f3ccab14ce0f9c51446b983a63744158836d0f4260d471d44bb9d120864b7042b184e61e4c0e982b109763a8c6e8925d07865f9225dc2b12e4e3742158c27303a60db43d082b1087e0e9413382610b825aaa158c39304e61e4c0f781d306da12ec3a585bf1ba261f46d882b104ae22ac35c89f4856312ec3a5892104e61e4c0f783931ba261f46d882350b5a1d543848a4720ee5f0c1588ab11452294ca358ab68563358c5c3901921c2047c1584755924236c459d87e71a1e3474b898c608e9716cc13946b9a6de011435c44bb872609cc25d8e3912ca254a25dd56704e50f36cb4875487270e4c13943a188c6330a139c74b112609ca15dc46302aa0f62139c1d3079a1d2c13987a105760e8422ec3972e150aee0e9836d0f4209cc61e87990d6612ec3a59399079a07bcba3843f08ba0aec2f2d5970e921786b7496ec857724841ad8ac710423ee44578e2f17422e7c15d8b9a88bb074c1b6845d0bc909ce25d874b079a1e842f0921911263dcc139804500a632322f0c74b09760f340e997470f8610fc2f089311242293c230896b2db2293c9ad8709115d25ae3d081d306da1e641e6874b2e8e10fc25d87c30bc224c44908a4f118248f42308235158e4c3c1ac90c102be03a476c896b142627ec5078a03142251ac5004ac792423c52527cbaf06b622ba498c7a124b65ebc2f2474b89761e840e9836d0f3207bc3928a4f290e08d44908dd12b2e49743a58ea3087e099c43397430ca21c746cf8ed900f625ac498474b83a61c946e8925d08c6565c1e684bb149e521c49082350f420db461e96db1afa09cc72581b5008a3b644b5874a87430db46be83a120e62b1c1e783d2958f0db41cb8ce6949f1c94ba387c31ba260ec62147258f42074c1b687251ba11c76410871c897712ec323471da44e0c5222ec7a108b917960e9906528ed12ee25d947e8bb30f6497f87d089771e842f292190c920f342ec84bb10ce09ca2f2c6492e8e1f0c28185e488bb1074bd743cd8f42074c1b687992e3a1ac47c681d30f420db43cc83cd0d5e5c7422e86cd04da1ae49b78e3a8d731e8403380bf2ec1117636a81d30f420db43cc83cd08ba1ab4546971d03de1ae438e804708d2019c51cc0ef0ef91c760e9836d2e3a1c72392c6892ec11c760e9836d151a1e844ec93212ec11ae6490835b1e2a2084023846900ce3ee405e80bf0ec230045ca87df1741) (ReplayFast.packedGroup 6 0xcfec61846d067e59aa09dd5930736102c709802300320084061813b051649142ed841313b1384e1cc839b072237b46ee86452b0604dcb204e0d81964c724afc95f301124de79489369c031dccc194dfbab6a5ada6f6c32b1bd937e623683352cd537ce96d80c72401371e22095930cda371a4e1c2fd138537b6b8a8bac9bd719146ee4de79bba51fc3224de3817a4f026eed2450815376e19a87ce9b8f2084bb9806e9b7f02f405d97ce8ddb1bb4c5287ce9b6b275c794868315c60ae415081671dc136ce80b8eff02d241c26d8c7a11fb536be27284e3017e400a6d3cc4f09c5367e1bc92409b3712fc36a4d91818a00942734d89af02050a6bec385010201fc15289f89aeb35d402782651ac63df26bac36d0f420e8c132826d1ac642a26b9d29325160c5258ac4bd09562c54abf4d6d897204b43674d65aa4a5f842174d638f3a1e4c3578a529a871344016826b28c9294ebda8a5300592c560ac8c3d162a0a32445c79311164772695c79b23d12cee59d950e9a4352ccc5a84e3091a197a3a2c79d30d216c4a1a863b288648643a24c098b323aac25a8f311812510ca0794609a3b561cb0696e700a6627268bc5b30f3e2e2c92b4d0faf6a4dd2673cfd52ac61b3a66dc2211649332e36786d100a642a2661c5b331ed32ce87b8556996312bc26197b499532ebc437835b0eba32a2656d6dd08ba3232654c72d234928a6a248a289933221c39490a52739324e91f81c6991b5b745e64c898f8e2eb2641cc831a0d2b563f28ce094071f6c6d649fd8fb233ea4cec25b1339187e924956a87ef18b430f8a5887e30fdc1fd83f113f90fde50183f715a931ae1b693f898cb1f9c5c94c6180224084179903498a31f8c4f54a1b84b6097450d4c4f98824ec261ec379306d309e744923d02bd3076bcc970e983304e4a3f413382665e7a5ffc93917fe2992608c7930f2e290a44ad7fb112a2e7a600c7e517852ffe3f38aa68db75cc41f645ed89361ebc91885ed118619d447b86db0f990e4e1ba8bb108762f1c1c94471809611c25f5d21726ca15525f3c7e719ed2e7e3348b9e97630dd422d9450835b31bc0d64b9f8b664ed25c7c3d5020a5f8a36dc7290db52e1e078855696ff4cfc230993d16eb43dc1c44491892250b25a7c0c701921d9a21ec45b2cd90c1605283e90ce6567421e809b060a576c046945c860b1ed421e959d07d20c14b50443d969e567405287b507d216542ce96a12f5a10f4adc8be90f223e4a5a7c7b507d20294ace96a10ce654a49878b4f087a56e45f4878d27d261f4b6594af27052d3e4ba8be89677026c221867329562cec0f649698ce610f4b6489688b37166c5994b3b820e607a589c8c125f925a62939590918300aca4b43e987d25672210c2c532510fa61f480a52d46549c3a188c12c0a1e4c2108be890ef226c992467b8a4e19ec5f387930841173629385b3276612cca0b98a9042a445a1f4c7b508ba1f841f480a50e16023c12b87b52d2e1f7c4b496a3184637441b383fd9e5e2cea047c1a1011e2c42174c2e90f4d023e3ea808f0f6a0ff45e643ed893a1732047ca4f0f6a11740478e2f0f6a0fb41ba96a308b62c4c3f087df2d662d3cb4a8dd12d7a49743cf86690b66332c342945d312e2dc40cb80850fe2097c48f8877142620fc3048b8f03892d3e047845b0f6a2fa46e84b1387da023cb51845b03425accace925d0d0a36c21f6c7e12d2e0fb471787df1c4a2b4463b43ed8fc21c2c3da87df0fba25a4b4a825d2d460fb41b492cb1e5e21cc4438b3b1626345259dcc4319fd0fb63ef8c76811f1ed459d83e907da023cbcb4b3b8e021ed459c838104ba101489c4b398f6a5a8c57cc1432d290fce09083f2959b1bc48a84ac78882462a55bc66d1f212ac61288bfe953319a45ba49db87be276a1eec3dd13b50aee1bc82ba882f105c0a14a8d887e5b8a208c57308212a161bc8d4294df10947004a6784022faa523c32f256928be0708e7c8a4311fc5d844219a5614842104a0183ea366a312c6250ea91876a938c428c2b187430a862f1531267612e8b4e92830c8caba47a384ba3cba3a5c99d15091766cb895b488df01f4040866283a70dbc8e541a3928a16ccbd441a1ac1a177c3da8dd108de1d2c0e985d9303a5a8c368879512be2c5ca29844308c25a6cb958ffb03460684c2b474b8daa1ed46e885d92d46074c23785e11c5e1ed4a29981d0e96182436884bd188a1e8cc0489d90a1e1df23d1d72b0f2a11843ce9461057603346c680ef145e324a3a5c0170f45074eace874b0bb25a8c23785e10f6a074c2219925303a55f4325840d14526064ad483ef2269074e2378a4703a61b4c4b2812c83a7176452381d30c1229bc4a08a0083a71ed42f0840d098a12c42ec8e2f12ca5ed4978879d0b62074c529c1591f3d291e3a5846f002e178471787b507de1e8e3da87df0fc25a5447a8cff18ee09643d192548e9711bcb5185d92b3a1ab43ce84610e961d0c5f4871f0f9a116c32786572eea6352509d76b0f6d27d61ba8af9086125b606b92e28bbf1784bef446f88de27d450985e10f6a61a432485b30cd2521c4b6949d0bbe291c09c446f8bb2284ccb4846f0d5a131425897b519950ba602482e893eb1ed46e885d914265a8c4fa85e1075d293e3ef9756875f37ec34283ae93eb65a4237955313e9291e33481b316e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a9489586cf09865204c4e95f890d70964435449188021acc3d0843f1d460b642488f81009e646a411c13b0f75194ebe58d0487e331945a241eb803235420aac1eb02aa1df2151c26b04c600b210ec0fd2c45055610e81550cba07ac3ce87752b46273c367421d83d61b44ad1877482ab0874368821d246607ac0aa87c30eea208c2b994a50a563514c5a421da4661e4c356972f0a7905560f58e63246615cc2958d452a3e63cca47879d2bbe208c36780532e0e53cc1b18b730102194c9038269265608740aa820b020a1c7420183f10546225a1f8cf9b07e22a1c50c4653a4661e743e286530d9e014c0408f231c46510a791c05301021e749264e6383d61dd2411c65b0cae193c41181eb25f25a6c3ba95a306160204367848500a6388c9428e629d375c0421b4e63861615c45b986911e3e4154b504d93888a3c7c21b41eb9b264f3428081ea9c23091c8154cc1a9e61dda0f5cd93279a1e743569453131616cc0f59647139f1e6490c8113312107ae0f58b7313365a820f5c1eb0d5a02044e7859683d74f3432d945300a6193c356865716e61e7410786872e8a1434c36969b2a2649140f54c03af62300c15c82a722b5300e79b82a11e4507ae029921931225e6c0f5892123612dce5b993610e861dd43bb868b31352dce919852b2e5e15cc3e94b07a79a59f2205c52f1c5a11fca31431f888210fc902416b998205ac5b98c032b26102c18f850b160d102e5b9816b18064a8c05f80b92b263a6c205850b238e38440b990a1020a4ffca81985498072dcc660840b02d6087c7ea906f078e45dc601831e96e73304205816b055a0a845b98e63016a300c7f14e63a21a0f1c7ec4b7399820a84156816b16e6564c96e850b1cc50c7e14a831e960f2c1c8bb4e639cc64432740c48925f933067da8cc1259a489c0b5840b1f960f1c7f18fdb05363f52660cfb5081605ac7408cc123320f1c0bf915b207e4a8c08292d50172180c9ff919b25fa0a6c8924fb58a16263cac9806f00da40fc05d801b02ce4cb4848440b82d62dcc2054cc1a33205cc848431f854245120b5ccad043e0c7c95f816b0a1601bc03680bb00364cb218fc821235205fc0b99045212e564c96a92a3017a02fc07780f1234e13a474284d90c0a540c8d698e3063d2dce5b987ba863f46447eb916323561dc4039831e96e733045b94e11a38e13640bf8173209e4b548504cc1a48a300e285887096e720847ef9245281a49d46018cc116e6263cac9806d0036384489f8fb5224a44f47ec80730ee213b41e392ff221a450c18fc05b063e28ba708c6c1055a46526a0c7cf0ef62eb2660d2450a1638447ef924524ea5ca4a06898f2b2601bc03680bb003633049968fd91fe613b41569196998335041138cc0980749146018fef1fb23f7c93a8ff30d823844b948b011fba100a7f9d09d02ce412a7f7d2bf2489398e8a08e6302e60f1c83e4fe3a2ea05fc8174fdf843e45147ef919b052a45dc583850b2c5a564c2fe906e960f471c5838173078e42827efc8211fc6087c96680ef20de413c037806702fe06fc00d91c7281a300c97f863f0c82471420091c92ff61a5c0f38a3f16313f762858dc69c232dcc5e2c06f00da02fc7084b738a1649120f8c1f103da041cc5c4b45968a2f1412c8b729fb745040bf90229fb3408c0b3907c9cc7398c8a04fd5a38e05fc8274fcd96524f441118cfe9807300c31f806f00da02ec00d815c9f973f2c0b3817320993f2e7f7817f213d2c1e8e3818902fe05cc7a6904f31824282491cb070446248a7d4c5052b0d248e4918d029f4f43c415090e896db17f40b043a7874e39f43e386d716da10fcb938f658fc63bd63f38a649cfb00d40a187bb248a0e9c21f97271f720e9c21f835b0286110401a9245046a24dc79489d705720ab477a8edf02ce3b3a49bcf651cfa1f421d3c143006a0e9c1d2879506e60dc48f18fa70462491449b86e930e21d247dc8fa92cea015474a89d89f5300d41d38143248a0e947dc879506e224dc37487491f513ee6285813b00de17e474c87d09f531f446f689d8926f533c712423186e20dccbdd921b0172030406183852f2608c4033909908ca24da7d3c4d509ba04ea7cfc40128ed3e46029804d0f4d3e3e1138b929efb01ec04085529ea756fc9fa87749e2b33fc3ec8d1890d30b2417b886928d13c360d595df0f22488a262c5b109621314ad04e559caa553277cd21731d2558c2a74ed98c024862758c6b30e4253cc17f996104e13abe10c8e889d3302f405d84649cfb085cbfb4e6382e605fc0c4907d2046630478649198ab614bc48c4e5b913658f271cc03700c62f6406c90ea980705840b1801b1805289e71c8a271439395e106820f0fa137ae0638dea944f0d441a58a269c772aac522844f14b938e61a6834b14c9384e9fe973c952b62c454a4ded92ea0cd46f5c0bb06c124e649c94e69bcf2aac6eec7db14b929d690b94168ba7126c7aa4413882645148cd82ab1e99104e7098f370566449209dcded0ba60e5c20986ab0d6a37ac09d805314e904ee09d8de688270e3c3d0841324d6032c76a45d3ac5a37ac6ee813b1bda1e842e987970f2a51fc241943d2902032ca684e27851627622e9c7a1074a10fca3f85d31daa39cc99089d89c4b1f3c76487cc827704ec09a8dea9c270ab415c8f0c88271e843cc848d2901) (ReplayFast.packedGroup 6 0x1a740c485911fee1fcc3fc881d1012212c193844d134a4da4a8090c3036e42142169422800713b407b9169019e039407480e71e424564873847303f217e48b585910006124a2c8c69d03124c8c7fb44938312015c0fc8493205505262c881490e63278c7df4149817202fc39880bd0292439ca7c91590b22412a3a9c55b22cd05262c88f21006205248b5873109da03dc8b4869d1fee06243fa87f90ff61ffc42588bb134a430c3a985311c911d4e27680f722d2033c04485890ab61d4a2c8c14922d61cc427680f722d2033c07280ed1f7e439c34e8fd522ca14d42c8906f22ce156c43b963c8b2303947df80f722d23f548b28535029245ac07690e70d3a03bc8ac84ed019e4e6c40388bb120e16427eac0ef22b21cc427680f722d202fc73884830a0a32dc26f85ff22de501c3b8877b1a8d3a3e8618e498cb6459a6b3c90722d127c6873904d1e4105260a48fbf01ca278e0748dd2829339c405f873122de59d48b285f909da03dc8b480cf0a6a278c8ac80f301de439c79089f1140245c40a497609403157c7ea4149a2ca03dc8b48535010645bc39880bb1ce2501c32b85511a921eec3e586591c5e0f448618d67319630ec5008149210927c687388b511661fdc3ff89f12089278e3988e71017e17e41a28ed50a16374a398c0f722d245b4398869721ce03b4079907893a71dac8b749078ee245ba409c5e92ff51cc68b689d313c6459c24587311f7e0394074915906460c748b891552bb2025c9648f348e6345b407b91690aba13b43988801100e1fdc45d881322b203cc07790e71e4251ec4f8817b20591cc68b689d313c6459c24580b90e623c8407780ed22b2439c191831d22e24554aec852d2c32587c335910b205a63e4724473193c6459c05884ed019e241c8ac80f321ce1cc4816817b037e4e8ca3d490789160c8c18e917122aa57642968347120d1cc64f19167016203dc8b4855d09da033c05f8e7121ce27c43f987f90ff6235c42588bb0b12163c29a91650cfa19fc2f48731316a50f48b8940722d61974c428a538376430a4f8d0e70062017427680bb13e251ea4f1c0f722d2157427680bb00ca22d445987f7114e1ffc4f1915901d203cc0778fbf21ce3c84298961f006251ec81689f19fee3e0c82a916a93c703dc8b48e7106460c748b8915513c63efc298961922160914b1e916500a64f9479080ed13e2411487349f1817e02e42418505005a1384370979a93c70d140728dd280cb13b407b9169019e16242988fbf01d201948ac49d381ee45a48b6855d09da00347df80e501d2039c8ac80651e42015c87380f722d2157427680cf1162251c49581891f06430cae4916a928f015c45a88b10fee05140018062902713b407b806522d1003607b916922da157427680cf017e01cc006908500b208144048813116223842c4853522ca19f4269c5e90bd650f48b5400d817e02f405c800d21ce03b4747907880cb38c48b7400d80e603dc8b4916d0aba13b405e80650bd2134c44d814500ae00040068f2101de45644a391670a6225b428e82eb05e60bbc385910b289a45524a3c0571e42485c285916f0f7a38bc4f844d389da03dc8b480cf017e1fcc45885890a6a14c48b29167287a485c8b585051e4200c47f44065a2da07ec03980f722d21574067937309da02e473880571e4203bc4e9850b00ca45ac4a389e302fe0a7426c84d30c0640b490c8a53318113b607b916909da45ac27bc4f722dd382602c90848ea741bc8b344ed89d203dc8b480bf017239c48b784fb09da3c848b280ef01ca03b40238483287a59d48ac8fbf21ce13842f485fd0bea45b434b81fb210a0164704832106460c748b1917122aa1b84a0384272f521d4a704c0f722d2157403980cf26e51d4e190831d22c6455493787531c1142460df928930b141f696c9164a0f3412c8ac507789ea45ba839c4fd22dd41c6c459164a0df06ec832c65b218541562fe8ec0a09b3e0c0bd85fb2f2240b207bc0f722b203c4825cf21057245ba823d3e522b14116b0f902ca07f439c7908f8302f6214c8165035aad2533a817ca89044a28227fcc7cd277e1f3a248c143321e64a43a9971132121f3c2488ff91d325322815c8b1108a036c34e822f06a2578a811d0f72c414086aac92ca857b0af4a9c496992d2005a4e3c44303560dbc8bc89c6a033083c96d41af8d1606ba801c79b2b0e3aac35584c319621e64577956927cd3c8e6338f2313b13fce8148edb053240ca491c92329cd1d967e694a88ec35ed41e843cd8eca0f343b04fef8f2a2fa4213987c9b2b06cc6ca4c93904227621f0c11d07c2088c6494fe38d921e1646287849fbf0dbc2364df986de37e269fd1f71a7d3f761cd8db48d33034c34c4fdb88fe14cc734886501113f663c98795022d36be2ee981e9797051c2748daf2ac6138cc74802902c22f2a7b7c66b249531866308f6e9faf01dc9e1446ba42211aa7eac76b0b153f2e2988fe0973709c47358b5d97362d7412e8b509f6b1924c36864697372d745cd45bba8a64f34029879d04ca16ec26e97ba9e6f1aaca40933924d53c8e70696ac9d47100409d4d3b8f76050a65ecd3b1979398e268992d0e9e64942309349046a0a3457182bb265534ee3f38d3a9aa30b24c0892ce98cb0d2c4354b7386ea0ffc4fa4823af02208a543c79d198a0dd49fb4a198d56)) (q (ReplayFast.packedGroup 6 0x200c05b8347010d05ce079915901da3c840a484ed15ca05440e4890d02d240b2058c10f0bfa5a2a049c00122da03dc8b4869322d605241008205040e430c8429163079652e2032c0031f7e000403280b10019019606780f722d213b4000916d0aba000c7df800721ce03b479080f322b201941799165029219f42f483e3210a043cb4540658062236446e87ff116e021c1a6858e800f000c7df80f722d200048b6855d029213b406780bb043e1a5c0fd809322c6019484282f322ca0f8c33e88db11c24a744269859045640b47c18173000e45aa1f1c00122da02fc26942f38a6a386c9cd4093800245b40fd80f722d21a5c10f80031f7e052406780bb012608acb1f847322b203bc7908f83310a043c0af822d8bfa45aa049c00122da07ec07b91690d2e157427680cf108a213446b88bb0cfe24542c487c70f921da429891713082459c38d83270019000e07b9169000245b42ae8149019e02ec07280e901ce3c848ac90e700ae1a5c0fd800300ca458c23983212c7e211446b892b0cfa204c8614065821e541201dc84d0455000e07b9169000245b407390e70d2e039406790851f063db442487f70b2100060a484ed01ee45a4001871321ce2354000916501263c844138e39006e1fcc3fa88310ffe0bcc861803b273661bc0328fbe807708b47df871321ce0bcc86181b9205a01240a4810900024594049882709da03dc7908e390fe6226c01d9169017258f48b3848b2f7604e2179c00122ca13b407b87130126209c7908e390fe6226c43b9168845b00048b284ed01ee1c4c04988271e4238e43f9889b21ce45a4837873c812700ec38990e7029202ec0728fbf012606ec0df90c3205a2784114c0432e2d024e000916501ee45a40728fbf00760524001871321ce23549cd87fd1062024ca6d8ae5210a6364861409381ee45a40728fbf000245949cd8803109603bc8ac803b0292000c38990e711aa1e5406780bb1ce2458c2398afd04523a244579085028e2b9a01dc00122ca0524001871321ce235427680f722d2033c0db803b01de03948ac8fbf0a6a4e6c5998803100e212c45d933b22e211ac8b18473045a32e434e850b22d500ee01d90c3036e00048b2814900061c4c87388d509da03dc8b48f21104e38e401b93db0fe661bc7df883100cb03a48ac847322c6536c0cd8101210900ee0db800122ca0524001871321ce23543ca879709da03dc8b480cf017a39c401d8f21104e015c71c93db0fee3efc074809322b2546c32d915522ce156cae8403b836e00048b2814900061c4c87388d50f2a13b407b9169019e02ec73880ef01ca45647df803d0a6a4e6c0a88803100a201c42587eb11764cec8b8846b22c611cc190822d06a615f47448e0912390006000967522d5001e28895928003019479080e51f7e03bc8ac814900061c4c87388d509da03dc8b480cf01761a7401d81b7037641bc861916702a227842ad896d081e10b4000800707c6455201dc0651e420bcc241803a85e703dc8b487310e26439c0a4800311aa4e5442387ff0d3a019479080e51f7e03bc8ac80cf284202241798531090a459a46ac1f903ee458ca6d9084807703947df81490f2e02e4738803b0072442c816810930a91cc638990e7000605243ca80bb1ce205cc744908480cb1c4c87380f722d2017441388d5210a07dcb3a916b0d3a16443fc87fb109622ec9b4806522ce41bc398406581ee45a42ad8064920f3d9c86148d5800605240878e4a904f1c4c00181490f2a02ec7388e891f050bce0a480bd01720bac17982ef2216455412380532e020b82389c0bd017e03b479080b929f2411a0a8c1490f2a1e5c05e8e7105d60bbc413400381ee45a42f4800322ca05443898f2117b21fcc40e889b0c0a421497690c310ef196c39ed63d22cd1c4e0a8800322ca17a40a484ed01ee45a406780bb01de039407691591f7e439c03985350bf218148b590850d3a01640fb90910e2640b48b880430e7a2004401929d11a2212c97686331eda430c2e181b7283e355239ec0f722d239c49cd9411036e06ec17582ef21864554537964482a3054407690e70bf218148b581732109054679085f90c0a05d2001c5e901ee45a4001855b22ce59d4302916f210a05441eb88771e4205d439e4877a2c6120c0a484ed01ee45a405c80ef01da011c282915921ce5c0465b84730ee20f2492e8cc6904f546c8aa473d8b221fcc40e92ed20c9164679084ed28f61cc20a8c0f722d21814842967522d645bc2f484ed0e7a3c840ba887702a2439c413869d11aa38bc31b4003800617e48b5400380060524304873d1e4216440c481750306439c1e5936720591cf60a484ed01ee45a405c80ef01da011c8ac90e70d3a120c28297012f6a32dc93786d70f8e1f2c39e91708b23000c0a48f21120e1644842490781ee45a443b90e70d3a033c0fb8151104e4a7445d884926b2578a0a8c87721ce17a40a4815125da0ea4a6290c290ef17a40a484ed017e02ec05e94451f7e51ec3f9881d10ee421497690c308521a1494a4877829216461e5810f27a9000e05f80bd0172000c87380ed29f241e2001d1630b223c84001927522d5000e2c88f2101de4564239832103f2000c7df80f722d21a7443b81730c0a421243bc073127646122c8c1f900063efc03985e9029213b407b9169019e015c01885f922d6) (q (ReplayFast.packedGroup 6 0x163c382863686ef01ac0018a1f14a628321a4c1fb01c2000c45a88b7128e1fdc425947b1dd65e947df834922164acc8ac435da8664bb2003c007067212540b6805d0a290ce68b480010672077c1ae916521ce03840b684e900062f643fd88bb06ee0f2c1ca916d0d2e5d021e5c0010a5a14d471f8fbe872b01ac2fc95f486ef000c1ae9165036e4f6c7df837183c60794179435d8a0605b21a3d2df052d0ce68b4816d0672140c8b2433986724b947904339846a000c0db81d9067105b63dd816c86734f6c7df42f39ce21f12165c00304510a0e3fb8229a60e45ba0bac3952ca505b60b6806b0c9505b68b5806b0f7a0fba058c5e90bd6137c2ba916c80d745bc058916b00d645a400180010f7a05b434e869321ce4d2c8b6416d9c5e2aa2058c06b22d2170c00085dd0baa4594058863b02da14b40ba81dfa5463c820bac1df000639c406e803717b21fd43fd889d1176127c252847d08fe459c8b7808114021b048b8910b28124bf2058c06b22d208a4058863d02e908a603591690bba45940ef85c300060004538984f1e4200dc5ec87f30fea207444e849f094a005423f86bf22ce0bf490b992114f217a42fe916d0cf2053484241df800213bc1418f2082eb17748b280030a6a3efcad48f2109de29da0b6c16d000618ec3209957153905b60359169000617a4058864114fa17748b280010a6a3efc72180491c7e439c0db81cf218605b40338f2082db07d4070800317b21fe442586a1045502c62ee916500d645a42e1800300020a0c90b8f2122ce13bc01b8bd90a5e11fcafd87f480d7000403593910162141c8b540b181621824a4e40b180d6000498d406b800239c4058949d096601442eb84bf319e4de4184938900d60a5a058c52d0b8617740588fed26f102c68b28c951e42439c83b80d90a0e00dc00180630fe61fd440e889d093e11f400a856909be17a42fe89092109000e0b68f210162000c87381750416000411c40b18006439c0588234822715a42d440b183be000c87380b122d2044c0b68f211ce244843398beb0bfa42140b4902d03b61f120efc0b10a0e45a20b6c0b122d2503400190e702da4b94816416da2d6000c873816d318a4212089c00321ce044c0ec902d03be3c840b4908501623ef48b441df8006439c08981cb03b240b40ef81e1016245a4ad4851322d605b4c5d90848227000c873800104662084790800321ce082c842816927f640b2058c00321ce08d4058800321ce00040ec902d02263c840b4814fa68e4212049c0410125044e41080b19ce2044c8b280b1210a053c06080c904523c840ba8169205a01442ee84830a0650f4b7984e10bea1aac711979b1b5d08a6089916502ff000470b414f829e000c96d90e68163000c87380b1029e082c0b193cf183902c600190e70416044c8b2800101620574429801b205a17f48b5818325063c82058c14f0006439c9e2916f070a044c8b2817f205a30f400190e70416446c24180b10ec245ac02381831e41062619b857326ad05fe0899165029e000c873916f070a120c02893c50ec105ce4ab8b1282a313ec8b7414f8002044c8b28e171ba5052606b8df70111044e000811309d213bc0378f2082273efc00190e7022605240a780c125b5053e00190e7016e14d406b814f05d6504440388bb0b161da46f9414f8006439c9e29163016e3c8402b853501ae01cc000814f036e4e6c3fe8807113622ec2c5876906ba0c6c198833710120ce48aa917103fe45b47468e8e829f000c90290e6829341e4089cfbf01260114021910b205a45bc36080310a6a00f4089889f0a1612942e3916a8227000c8738801273603de0db81bd1382430a076d68b210902de2af855d22e261148b640938002019a006c5351eed000e0018f21001a40b40bf916b00cb142c018c00100dd003600180079e4200049514003843e01740bd81891f0640b48b58105000617f45c78b6c8007017410f818922d627c48b6817b205a3e0c08280d90f2e1e540018fbf0062001c1e5837506ee0db48b18daf22ca041473885fd02be5fec06090c303763f6c8b3848b316a4bf4374910b029e0b2c8aa400780ba087c0c4916b02f640b47c1810516d9000e02e821f031245ac4f8817b205a3e0c082800316da0844024810506ee0db455b813880071e547c18e710bfa3a22000c003000e430c0068fbf037606f4873902d01da03cc000804f1e6900060a48003000e430c0068fbf037a40b40009647036e1e547389718801b00040a48797000e198433587c32c8e199c8618003036e02e407390e7037240b40848049322e381c1ca836f2f760dc429482e8800f000c0db80f722d200048b6855d029202ec0898ae5036a458c2168375040e45540038fbf01ca03a40738f2122b2439ca48869708e6212c81f97a4800f052400181b715ca458c08980bb036a10b4193800122da03dc8b4800722b203cc87386970019001e0a48003036e044c05d81b5085a45545729163064e00048b68207068a0bbc0038f2101da439c0df82292059001e07b9169000245b42ae81490f2a1e5c0678e7100ba015c0188a91123a3cd48b38535139e4592001c0f722d200048b6855d0292033c0018fbf00e6001c87380ed01e63c848ac805700620194349916b012602c484280b731b2430c0a88173010e458c52b87fc816f00c402b8073106e) (ReplayFast.packedGroup 6 0x5248b284eb0b8e4e6c0068801002a20920a4c5a922d61da48b48005205a00e40ec91670a62156c27b814883b3120c2d4916b0ed245a4002902d0072000c1a381d922da1a4c2ae81491d2614b479080470a0a58920ecc3470b5245ac8b480010c6e439c34e81d90c0118de1a3800102da180670b8f2082db0204001947b0cb605b486145a9a2d216a4300862b81ae001481680390006142c2fc85fd22da42142c780fd103e1ffc93e939b0112049c8b2852d0b86011c9c546018b521da48b480d7000a40b401c850b242e459c298855b01121ff4403889b11761634300920b2cea439c34b916c8c03142c90b916722d258f48b245a9a2d2001481680390006054679093db22ca0544003853122ce15c62b885918a06485a0a8d16902a23c822c7c005205a000c2f485fd32b642122c3c0011ce2150ca8e83092bbe50ea2b8c5030bd200148168003068e64842fe916d210a0814bf5921f0ff251ec93a8f2086bb001481681bf0d2e07621a3c4e900020d742b8834686bb13a4000916d0b0e49841ae458789d212142b792170002163c32a85870b4645a22c3c5e9000a40b400180010af615742c890850976161c34b857f0afa439c7df81cb2875164627480050bfa01aca3c80470991163e27492170bd215bc000852d0a76150c8b48fbf01ae15742be908524c201aa2bec073000a40b4001800101fa081494d97eb0636207c20c87ff2c3e439a1aecf210ae213a490b85e9000a40b40198003218615f4296853b0a8645a40358fbf01ae42140de835d011115f6a4c84850ade485ca8686b32c8e262a2b8c4e9000264848b584f922d214ecbd9416d800a40b40de80ff0fe61fd441887ff02da066a2afc005205a430c0de8f2101a2000c000916527b6205c8b492bd22d505b6002902d037a000410081ff22da458c2b8958b29fa05b2276c1f7000a40b40df80030002616440f929d0ffe2124b0f852d0a66459428797b30d3245b2249c005205a06e407f800322d6124c9bf8f2109da4592294c005205a14b429f961f1f7d134e002902d01fe07d4269451d80060cdc1a1915908d6458a276c485008e143cb134493800a40b40fa8f6b22d2124c06c9885102e41c48b6449383ea001481680ff210a124c79080d9241a134e41a819a89270014842902d01fe000c234916526fe205440e92ed0bd23962235c0df266d10b62968531099201347df42b7870a00042c78e310ed6456415b917087df001481680030432083c10a908521ce430c0dc8f6c87c718ac6e943cb97b224a448c439589e245ba1bbc0371fed0dc64e99170868f4984790423b8a86459c2ad84e90a0a3c848b780dd03b622c4404831b068e5e12116ce7126d9077e2348f2083b714b42a187530b110766068800328f60e543fc916d109659320b6d15525ce4562035d1691e4213e4116400988d24592003d47b01a24f5a002c06b000a439c0ee81db05e50016002800903b201ac003916502da3efc0db84e90006141c284916b1e4251ec73787f922da212c32d90c30d3e26920ecc37100d70024002800100d614fc71f406b800201ac0ef41bb99e61bc4678406b9f7e01ac08390c302da13a4001947b0fe62074082908525da17a4014805d000a00242b380071ba60a5c0dd8599160e1dcc2958eb1316906ee08390c302da13a4001947b0fea1ffc068800722ca00f400280090ace00042d3852d1c06022417581bb2bba08cc873406b80ba01ac6eb8296801300240ec916a80130ddc7df806b001208ec00283771f7e4e34738938e8477012411d4377a2de000403580092546001c0b68f2122ca459c23f84e90006355c0688533036e128436096d522150ce618d80cc801307648b580090086013c14b41d9800a141c0b64009801217a4304806b1c1d0026002816d0a1242148b3816d09d201ac0018f210012053c3f9881d25da287c861414f9e42000ca3d8dd3052e4acc7df4009800e459401b816d09d2000c0db8d571f7e07640e790e721864a047fb4007800a14040b64005800245a419c916b029e45b4002869d2696439a002c14f22da001c8b2916902da01ac0018e71000a0ddc84280090ab6459c2828081016e374a1bbc051020a08ec9b3985b027e252c1b68c6b0c023a02004c14f22da00140039165000600242f484830aea4f8cc88967e801300140a7916d041e001c8b2916902da000c00085050aea45bc790838501ba033418d8ecb25c2430a002c00722ca05b4282916921ce053c8b6800722ca014419c916b02da13a4790800500120ddc7df400981c2000c000807b1b6e38fc296854322ce01e42ad8589116a22cc3fb88a71fee3bac004910b0a3a4acc183957b22b24ee42499162800b3c848b490e7029e45b40b684e9036e0e540028fbe872b0384001947b0fea1fe43ff884b29aa26947474005836e3c8419c916b22d205b42748003039e430c0fa93951092211c3fb88331fee00140cd414f867245ac8b4816d09d2000c00086930aba0f8c0db92a31e4203740a790e7310a212442687f7117651ec77585891f7e442c29683631ba5053e000814f22d2157419c916b0d2605b41f78f2107960e521f7c00722ca14140b643e3a2d2157419c916b0d26001c8b2805102da01ac11d908507960e542828f20872b17ac2748003072a45ba1e5c5eb040a235c33e439581ba157434988b1119a)))) (q (q (ReplayFast.packedGroup 6 0x142c18d9273029d026e007809b0ae23efa04fc10d2d15026e00785870b21003e002816d1f7e036c020800f22ca150c2828150801f027c0db800f2186026c8b68201000a40b407f916b00064dfc9cf8814813f05b47df80db0082026c8b6800f218645ac002902d0006000404f853f0a86639c8b4916509d61a4c2e380a90c6618e42f485eb0f6a4214702920f0372439a054c005205a03fc00188cf24fa4dfc0dc80a881b7026c8b6816d1f7e145c092820901b502a69a190e6813702a40b68fbf0252026c002902d22d6150c8b285c7007e14fc8b484eb0a5a003c86180ff00060624885819b26fe206c450916f0d8212920cdc005205a00040dc91fb21cd0626054816d1f7e04a42a2822c82530014816816d1f7e02a42a191650a7e45a4296800f218603fc0008e71025202740db81a5255e439a094c005205a45ac2e3803f09d6000c020804b1e42442c5ec87f5113a49f4252825d025102a6002902d001e430c07f816d1f7e45ac0018001031245940cd80a32dae06dc790937f102e2054054939e83370014816818922ca00fc00790c302da3efc8b5800300020bac0cd801f0082012cb978f2122161c2c2798f6721ce0bb418d82d522aa08fc16688610fee2f6403180db81b645a20cdc18922ca05b47df8001013e06dc0d290e703c2066a0d2c005205a45ac00790c301fe000c9bf881909a5066e22182f2831305b47df80011ce2547432791e72875003e24281a522d205b47df916b0a2e001481680030d26082411e82e70396439c0fd848b01c208ac424884d253a22eca2790850422043400791650a860d1c48a818901020004066819b0a55003e0708693000607ec115884d1176212440c88450102145c002902d000213ac7b489150016003c0c4833902890b9e11e816d1f7e145c0d29169041245ac3498005205a50ac2a1916531ce171c58c423d82da3efc28b81a522d20824020916b0d2615740408005205a000c00081b7285614b42a19165007e171c275823d0b1222d494e889f11a2513c24f84a50c72421423e83e90ade508cbda8c36847b06948b4916b036e145c1048005205a1a4c2ae800301c2439c90790850bd612ea104cf2101ba04920d2c16d1f7e145c000853f0cb645b40d281b728563c8409280d92c96439a0d2c65d02da3efc32d916d0a7e45ac11e81a5041250aca0a90e71e4239bc8b2423d8caa0014a43800102da3efc29f916b205a4a8411e809f2cb2505429b801b22ca023c0da85c7164210ec9c3423d82da3efc32d916d0a7e159c040851703965e2c87381fb091614ac0cd8f2101b204920cdc70b06360104b6b802d05d60b5411e82d922aa0b34bb4851c82db05b4873835d22da41940b690e7000a40b40df800d01fe07d426988190926211c419819a82db145c1b882e722da3c848b5906501a2001481681bd102e05b41a3916486e30dc4018c50900610dc60bf91650ade45ac002902d22d2003429a81b7037a430c907908506e2121632d916c86e3035c2ae85eb0af90d7628b82e7000a40b401c916b0006000406981fb037e1a549d6800d0a5a1424c1442e79e42034409240db800214fc173850922de3c8406d915906c63e12173c53f3051081e7d585a483b319d42b780010a0e485c2c7881f0ffe0764a4990e70a52168a0ecc48b0ade141ca4c92170002543495e852921ce3eac7414125824a459a0c4d1670ae60dc2092c1251e4245ac8b484f9000a40b4001803300c61fcc40e944f210a05243fd88bb0d26157415b916e82930014816820b0422241c8734125a2d600148168f210066000c0008567024a168c27480630fe61fe440e88a511a6513c842931b0ace00042d184e90b4e45ac002902d0006459458385c72cfa521c0a490e70d2a2a220a4d16f0e161da4040800300024d5c18d874722e2159439d86d7316a17a47bf8634824b0014816803300060004296853f0a763efc8b284f3000e06dc0df81bd21ce592c861406b89e6171c5364015801a077c0068005205a00e4001800728f6243429687f524fa00548ac805300d64a5c36686e923f101ae2b687732a2100561758053000a40b401c800305de455497d9649048a0e04bfa86cd024a0cf417380fb223e1c7a006c1d91ba60764002902d002a03f4842800d029213dc175818909d201ac24196e509bd06260ec84f705d63c84006848500a60014816801501fe430c03e80fd210a002c07d814922d2035c01c80030002001ca3d85310fee459c88f865b048a45b48aa855d06ba439c0c491df22e2458c1038fd6890b00340bf81491e6a121427bcf21000a40b400a80fd210a00340a48003121a13a403584831c1a137a00ac005205a00e4001800d002a0d1c0ec8f2128f61fd493e81250702049c2e1890d05d6001c29681492cfa121402993550d9a13dc8ac82ef25f6455227bc001307d1216175808300023cd4b4c917a83b305fc0064151890a589200ac015001a000c002902d007245a48b591670a6205440bf8f2082a313e40034015a2d2001481680390006054493a800d829245a4041800322ca4f6c790800d09d213ac8b5862b242e15442c2400da2d2459400193db1e42001481681d922d600342e1850b0c561912006d39b1002206406b8039001a005409341d9a736200440c80d70b8e4dfc00a800c829345a406b8005205a00e400185a922d6) (q (ReplayFast.packedGroup 6 0x40b40ed9169001a3efc00991650b8e14bc0cd41db80b24214302916b000a40b4c458509272e4594ae285c713a1038e8b68579013645ac002902d0006038406980df22d23efc8ac877322de4fbc234910b0daa56a48b295110d82217c2e38a8a808345b400591710af200548b181f9013645ac007916700f2001481680030002202c40888090ffe1fac42281a51f7e01ec02080e3036e06e404e90c305d60854066833722b211cc11783530d3a1da48f7916881c707e4007916700f2202c3ff8809108a06947df92a7113e000c235939522b245a4743850f22de038c8b241a583f200148168003037e0034a18846b05d609348ac400b802a458c0fc809b22d6003c8b38079000a40b4197800b22ca06947df803901a600340ed81df03b3015c0ec41db800a40b40d28fbf037e034c0059165002a458c19781f9013645ac8b6800f22ce01e427481db1e42015c953920d282642120edc4e9001641f20d2c00b22ca026c8b581a503b604a479041db800213e48b485492635069600a9163065e07e404d916b001e459c03c8005205a06947908057006603640ecd2731fed0696005819fa2ca004e28295a8801700548b1832f03f2026c8b5800f22ce01e4002902d000612542e380871e42004c005816d1f7e04a40cd852d0a5e50ac8b496150a1227420cdc00f22ce11fc002902d007e22a20c4c89b0a3505b629993a48027003c8b38079013645ac00a916303f20cbc0438f21000a40b400981291f7e034c2998151b296202a009c00f22ce01e404d916b002a458c0fc832f010e3c84002902d0b8e12548b6801301c2034c06f91691f7e45648b7850924063bdc88586d50bce312a071c00f22ce11fc002902d0b8e00fc251849f0d8214b41b1910a8027003c8b3807903f20cbc0438f2108fe001481685c7007e000c953880b288e206444f92b1108a127c29685331f7e0104a1596d7036e0bac235937f22b2004ca7f8fe722a9021e02b84f301b249cc1bb4015813645ac8b6800f22ce001481680010436038c2b594c922aa00548b2803f0b8e11fc0438f2109e60ddc3f987f51136227424f85331f7e01ec9dc890f22e1021e002902d013645ac00a91650b8e45b4007916700060004043917124224ee47df807d0a664e9407bc0ff2185021e002902d002a459401f916d04360004071856b2992455404d821f001e459c1948087277601f403d90c303ce318c7df892d0a66246a043d1590e5245ac8b2916f09e21db428487771a8d005607181df013645ac83980d9000a40b4019916d04360004071856b2992026c8b58ff70fea1ffc07b8fbf037e021c00a917a81ef1fd493e87f310ba1fdc06c8005205a00cc02b821b000215aca649155088e003c8b3800300f64c34a0a93b9267a4eec17581b722e255ec18d91591fce3f5c16794bb002607d49c240e3813645ac8b6800f22ce00148168003000245a400680e10d3a3efc03d93b922e2038c7908033079613e47fb8e9322ca1fcc3fd876f009a217445d915903b60284a7f836305d64554885823f1fcd038e04d916b22d245b40068fbf0252038434e800100f64ee48b8821b001e459c2ba80f7019a532418d833522aa4564071876f1172148446f91650e76120c28293ae825313a4ad440f7801e0004908821b299255ea04dc09b22d90036002902d037e003206dd5a91e4102dead48fbe81530e1400087710ed6456490991708137003c8b3800500060004b3a916508fe024c8b480e10a5e026c274850b1e4245bc5ec809f89421fec45d86fd1c59026e3dd85f90c91024e2fc85750a0e168c26f866b27621eec321400f800a40b4007809321ce026c7df81bf001a141c04f992122d9027e04990e701363efc002902d037e02a4006409b8126439c07b916d03f6027c29f916901ee151404d9165000639c405b81b70252036c3f98bd91e4226fc9544129813e14fc8b4809321ce03dc8b686970aba0384296800f1c52485c2c4850b06923c8207bc09321ce003c002902d3242196c27480f6816f024c87380e1000645b405b8697045503ee001892e813f003c04f85f9013e024c873800f000a40b471492170cb603de28590c31ece3c8204fc09321ce027c8b480e101364594001916d03f61a5c05b822b045e06dca158f2109de0d2471a40b7813645940078003109221143fb80db17b23c842859216813f003c81c8507040e5262049c00f013e3efc049853f2241024e04d91650102000c000916901ee024c790805701ba2f643f9883101da15bcc5a916f01f6421405b80cd05da10640f9820d22da430ca9191630aba24ac228819e816f0004001808122d203dc049856f316a03ec842809b22ca3c845ec87f701ba015c6e980c7000202dc19a932f22c63aa48aa4125818e45a479080dd00ae000408691630406374c05b932f1cbe4552086d4fd1ba503ee105816307c64d5a076c005205a03ec07e80ec81ef026c8b2800301b61fcc5ec80931e41036e007881d0bf2163c8b64093813e024c7df409f801e0014816809f281a03dc006409f813e026c8b2800f00063c8406885f922da163c90f87f90451027e7148005001e026c816809f218606f4006940d1e42459401f8003000e14b42af409f8cb645b404f80a983b2003a04fc00f013e421432d916d040a0164039800122d2003406b81b70aba15bc90b841909d2) (ReplayFast.packedGroup 6 0x368b580050902046a005c5790f965f72004c00b22d200347df801522ca0004004852d2876013405084430026003c8b38483085a5b7c2654009801600347df80130012015c06d40098012002c8b4869701c2003c8b3856103f601e40018041028a1fb442293588083002c0068fbf002a4594026801300f600248b4869701c2003c8b3856103f619d40028003000239c418d8041210a021c8b88323065245648aa80ab2c6a1da40db858d11c608aa043c48323ee15dca2b86e1019a17f43018e230f322af40ab95fd2e02091c1bf4041801600248b4869701c207ec001804122b202743b480ab22e2021c94e884926b1021e002902d002a4594009808681570c6c005800d1f7e0004194915506060d7a04ec005205a03f400a91650026002c0068fbf001245a434b80e1001e459c2b081fb0006163445a88b9116e4a7446f884b30b2052ca27822b045e17a41d4916b036e1134a1e95632c6a458c2bb8d710dae45c4abd87c70e710106002902d002a45940098009001645a434b80e1001e459c2b081fb00f225048b880410b1a22d494e8087b0b217a45eb40418016359a00ac013001600347df800922d21a5c007916700060f2c06d40138012002c8b4869701c2003c8b38561000a40b400184e90026459401f847f0a5e0f2c2c48f21116a142c44f988322d5004e274800b001a3efc00491690d2e07ec007916700f2001481680010a0614148b58f2100ae005411d81b72875002e00985070082004c00791670016459423f8005205a00242b0809d1f7e003c8b38561000239c4043858f0292207a04ec47f0a66587c04dc8650a35021e9cb848d003e00a49c8854b0f8a0754cb6945d01390106020800f22ce002c8b2847f0012001481690c3286e20ec4568e690a66125c7df8f6701b50106002902d0016459401f80030082430c07f81b90136049a020c0010226002c8b2800f22ce00148168003010e0844ba2908501fa05b47df80b300b214b4020800f22ce002c8b2847f001215840fd80791016229c28d40878082002c8b2800f22ce00242b081fb00f2000c04380ab1f7e02cc05b8f2100ae0a0c95340b7815602da059c0d901b502ae020800b22ca003c8b380090ac207ec03c8005205a034c0df853301f60542043c07d001600140558cc3010d02ae00591651e4241dc05940878016459400791670006021c2ca95a91f7e14cc53d40878016003c00085a30ce656a42aa4013801e459c03c800b22ca00242b081fb008245ac0438f210a1245ac002902d001e459c004800b22ca02ac86180790ac207ec02080871e4211fc00080130252398446c8149914e3a5c28d41298cea003c73885e9296e15a49cb84e5091a5a04b3c40ab81fe06e47b4809bac3a50da020c001013617a40208f210a126392020c31b0012010405584e9000a40b400085070ad245ac8b7944f070a42140a480cc8157002c02e819f013617a400280010ad24e5c2d189ef0c89026e055800b22ca026c84281291e42066c0cf85fd20ee32f20cfcf2122ca0024001916b0d2a13cc538419b800a40b40059165007e002400184e900c61fe4469850722d61a54a6341298a12026c842812922b2066c8aa83291d0e45c20cdc09b210a04a48ac831b00fe3a1c8b8832f22c6085c9a0412980020c8418e832322c645548b8807f26d5026e0079167000a40b4c2c80411e4213b47df85092b51010690f87f90156002c165916480170024002902d0006002c04d84e90252421407e804130b2207c93e819b01564b148b584691e4200cc09385c30f76192a0cdc009025242140208005205a03f404d84e9001e459c2b081fb00f2000c94d92e901b245644cc8f208253026c2348f2122de038e27e916b016317f4c67409b8162430c03e809b0422077c059c00f22ce0024002902d0006000402b803301b2018c3f982d106364c7a04dc005205a000c84284691e4200cc06c80630fe6207404d40b1800a40b47b381de81376164020c5e9319d00560198ff725824da2005c005205a06dc0df94151f7d00260079167000a40b48b6809b22d600242ad91690016005479080331fee1fcc40e804122ca1404a098483210a02c4c2c4041a2da026c00791670012156c8b4856322e2002c8b58005205a005479080331fee1fe442587f5113a1fcc42e80b30ab200042e3847f093e14b429985191f7e3d9c03d90c3042a2bdc066829322aa14748ac81b7297614dc8854015a2da026c00791670012156c8b4800b22d60014816850908d245942e380130c0a4e5c3de95c522de38bc69b4013800a40b48b585c7001e459c001908501fa56a40b68fbe801745ac8398f2108d20e548b24009813645ac00590731e42002400681291f7d002604d916b001641cc7908009013645ac1ca800b801645c400a916303f2026c8b5916d001e459c03c8005205a00040098f21006603647fb81d90fea1fe419083270ffe212c8ac8af7034a0fbc10a8fbf0d3a430c18191690372205c98691648027002c8b8801522c6026c8b5916d001e459c002902d0002038c009804106420c9c8ac8af7244e085488590c301fe06e40cd846922de4594360847f1ed2128c450881a83370014816916d001645c4000801522c6038c0098041064e2bdc10a90c3037203fc0fc809b22d645a40068e6d033e3efa009c09b22d645b40079167000a))) (q (ReplayFast.packedGroup 6 0x10fc6708143178e3e041488c3f151208d4bf8822121d902763dc8d771b0a14b417589df0f760f6c544809d1b0638843548d8f325a1ca43a8809f187e64acb1b81472fe24224670834b210650a497b908b0a623e2204fca891b0a14b4175978119c22f841a58259302618a458c813d046a021408e955132f60d8c008409da48a140cac3409398861bb2035ca891aee30fc0a3844f211e628c8bb405780ae1f740354087944a096451b406b80ae29342068bcd00d62674138913880d72d8c02bc35b10de09c45ae8bcd2fd1012e5e68d051b9a2e5c6528c6517f5004e785816f21b900366ff8b5c800f001c0068cad00021ee426c8e2f2e4a1b640258013002a1e746e982a71e8e015c58a93cd28523d5c5c0851480af091c6b49218800f003461e80150026374c003870d101a53ca003c05702b600340098dd3195a3d1426c8015009635d4000805b187a1e74274918f00ee0c9403587691eae2c5c88d8745066a4f14a69859725be43fc82491bb1fc253bc0bd81bf145e001c894915f1db22c52035c057002a1e740358603243101ae025800d187a136400a806b04d6358c903406b801a004c032c35b1ba5015e006804b1eae0f52025c00d195a00041d480130bd201f403f807100f602041c28fe11e8a463c8dc90d701a20c946e980570096426c8e081fd02022b8202bc013001a32b4000807f070a463c1928f4500f63f84068807d21ae02048dc996900b61ee42f48dd3009635f415285fd0c0a253c8de91bf0c5e299a025ccad01020e148dc807b1fc265a406280c3018202e426c87b9079a50a44a891bb0a6226bc3f089dc801b136400a965d24ca030c1218b150d9e0054b2e8013195a49940618d7504865ebc93395252a3e1ee42f484e9305a358c0ac804b009e09aca1a805700ca38bcb9286f3001a302c55c8ba10242004481b82ef207901966568fe11e8a46b48c9918f23824124ab78a21036e4b9c48687fd0306235c8de92ff0d0246fa02bd7af0eed005600a87b92d41005602b86d10d62583400987b90286311400a40638286100a02bc7b91ba10106bd494d0806727647bd8031806200cc7b182ab22a500ce15c82ad1e3500c68d28f3f056644b200ac40d052d004e00985050da9004e009804500ce02e4a3085050d9d004e28280b5002a30f49e6802909b201143dc882100ce02fc07880690a5620840528cad2e4a004c76182811875005628585bd0052008401380b509b201143dc8509002a0564bda8f2b07b24f34005840d0286489ca7540158a121ee491384090efa0e7a006c6f31b3900267d39102800b030410a8fd90059000e05e833732a1000600490e7002a14b40009165001a14048b4800f22ce14c47df93310906013400180131e4213a4002902d0066037403187f524fa06dc98b90c301fe049c2e19905099d005600180131e4200342748005205a00cc00091650a0245a406e80630ff622ec00791670ab645bc00a916b0012439c2c4858b0d2645b410780a88003003427480131e42002487380031ce200043fa806480030014816801522d6171c00180131e42003c8b3847f001a00cc274916f0566442c00490e70002227493e849f0a5a14cc7df8537036e072c07b937e802b003427480131e42003c8b380030a0e140c8b4916f22ca03745ec852f08fe027a006c0131e4200548b29077001a015c8b6400d801a00548b280131e42001481680030bf217fc8b585e300d5003600490e7000a000402084df091a00c48b4808700ae45b41078093001a08ca043c01522ca004c83b8f2080af004c790800921ce000c738805700cb51ec7df92af029d015e00791670ac2015c00a916508fe06243f94057806245a40008e968063003c8b3801522ca004c79080030061010600a916500263c840079167000615a48b4803197b2396c3f94015890600542f484df0aea515cab1800921ce003c73880ed00625fec7628c110ccd00c62ba916d002617a4c6791690ab21b5c84280410062374a020c20500263c8406e917100ae003c8b38079000a40b400191552af63f5c19487f72b6e202cbe888df114e1cec2c0851e806315d48b69085040a004c79080dd22e203240658057001e459c03c8005205a000c01887f30fee2074418906d043a458c1d4815308ca164c86140318aea45b4842820500263c8406e86d7000a40b401980570012439c007916700f2000cbe8803122c60cbc52387690b025b94a4582eb2c863efa018c0c901964fa490083010606565c6b996fb1ae100560098f210012439c0079167000a40b4000916f002a45a42b498cf006242149c98fbf01a2010427e916b012644848b6852d0ac208142c7857d103e430c41995ba8083001481680fd22de0e140098f21000651ec3f9881d029a6504102916322da4eec6e94031a3f245bc1c280131e420024873820b282602c407187bd006201041498dd28083458c8b691710dd21f4c3e486b3077602946ae40318ad245bc1c28013001204348734015a2de001481680131e4200cc00490e7001e459c001855b01ba13ec0318cbd0ff622ec00a90850416504c2fe82b722da1a4c8b540158006004c790916f09f60014816803301ba018c3f9881d0fee15ec1c2800921ce0004bf592ed040a430c8b68575024a1062009c17f00ca45ac0189169001e459c002902d22ca00fc27585c72b79) (q (ReplayFast.packedGroup 6 0x3ec41538eb882a340a487190bf1f7650dc9ae961e829b0534093853f0cd604940488149110a196c291811b002e053c5ad931518dd053608d81250122005c093853f001e19ac0a48885029e05340749214829b046c0928091002e4aa4335814908063cd2007c11b261e1df40928091024e19ac0a488850a4a196c096821b16b6195c063843729a20dec3ca811b002e053c987820f0a7e100c646800f029a054456490bb225e446489188391f650546631817f16a6545a0a6d0dd052a43ba093c11b024a024400b814f0cd60544093859d018e06c40a6933d0cc5053e335814e824f0494048811b002e19ac0a8859d21ee055c0b6823730f2005c0a4980d0846107c093828902b5049e3a69749014a2f342028b5d21ba44bc8988c69024d05b609280910cd6052408d93870f8a2eac5e68405014a2d7472e415782a243dc3359243301a055c3c884230f89021e50d808682af05442ce85950cd6052487b9243301a055c637816d02b505fe5c982251689056e1ec812902b649120b6c2851889056ebfd8eef2839055e335811b02a216640a481572e921c220abc149191a0fc4201913882a72d7489c4151824a024408d80170cd656aa048c66b0a4e25c47ba8dfd0e4636540d88747174e43dc048414f80322514266414d83625bbcc21414b8aa65ee4ac2412d8f821e4421a4129881a0f42092c66b024a149c096812882931e84af3412d884a196c3e287a1110904a608d81250a4e249c16e825304a2149403f866b0252195c096868b21ee1dd43e584310f821e62096c11b024a149c33585250252195c49382510a4605243be93030296136409693b48297094c128801d023648dc335814b265e1a4407495952bf2155a0a5c6872901052608d81250a4e19ac29281290cae249c16e825100fe43dc096cfd30f825462094c53d110a1e3caf341258cd6046c092974d0f8a10943319363287e16fc2ba84df0b3256aa092c66b0f1e610c32f812502525882092c78f0cd6197cc218125025316542ce932f15ee1dda092c78f2b22046c33593152b09046e335843b024a046cc24969b11261f14805808d02520c64188809705a62bdc87b87788253046c335843b0f8a5a6c449900b309204949c3812905a60c1c8114129811a1e4421d900b062a57cc04b93b90ef216547c996a0824f34946ea82251681046e092843b0cd6196c29181270f8a10ec3c8808d1fa6572c21a94c9012e167408d4127824a1494291865b010210ec013801b06fa10cc7e9843529924cac04b83190cd65a6c4499662824b19ac23781250cd610ecb64865e824b19ec4498884823710ec18a83190aae0b5cc484113ad0e12fc4b0812c821b032405f80cb018a48541b04101ab5207c2069c0d301aa43d207ec049020e073c09c40fb8d5650f436740ed81da28b207bc6cf091e5152076c7e71469038e72b92db256e1df2070c7e70139036e41795a505663eb2058c0530996190445540ab8872203c6fc409dad4a01ac0588ce12a56036c6c180b31b0202ac5c284d12d4a01ac67089df188a49146ef809d325a19149a4874f267e4cac07040b38166097435f8d310e0633843f28d871bbe02ac5c296a500d649143228d3113be2dfcc9e933f098e1d2c99580e32291027eac3960d00a64e2a035c9df15aa361c06880ed1b02338461f80ab170a360c04f888110ea0f74035409f9b0603b46c08ad51b0e338461f80ab170a03dc035cbe1013e095c03540f781562e146c1949b191e1bc41f2836704ba5de407b90b51b0a111c6c58fef28a103b6076825700d6036e56a80db1b0d03de6c197f11ef103b656a8d87187e33841f2960d2fe264ac00084032d4a02ac5c292450daa33848e68a8924ea2c6411a82211da243b206dcce113be310c06d40e399c2038c4ef80d12a55038e05980e3151233846c18d3110e21bdc0308f3d1e5a0d441218c451b0d038e03580b31bbe21c4670827b1b0603865448d3100c21bdcb5280ab170a277c9228f3d0c8a0d446c3877d327a2dfc492847915c5036e3ed8d8a81675a9456a80b280d7338461f83e52cba5fc40008d8301562e14201826904ce360437880db00d6361c1a894670dd501aeb52809d0f7201ac6c540db9b0636043788a891a6201b40308f2c81a3310c6ef40b38166361a05bc20d258d02ae6708de52a5602ac61f80b7191e0dac4ef8981188664b46c28d830e521aa45e840b7ad4a1f946c380ab187e0bac4ef834b016e3794921898118860a4400b97f122c22c6492390ed04422a2205bc7e51b0e37944ef809d188634c437b8d82816702746ef40abaa5602ac6c287db1302362a055d6a5015632b463280b1af022f82055d52b0e160bac3148c8f2d4a0d2c6ef8b191512088411a89df013a105c22d87d10f9e34c45f0813d08b2516c030811d2aa203bc766409d93be02746218d82814349fc44491da813b26040508d812e564f646c78d5f13be64b43a8809d170a2c5c7ca80a98b2e0e22050c6d715121ee46bb87bb19c20284bc08c3f2c6e1bb437897f130c502865f080a12ada323a050c6bf0dae2a243dc879b13be490cba486f12d66116c59b84590f9e04f411a8c270b2e516c51c8f28813f1a94378809f191e10fc6708ddf0fca5a946c38f81187e0f9422484b70e521f3c7fc835506760c4204fc7a1013e352c946409f8de21b5c6ef8b1906de) (ReplayFast.packedGroup 6 0x321c3dc8c9724b202745288611028e5ba464f992b05021bc484781f32302058c49b8b4e826707d45db8305194a13a463b81fb16ca096c099882312c606e20fdc1f511262eda0fcc963104507d660a8305194a5e541ef81f9190e1c0c0fa41f98f72496464b809d2dea29420facc15324632840f9c981167d07864798881182a077c64f87b105021b743948c77182a327c14083e50fb6329c3e784470766658c5288147192d077e38580a5194a1a9c04e92450c1206e48a58c870f72325a0edcc7729da07663a08fab1e861dda0e7cc7703971f8465241c7a9da31da0dfd18d16c906e63dd86bf09d229443cd809d0c4e06e4922809d093629440df80610e063c6493a9148837f027424d8609195a29440df8bb72f2a1e2a0dfc09d0936182452889a100c21c0c12d8b65037e39f4248811908ee32820dfcd3308ce470c93a8f4c8373321c64e809d093632b4528825710e250645db838f00c21c0ca708f54835f4914b06958704ae140c241818d12c606ba0c6cf372c1900be64b978118ee2edc52881b92c1a00bc12b81b124b2063468e41b9af022edc63b8a51248a325c4d0832b24b206c412b82590da21b545b286b12afe143462287750efa0d5c58d82bb28b506c61f9809c834b027412b87b9248a1eec643860914a221c465681b108022edc0908b3d092a125cac381a5191506c63dc8c8714a201844388257182a06bc64f965d2c2d06be60a8cad14a24914304809d13421aacac3809f029e125425785f51c462edc09083ad2bfd06965288061193e1bdc0d28401182a5974b1441a594a202745db81211db604f40278ea730464dda07bc4b51d56166407b418da4b260c40c6912b1ea506361349749306209a413589a12f6a491464287250319063e3138a5082731f6c6534133982a327c35286f70266239c7cc95390d8e322c5b2849b060a10fc0358d2d194904ce1f286f70502215c15f806114a104163f289ea81071034b4940138c825a840d280130c82050cb4a808304ae61a412e8c78810719040a1840d0c82067cb2b8235195a050cb4a89450c76182486e8b8b01061f9c597811d0716403c43d922502721fbc082818f037211841ea8c4324c9020e320819f2cae08d465690dd1716050cb4a86690b66251431d8d0519f22c2408e8de90716403c616887b0bba04e4230884321f206bc2cb81c721f6020c29a949f2d81004e32081430b6625140d2863b0f3e35b422a9925026641ac0d88cad0026118453998d50b2e103488c81bf039661f430e8a108397521402587e719020b245bd41bf8b6641ac33497fb1d821994b23947f10aa5c24c5540138c8216cc0cf879f2eca004a0dcd2770fce55846d540138286101c656827120f6004c05e8e9929a244bc1d58d970ca5004e11c8067002506c6c9289451ada19040a18b5c834b19046e8419f99561904657419d825e04dc8ff9868833751d40d040fdab1216cca3f80fd3151062656688f12c01060e2d9848682ff008c00c997d04dd05b65ee877682a325ec4ad414fafe61b420a6c29b1d75052e7dd8fc105323b1a0a4d6cd0ee9049e08d925f27e9046e9fa91f901ff1abc36940c5818603143b3404799826202017d8032abd003e08d866b0292003c4b4827128861e74b4d82df32ee011c2378885215e197c01784230b7209fcb739562808f19ac007811b12d2011c07f877d2566154a07fc00f023619ac0a4896904e25a6c023802f00a609bc01192fb0b2a167407f87d7024b516cc9640ff84e21e7490c85b90cb21c646c9402f805e5102023c66b001e046c0a4896904e25a6c16f80810a46196c32b82711e3e02446c9804708b61f2c0448774808f5c74981800b008d02461228926805f11c42aa400f801e0b7c00780ff001e00bc3358149215e1b4436a8793012250fc70a877481234c64b30402f8cd6003c79893132c1a052408d802f0122049425f81270296509421e812dadf21032093c00f012204942618b6b0cd63df43ce960d0292046c29188850cb6195c981837508b61f3cb328e9a824b003c3358f7d2d3658340a4811b28821b4c53585570a46221432d8459024a02f4bdc82e313d1049663780cd2cc25a0c5ad4091805e003c36a83750cd6003cb4d8e15095e130c048983b287e10940d996f700590246335800f2d36385425784c3024a16742ca811b0f2616e432c845904aa602c048846105c5049623796bb0cc6197c01684252b9d00be335800f2c1a0524a92802f012203fe0d9807d28c9024600793132c1a046c335866316b6116c10d845719aa052a017d5250f3a221432d865716b6115cc71400f8cd6052408d81250122005c0a781270a46221432d8657025a003c01780ff06ea2d6c637845731c6167420e877481ff04b44428657211a1df43bb859d068100be335814902360fc401740cf968e2e7412c8c04805f19ac0928091024e0524442865b025a195c291811b002e053c017837516b6116c637859d0eea501c981402f801e19ac0928091024e0524442865b0236005c0a7802f0b3243dc04484370f2a323420191390f7635e43844089a632011e9dd8776805f0534007866b024a02440938149110a149432d811b002e053c207852d0aae1dd498c8e9b005e0144023860d242a356c067815101fe02240add01d054e3b3a07fd0b9054e3bc2044c0ff033a20dc401808902af))))) (q (q (q (ReplayFast.packedGroup 6 0x8eec9e933f08c2033211bca4b04671f9c017422f8d4a276c12e86f12ab5062652e8a4507ca0a04552894b15421f6c555822f14465d4c14086d70dda0004201843f0de21aa40ef872903125dbc39a88f311f20d143b988fd10b60b048bf83cb0e1d077e3e787cd2346077a117c6f10696096c15e422d8b2e5cac1c4422b8fb628f2114c123043f09741c58adf0f0a21ea10ec43f04d23e02108c7e30139083612e984c841751f4c61992881c7561c28180e284136494a69981f0da5081e12b81a081eb110c07a4205ab362302101c00f2f59080652796c082eb04240ba41ff8f3a32fa0d1c79f034507f62218ffa83f70efc1ff41c1823a07020fcc6ab0f3a13440a784dd1969063620089630275038e0719587031a12c404f41f5affa1dda023c04728a5077e98c869a83b75a6c77b831483970bfc3bb87810ef905b62338d71087639447e7816c837f5e3462e40d58c4a0272051cbc329ba028c06a40e3ac1a4a9479b40a39786028c4c286d701c606fc37986f70de22fe45ea8bf309a231143ed8bfd2e56073a07bc7b901ed06fe07197490dea2fea071caf31786028cb4a80e31a56072c5ea925901da38dc11a81be83975a5405180e31a561b5c0ed8bef03962fcc0fa81df013907d65e985ec83bf13a43378da68397076c27496950146038c6958c0117f21b5c5e1898503964a946a196f91c6e398a0edc0e318022fe4051898516fe072a071cc0117f22604b4a80e32e91072eba4969481c730045fc80a30dae2f0c4c281cb325a1344071874f1f1a03b40e78bd5269201847818c851c6d073e2308b17057602a20e5cbc90d522f6cb4a8bf303960274361849d11da23140e78bd50f7249145f786092461073e04e80a309d22ed45f783092eb603b4518958f15ad072eb4a8c0117f21b5c051992524b20ebc3348da6837f027409e8a3f203506f6231932a8147028c6008bf881472f0c05189811c3d028e5e194dd014603565fa898518862bca051c0d517e62bccb4b8bfb037a06fc00b80a317aa1bdc0e58963013a04f40769349147e63220e5c6d719cd028e5a58bdb15ae0214b4b8bfb24b203b404e813d147e00440518d271b1906feb4b8bfb130a64b43948bc90d521b5c5a5879b005e09e4164871111fe240447481bf17de1ebc0e58bd524b202742d7891106ca384a0e5c7af15b506fe3dc8bd501da4d2437b80611e6506f6b4b8bfb130a64b43a786d7254a4f6427040d581aa2f6c0de802f002e2b5c5e486a916962f0c37889aa837b2f240de8b4a81ab035457941bda8d62f0a06ad69701aa2fea081c4ab2b0d03564c28c4301aa1ee47b740d58cd6261462180d517aa1664253945481ab13a4690403f84be1a9c1b482c9259637bc081887910e600fc0f48901110e59cc17b87110e2a4e7406a81bd0a660cbc2b181ff255906e61648cad259e354464c88728363260cc8c9800835f3ca41e29010831f425479e8169208504ce9528d4280d756a403792d9170d00be63b94ed039e01ac017818f176e01343dc81d9035e496464b8ca1193a294404e813304ba04842d786db191501ae0268c9f039e1ee4017818f176e073c0358a50805f31dc0e3818f176e01340dc87e1194a1ee464b802f14a206c412e8c9c8373013492c81ca834b4ecca3a840d2155063e63b804d195a063c60a81a5193a1f8465281c70f7204cc64b8c8b0f6606e464f924503b249643048ca114a20274b5881df0d4e051c24e85af118622f4475887f11921b242f7829b0cea0eccacb8d328373071c0998c8b009a1ee464b86d70d4a1bc40dc809d2296184452841a5839e06fc0d28b650696063c60a804d134206bc3dc8c9f192e1bcc1408ca3325629440a387b916365c0cc9680e32e56420c3a89069261e25d47328475210d06fe0c78c15009a26843f087e5163632946518c430f721bb4b8189a6834b0134134843f239a13448c194531e620ba20c7d7810395013665681cf03b606fc0268c9f2c1a0694b7c404d990e1bdc36b81c7009a29440df81db190e01841959349034a3c62026c1c704ae07e45db818f03ea06fc0ed982308866074a2986d52fce0134c0c41f9831e095c0df89a129ad063e12b8af5031e31dc0ed809d190e07e424a8a51023e0184a7d882e831f076c04e818f190d07e636a81be83eb09645b241db839e071c0df8963306200bc0c681b8837f073c63b9521190e32740ed8bb7037e32b463b8c9f0d4a1bbc12e8a5100c207845b28d2b15ea53ec08e8adf0936582404e882912c6065430d8c9683c309741a587f12c6106fe9478ca5190e3274645849903b62edc0f08c77195a1c0c12e86cb11de216c43e838b14a2018409082c3013a0d2c33881be83e70484ad241e183b62bd46438c9d191612645db8cad0e06097436588ef10fa0e2c08e8a5083b7321c64e870318ee29441fd8061039e07cc60a81f9013a126c31381c70266322c57581e110ae228c65084ff03b615ec64f828103122ddc16041f3995a31dc643840103e652c4528823529f6018477d887103e907ce2008c87193a1c0c656809d093607cc8da41f5ab263e7a0f9c40106da1e8475694e1074501ae60a83df05021ec436b9795192e051c1dc88812bda01ac0dcca51193e04e464e89630de2496464b8c151796321a09cd25912c6339a099cc77134204cc6218138826730541828ca50266) (q (ReplayFast.packedGroup 6 0x3ee47ee89d88113010c1618055028634ec200893701125d5416681ed1f720b3c1cd83970286100402a87a11e520e146da835b1bd64acc74587c50ca20b4416482850de23712168c26707361cfc60942cf8286100494c86ed309649aa166c055008600bc0a182c31a760224baa839b080224dc72b8df3269a08e405e8e9924d6300c2248c5b18aa0d4437e818e83db34ec044812b872e2cd2044cd3b025602240f68821056e0b340a18d3b080204ac376808903da0adc02182cb031a0154c3542cd8882571a165c0552ca237b419b87ce83db050c20086ed008601544ec8df306b638346f69677087e1f3cb5687571d2a571cc354089828634ec200812b0dda0b0c02180890276564c16589d8811334ec1c8814302561e84044412b8586050c69d840100863ee469d814308020e9cc8882c303be0274021802f0c12015416682fd0f7204ac71286e3058e22f443f87e518b649fc6d4412b8586050c69d8043059a0bf43dc8401074e0e441cc893700aa1e8416889d909ae257c09581311d6637cc6f580032f123a2c74a86590c9a07b2166c14308020e9c1c882c30f4213a409d82cb13b20e742dc991e8597050c20080551bd617e474540438286010c3dd42c98de61bf46dc422d951a09a4649404382861e841b780430112105c1b7822d02750ac61a8834b1729010e20b820b05621e4c02182c90469010e158879300860b2600b8a55138d010e15887930592050c161841705966444bb3836f087201543d0804306b6594416692692e323b4c027828b0bea0b42166c7931e0e5fd460983a680871e4c0a1841705965d9c88987a100860e9c935848d0dd217d4a2b95af0a1636d2021d7191da6013c0218e2685630b240a1841732223c1cbb3836f00aa1e843cc94d11a760b343dc9703059e0e6c759823505a24b340c6892305622c041a88ae9164a1bf4bbb42d1846a6444b3b892305622c045748b250dfa051c8408a05211d0b3e0a184170f420dbc69d82cd0f725c0c7838055074e0b3c1ad8267223a5e22167c41702860b0cc8887a106de34ec16687b92e065d9ca68850b1b6a5c3411a42cd8586105c3d0836f0f322c0c09d42cb9e0e0dbc21c87a10c7a190409d965e859364441b782c30c1201540a187a10f761aacc898799002e16b48e984470592077c04e42c987f61f945ca8b2d12460d2c08f889908f50b0e922814285831f946e242bf8fce345215ec7e719d10ade72b934c854b01545ff429380aa3d92142cdb9164e3cec62a422d8f4203e63468d3880ab03e4b938d3b00aa0e343d08143045a02263dc8e1280ab050c69d84010dda022402a4189b22e30c49ad408981f2062404487a10f8a0a142a597c8850b208469389d880ab1e8402a87c484630a9415f418d831a08c487282ad21d908c614d829521e9063686d90d90542438a02ac0f9028626040c480891a7649140ef822d052610043dc97032e561bb411a818d0cd60b041d28373050a01543be92f930124c3c732967720a22c1415e8f29056d01560a18d3b08021ee4b8192450112503428680550462009470089d88583050c1168d3b0f721e841c88e128527050c3dc87a106de384a116c22d06de0a4a116c1431a761004922822d296a3a2a116c1431a76100437680f9011202ec987806f13b1077e20092590c7a04ea07cc143130249140c480891a7610043d0843f10ce4a440ef874f0ea208b4995911301f20c5c3d389130ba2356207cc143087e02249488c4310ce2604922818d03121e8407c85db009235648ab86bd2e3103e60c4814310ce02244c08d3b087e4a44200818d1886077c3a8822d104249143a7932b222624dc72b8e010e52024c3da83a506ca59dc16082c31fe652a407c8bf10d1e3a8c54a8b010f5e18243528013057634bc2e29334858752a43788b0085833ca458086f11f9908b621f877d06320c449c69654831b0624044818d087e4a44c969787031a10fc0449291325a1d3c43386d10d621b54a29818906ae4cac2a691130f4d06360a18d3b248a022436a84010da21ac43ca818928a6249c0c69809261e08b4b3a8e8a857f27ec50e822514450a962568977157d08b621c8035086a407c7ac418d81121b543be960d23f106260a184412eb5022669d838f01120a4a07cc1891545022669d839b01125e4c07c40b180a61e841c78489031a491428680b104d20994366877d30122bba0c6c053031a1322044c235011201ec1164089811201f4116c2a501f3050c3dc8d3b071e1e846218e1281130afc07c91130286490c78390f71a760e5cb2d838f080210d4916822d02761e844c08dfb011265e207ccd3b072e0e3cb2d91130286490c2008f07086a48b4116813b327a537c43880f91302593a116c9810b2e08b4b4242bf9a760e3c0a184010f420a9492287b91c26141c3a4925d2fda3fe215ecb010de22ca215dd02f14b10ade5058a0f141a28244ff8a06854b34ec1c78293828634ec200813b327a1e849fe84e1248a17e4acb4285abee2b943e8428386aa1d443bb426f8c62317212ac25507025ad212acc2304aa190431f809d148a0fcc6264255986618245228cad04aa18f4a0c809c84ab32b4619864504aa317c1378c3909323d0422a802e84df53940179795259655dc43c8c5911d65e74b998c5684ab1f6c611424da54a2302123c023003209ba11ecacb0a55) (ReplayFast.packedGroup 6 0x110cbad43038fce265a180d6af13ed0bf64de82f78fb627da179d4732cf50bbe1f0895485d302848de426f860a1ed43f0826f05d21f7cb5096a51ba22594aa08c430c1d0ba61f482e783ee649447a426f84de1f84caf426f8f6a09bcb5042e386de0cfa137c0a50f6a0f3a101c8f503ef1ed4b5087df01671ed46e880430146097c3da978f01660294a93826f06ce1f841fe40b38086028c12f87b52f1e02cc3f096bd03ee2fa48568447005e4b2c1b488731e5e221c67f8421082907de4dd89bd0086028c17580171a0200bc353803f037102ce17586bf0f6a06dc6568e2f0fc21f7cb51804301462e4c13887f1011e247c06b860900ae080c68080a10d4e0fe408c81232c0e02ca06bce2f195a1edc3c1877f2ab5026e0908aaa81130224051408b81ae14c404d808a80b3470484d8fe1232643fc8da915f237601640fb832330350b7e7748db285bb010c5d642d5932a06a44c340df979a1014b928ec317be06a461d40d981b2037c79e42d18cd20c24aae42cf9476403a0acc15906f2009c04192ea859b595c50b42cb96021bf449142c981464b2c94742c7af4e06d215ed537188664f415e934f09c21abc36742c38fce028a15ec7b900860a96206800682af04f41c28935209105360a686f10de62aba0a6caad0dfa2ad20a5c14b02ae0acc0a6429398ce59a40184285853662ca13dcf41046d09ce3cd8e1283e304f441092e503e109b609e94d323d2510a116c0bd260108761118c068417097424e838710f221ec4758fe2838f598c75341a985020f7c00041a78036007c29594cc831b1f6405141438fb20272098cc4f09bd04aea7e95d6820f010c13840a181421ed45418609293a12e40d38609293a521c0958a99020e125408c86151c5e551465688ef10fa1f545b4804325de28cc0d592cf098104ae30487b50142528454140a18f6a2482044d2cf005d019e4a88c0880ab516c06697ed0f9d010e02a81430086362404487b92e0604ac0e382a504da019c37680a1043a47340988227050a59da098cd0d19ee30ac68a86f1132102866c480670dda0a9402a81c702560b0c69d83db00860d6c4ec818d221249d411386d50351019e13682a500aa071c09582c3028634ec04487b903be0f6c6c480430c120e9c1058131322657040f686ab00ce276413d80a1058e22f43f3887f19ee30ac1168c7e81432e346238ce91af636640508c9084db01540e3812b02860b0c69d81df1b1208d414989232cee09b40c6413180aa050c1618d3b03be071c6c4812b074e082c04487b9008618240988017057a09cc3398ac71d660b1c46188bd1202221cc1287e71b8630ac5bc8c7f06d606c2139c017059104c61d381310416050c02a82731a563acc4e382bd05932f9c3f38cd91a1a30ac68d8c4918fd0ade893915d05363ad2158c3371bb50a4e37683a71da60a2cc77984a850b04ac6c4882104da0c4cc61818c80cf49d4b94806684db015416597672ca108760958d8900aa395c9a68df30472276407398c3062506364ec82b7031904ae16180890a1604aa0d4cd151a1a30acb338b788257010c09581a90526050c69d823504ce0984044838f0f721e8470984d5059e0e6c6c4970300aa3ca41c2802d1826447437087cf1bda36d20d4cd3b071e0e6c0a18d8901121ee4b81812b04c21e8470984d504ce5e4c0d4802c8257050c69d8d8901121ee402a835b059e0e6cb81812b046a36d449c8ae2825704ac69d41c78fc6010a0c8ce57256d02266c48d3b02760b0c0c8836f011106460c88d891a7604ec16180550f4217e42fa8fb90fa237b4c8f89d88323362469d813b05860e3c044c7a129c5010e0a1978102860644376808900860b0c02a8d0319fa29746118cff05920fac140800103be02740e382fd0f7233bcb819862838f018424d97388323022402182c30c1201540a187a13222340c67e86fd043a34ec0ef947d013a3404353819104ae0e3c7fe88e511da23140e38cef0c7e0bf4a70887100c2174a0e3c0551a061bf461181430f6616bc8a5956b0fd2334457f836b29ca071a0c8c14328fa340461183eb00aa340c67e86fd074e04641cc83911cf211dc17e87b919de051c2d7908f21025dfc14c8829032108760a187bb0286308c02a8d0319fa1bf430481df059e02741d3811907320e441058d0108ee0bf43dc8cef028e1ecc2d7977f119617c2044c043058618240a18d8914ba308c1f5821d0f761aacb3781df0eb60274044827b24d60a2cb9483a71cee3b4c16387b92b8222f4677802f10fe08b60a387b310b1022610e86ab02861eec6c4808905861e84116813b26922d5c1c789d8845b050c10e966f0eb20b0c3dc80fa843b3624044804300aa1bb46818c2319fe1bcc140822d22c20d345b8408980aa07b46c4808883db644c1ad408980860b0c02a86ed06b609a467f8d030daa514c93a8d010e563c8a021c0550286010c04481ed06b6383410e82691bda58343e794532d5907b60a197810112010c1618055028624dc0f686ed050a1eec11682b100ce27641cd89d72ea9019e02a9275279a1b541368dbf00cd0a163d08be5046907b60a182c3008624dc044802f0c1264443dd81df013a0a140f68fb91cae08e44ec80b9071e099413681fe850b050cb37875b00aa58acc8986ab0f7649ac1d382c7117a1f946e18887276e316a0f6c1430f76))) (q (ReplayFast.packedGroup 6 0x7045b840dd8142284a057c79d12d500fe917971f06fd00ee01d803e80cb00ec0a2405b80764a7a003c6ab000e1b3a01bc9cb195d001eb0685050956001c1c284bd2f6a5c7426c8e2f0d561e7428187bd015e09fc5214007807600dc65686ab0f3a1b5c1d484d50dce0004a00805b000e65a4a29897f029e3ea415191ed2f524bec8dd8f452f7e463c06e86570cba0c94ad891bf2556435a003c6ab05de32b400380371d5659f48dc811123761aac3ce86e728021ef4032920700f63f2c4ee4065851232b436b85051e8a13a401b86e700020ea414c9139097246f43de84d90d560194a4a89d5289a374c8c792df2b623f8442787f328f50a263de8cad000e00dc755967d237204448dd86e709b21354355879d2e5246d428a852f008a2774bda8a4282231aac4bf4037800e32b435586e91e2e0a24088897f006d044626a86ab0dd21e74cb4814f0dca010201bc4d51d5659f4ac385030a0a1aac374879d0f7a145425e8037008255fc057c1112f3605e4657403780fe42dc4fc4007800e02bc3558cad1d561e7426b84d50dce0b3c8dd8037014265a47ab8a42806f13a435f8cad237a140c28593cd236a3d14295803701ba46e43ee840a815f1aac0578cad0dd23c5c05a82cf05da46f4177c5030d9d0bb63ce860901421454cb484bd05d33d5c57742cf8a0e14048de93cd01410b365d1834d06a22df2163d78108b9062e656818b195e38bc17442c38886577c3c696ff0f99082e24e825d195a082c3c387890d9249241f640ad887602b4b4d42b58af259fa154c5b92e39096691a8d2284a33444be98cec849735c438c42258086119c89d80aa8413028c0218c5e83af010c92e87bb03ae0f0cba441d7a48a565c2fc81d681f31e6c07c971483d3353cacb41d7ab2e1d245d441d580865d220e8c0610e0613fc10688a2839b5cc47b841c589a247acc7583550eed070e268972b188a073a023c743008d070621d8dbb1dce0dd422d80431886549409441679d4e0e6c9c040e7a33e0a9c8ae40e5854e420a06cd02100f1034ec3d838a815f2fdc0d040a7844e027204ac043080501e637896b880ef04f411a82cd059d01d6392813c80e703640698fae80ab082492f403b80761f8402a40718c9e221202ac9bd0fbe00ee01d8071127a01cc08e897d00860152039c071137a01c405389b1127a00ec04a896f00f201d40398077038a20fc420882b03d202bc17d82a924b208744d440af80e202544b7807300ee0be2053c071127a00ec03c807500e6047c0e2883f105a55ac4db80a70f7226a2053c071007601d4039893d023e071441e888700ee20fc41689bd0c46172c3c4841b132e173c24b87e3135a003c4e2407180e202543f3897280e301cc03b834b00e202bc17c4071814e096401d822500e2028a057c03b10da210c03a80730385029e01d807500e601dc1a582f510da1f9c42181c30442252204ac0950602029c02182c312f9029e053807500e600ec07280af132e10ecc7989b128b2048cb63883e815f1f9c07380e5007601d403989bd02ce21ec42180af0389059e0578b1c81cf039401d809513ee01cc17740e5812a0c0405380790f360394017898d087602b4a2e40e5814e0c0c03c879b0876517405687e7131102b67c386512d6500ee01d896700761f9c4ae40a7812a00ec05380ad0fce259a056c095015a27dc02180a3015e32b417940af8086028c08e8948815b02543f380a7807601d44de895d139a010c4be967b111e210c0e0893c812b1f6c3e38054807700ec03cc9c90fce27ca038c04305ed00eebae803a80ab5abc4de403b80765abc17e403b860e1e6c0db80a7015e02b4038807500ee1f1c02180791596059c02a87d10f9a614420880e51f2e434404a8e990bb20ad485880e71cf6092ca8690cf0b661a5c33f809d014626344f288e12ea200ea073cf9700ea01dc3a1945f0bee433c8638697137a25cc1a789ec812b118c04a40e58e3609e204ac071019a32b403a80771f2e432407280e907863bca02ac16700f20c1c3cd807500ee07347cb80550f9e025412581d12162039ca0182ec83a301dc03a90cb0f9e3e5c0e8875107a5074603a807706b6431c239896f069a271204ac07700ea432c7cb8be90e2e4abc2fb90b1218e11cc18d40558d0a01d403b8167060e01e40e68f9703a2092c86787cb21a6086c565879b00e219b40ea9897012a03349578055066a42c4863876f0d4227b20eac6570f3601d403b879903aa32b41de90c883ab3b2437498b483a301e418381cd0f961a1439086b3316907363cd82790e361f3c32b98d082cf01e4183879b02ce09e438d87cd0f9e1964c68416780f2075c183865b00861e6c03980770fa21f34c2882130e52119432e8cad1f8658e41de8f8b0f321a8c38b95df03a207340088fa502ce24cc11b894d302603b203cc3070f3609440ea82c7060e01d403c8077219a09e419d8e4100f201d403b90cd060e0b1c91c8245217a094c8f090c504f209443a185f7062d0c6e4e287e313790b1e183825100ea01e403b87cf058e43348f08279067a48ec8628be9048a17dc85e8317852a4352163c30704a2075e3cd81d583aa075a128c79b00f201cc03b8fc71f3a09e412887d10f9e196491d963284a301cc03c80771f8e09e47ce879b24726344109802704a21964163990f1c250c56b9d83c8860f) (q (ReplayFast.packedGroup 6 0x2ac438e800701062ac405c812d0d120a0c3ca86cf0222018c15e82d10d1e2dd401f412d8d121e543688e1104323d5c99581db0ef9044604180b9188664b400584d10f2a0a0c14680071562053c368879d02221c7403180a92f6a22bcc18812c81531e54052840306fe075465781091f6a05e2031c4d10506310c1468689039e075458b80a9014a018c084820f006d02e63ca8083191a001c55886cf0da213443ce82eb00fa008405c838506fe0af44a28c8531da05d40ab89351c2e04441de83bf1fea4014819903b209e3ca412040838f2a053c3678797000e1344041807d00420094040899306fe0b44a1f84c90f720a92041c795029e1b3c3ce80831a92056470b81110266100c2068f572f6a60c4b7c41338f2a1eec7da818a82231e547574083ad421e540a786cf0f721eec20197b5196213740fa83572f660442003c4d10f3a10ec0df8007010605b40fc879506fa1b3c0a78133162e13149c541f9800e10ec7e9816d0f3a13440df808303f207ec2b5932b1ca21dda0fdc4d108761e740df8007010605b40fc8fd303f615e43ba41fb887617920b6c79d09a210ec0df8007010635240b68fd3301648520b6c007037e1e74268843b01061e541ba837d0da21b3c052824b080662441518ac130621eec03b408380fe006401280c32bd2020c4c94159841e0ad4c058774822b3524bd99302800f13443ce8007022a520c1ba8ccb0d5e1aac0b682a302b2072e3dc8f5282db001c08a801529061e74268837505da332a0a2c6af2fad045600381152c1a005416786d0822b001c0df8115204a07e40e582d302da00a40a2416da04a09ac0df843b2e0205b456941cb800e06fc08a902503f2072c003902503f209ac0df843b09a21e74236808306fa05161268b1703e90456135843b09a21e741aa82ff08da1e543678483010711b43ca8cb51e122b4a003c0830d9e07ec00396e703f6339a003c43b09a2001c14783751ac9001e0a786cf0876134400398ef3186120c56940078da2053c36784d10f3a32b4a418375000e5c746628a871c9e0454c11832d253205120fdc0830d9e07ec17782f389ae50f492241fb81061b3c25581bf03f60bcc6b884e685e7020c0a7888509a2520c58b81b31ffd0bbe0df96a083f71b3c255814f08761e74b829707162e5c0408a87988107020c3ca81fb2b9610ec7e781b3162d07ee35786ab09c5020e44281bf03f6020c6b842ed8d560b3e3578f52810710ec3ca8fcf0d561e4c26898f30cce06ccbfd8b172df2020a0fdc7950d561e74bb041bf8f3a517403881fb059e06fa0fdc79d28ba1e540fd95cb0ca21f420fdc43b0f2a3f3cc9686890d561abc3c98c8508be002c995853d0efa06cc1518bec837f1b3c0df87492f8106fe056828309a20a2c0ea80a5179a1014b928001037e07ec0d48d96859f38f4c0384292a6907f643a81fc85135c945e6965d080a0a22108c0a3259600ba0fdc281176506f63e781bd0ef10316cb480c4832b04740ca41d188b62dca0e1ccf30fce3692088c10d133d038619594991ea6136c9d392a51bc24c0a06cc0e101a303441088ce881a3377c06881d52d49034606c8ce31bbe034467289b304fe070c0e896a481b3377c0218bbf04ba32b40688ce50de2036460f80d119ca1a946ef86c5008623bca468bbe81b35a94656809d01a23394bc08bbf00f223bc43e92cb18e603646e5843b06ea0344514845b1f0e5acc92281fb1dde0f6206cd781177e32b40688ce501b201e4477887d259631cc00b8afb07150366167811119d65e045df80d119ca32b406c8c72859f02748568dca81a326cc068423b8d6663d485987410f3649143dd8fab1a8a630c1df8507261507464d98cbb0dee0b3c0218bbf19c6097452c80610dae0744666846100864914322933f04762dfc8d9827101de3c62167d2450c8a0af40ea41d1997602741fb8a590afe010c5df81d119c6075415e971483a347f40e841c184fe0374052804308061eec0e097272e4a3234144c001037e0a046cb427f857a010c8db879d2e4e384a131c8f50ebd05260a4877683fb1f7c16441c1aad25c9c6224077979a103403b41458f7601da07fc0dd03820af405289632a5a05140fe8263096203fa131c1c118860514c9e84e083fb310c0e0993d0086497c2704145838216c43ce9435028a61a20e0d8310382617cb9e41c18d1260c426f419ba406266436a4145809e010c92b40ddb2d264ba003c145000e1ed405696a0800f066c06e8007070202ccc118d1c8337037465680a1123e21d40d082570706066c00383650d561e74ac3814f27ed02ce05982572c1902ce0a2960d04c61aac059819b01ba32b4050891f10ea4b2c1c0879d07060e2c1b2815115dd066e00380dd0702347406e8cad0142247c43a86ab0336095c96590010f3a098c44595430f31051606e800707023472088c7df0139001e06e800707024bca06ec2c72d2d035e5b78bb118e902ce135888d034102867178cad0faa1f843ef959d1a0e010c23080a301420af4c9e933f19fa02cc5b882d1013a037406b875504ae07f4b5e40dd8fbe1f8415e8cfd01662dc416886208143037495d87df1c5e32b43ea87e11a0e010c051836912ca567467787a50f6e337c05091d93112310c67e87a319fd03763da8dd12d46116c3ef87e11c5e1ed465690ad24ba037415e8b1103ee) (ReplayFast.packedGroup 6 0x118ca93874308c219b434482c3019a03d40de4047ab3a02a48568047013d02a605480a1123e239c71787b50fbe1f84b5294851ba202b458886ff2a8a332424a8add2a8102b63ef80a1123e21d46568043015a608c10382c881531ed46e8827f013f23d40fb8b10800300040e0409186ea10744fa40838d0605a489b818e80eb09c40a9406397260842005c00b00c603dcbc0809f254a3d4a031c00b2f02027c021806300ea02443ba857901061ee4348409180ea002cbc0809f0086018cc05856b0f72020a03ac00b2f02027c021806300ea031c10a821b02aa038c048409f80c602a42fc92448017018c03a81c12e92491404f899b0172002c0638149018a2d3a005c0b900c65d24922809f133601d48db81c10f3a5c2c007866b088a250c08990032df2601c358800a81735d24922809f00ea46dc0e080b92642060cb8e8082813f01d40e080630f72264c6a480c10a1a602cac393cd013d03063be930f2429027e0638091969e0522041c063133e266c2d18de12ffd018e03a80912f0249148db80630c7e020c7a9879d0181018e0489781013e01d40318ebd2ad23474ac397592c19018e048978100ea018c68e82f32b0d018e04892450c1201d4bc091b7013e4c3c96d8cad0382037c12b92272886497c0af83d9066a4fac93181492f6e4f346948063092a607c9de80e10fb603449a28ea115e50386c578a3d2a8d037e922809f00ea4c840e0945301be4c0cb7c8d9b1bc102c63f38dac8123027c03a81c1264202c4ac393cd2606491428380b1279a027c03a81c12b0e1b5404880e0816304448fc80b0821b0e6c3dd40b1813e01d498781c128960444c0487752ff202c4a298d29021a5efcbe280e304ca074c80f8a1e82231e7405492452c1a1aac3dd8403071e2d5a058c09f00ea602498787750382512cbfc86ad28a634a408697bf2f8a0994bfa80b10f3a12d49528cb51d4504360aa85410f76326cb4d40e3a8a601d4bdf965b2f89037ea2986d50a1a4c0a059cd1f1852114c63e409fa48a01d40e0877d0eee15b404f91b701661ee428686d52b0e1b3c9e6944304925f745a7815f0f7631141ec8402816701d404f877d016602e409380c580ea46dc3ce8a1901831aac5ab40b980ea02e468e95872c1a18f48f940b98efa378c03a8083236e07043bb856d0f3a1d9ca2993cd1a52018c9fb40b3ae92027e3be940d0eee5e0481a809f016602e4286813b1ba502e636a969b072e1eea059c09f0efa18fc3dd969b072e583408d409f8eee1df403a81c1016618fc31e87bb0172027c2a395868173031405c854703ea48bcb8f8db128a502e60a286ce81671f0c3bb9781206a1df4a068075038215b405489d91ba60e3c09d839b1b1a14349e697dd169e39446018163047236d415740a981c64912041c01f24be60c495297e680eb02a435592450d5e020c03a80b30c8902a605c86d101520c2c367830904d20304ba4814f0f3a5be43cc98312d0e60bcbda40c1a97a5be205cc6d101520c2c3be97a30d9d02a63688269029e1b3c268879d05d65d6cc79970b01be1eec92280af0e4e08d405c864509d214343be9965021a01f401080c1070a24d41e08f29015104363ce82e881bf1b44134974881731b3c0a787b9271502ce780997e81071aac35781ca80eb60c430c974902721aac0a781a280c765a4687403f813a16bc7229533259d00e600397df014a02840d0891f04ae07f201bd6a1000200142689597057a4fb46228015039e339a00ac03f1b210006b5080052b2e018c0038405002a02945e684d12c1a1b4414786af2e7a0004b92846718da46b47808036802b13440038005179a00fc01c8405014a0a3cb9282d508ce3a640928213327a0a0c9ee82d106125a6c03a879d27fa1384a868b17002a16f408b86071f4604f4136850703ca037a01cc405051e0004052972505aa1f4463691ad00721b648d7857726560a848c8407589a21e5c3ca997106fe1b3c0878fa31ea500fe61a800581061a1c0024039969e5c9401bc6d9235d001600384d10106086410a80c9018200dc01c803f0f3a02cc9c3975b2e161934002826b03fe045458b8075022d020e01b80b901061a4205cc03f055200dc003803f09a202cc005d2450f7631142fd840307b24a2c005877681675a8401bc039000e134414181c5006e0af4347993d014a100c14584650f764974b9282d52656018c1884037800e071401c879d01721aac621960d24ba07a43a497e5029e4fcc38e8e89046a3b24b3783c331ba02cc01b40b9807e1e7470940a980223b6c80298672035001610c80bb09a21b4436a87a70d5e3e442a681e5000900e601c86d10612583435793e2810715ac086893080730c24185877d0eee15ac05486ab1f9202a4366803906120c2c3bb8e75061e1f0c141808302aa1a2c6594083861602a435584d1188a0c2401f87930eee39d422187c3000e1994a1183d9010502a6367830b0efa0c24c67403986120c2c3bb8e7508861df4929830f000e1f0c01f84d105d601f401080c3070a264c3a4894530760a34b2987930d9e11a405493df20c63ca4571868314fe3afc601815100724eac2248958815300841f3403f807e0c243ca86d106161df42b587970f861b3c70a8bbb08d2110c00384d10172384405440b98f2e0de4a66408383aa018e0528288807f1e5436880070106)))) (q (q (ReplayFast.packedGroup 6 0x1340138b8b04e90136b31815131ed009e00e802704c23062016cb8904e900561018e2f16720e040168047009a031400a404d84062e9418280a1123e21d459c8eb7005a1f7c026402d805a038a04fc497008d024e08f956b0c225bc2048c43f04c23562042cdd92a95003e6568175030633c40bc8cf7010a024461097811782024c0dd809f19ea2b440078c74813f05e467b8bcf130233ea049c17919ee26e46218df0812305cc0bc8cf7137237c41c083a91886024c0e18403035102160bc8cf702ea027c67a823b038602445e0808519de060c678825d045e01e461088ef10fa1f6496580d719f5027e0488bc1010a2dbc677818319e205e467b809f038606ec1178ad118421f6463a8cfb08760744514409f9372310c4fe408599de02140c28bc0810b0e040c18cf1178205e467b8175030e08ec67a86a705d633bc4da8271010a005c63a803b0fb206e467d408594b6060c678825f02f233dc1758cef199e2bf411a98b1010a047404f90071f420624023418785d633bc0c18cf102ea070c0c38c212f022f045a2953911de21f43ec92cb071633ec63a8b3715fa047452d4187830633c40e186a5037633bc0c18cf1030a2f0412f955b2e45061602189fc830705d40058cf702f31f8c6774175b2be33e20b9cbc10123010c6f84045808a02420b6c0452e15058e0228d4c82bf01141364159808a479a020c045008100ce022803282af01147094155808a367a0a9c045184d05460228172828b0114489413b808a577a09cc0452e3104de02297c6826b0114acf4133808a4ffa097c0451da904b60228eac825301147394127808a107208dc045280d04560228b5682270114c504111808a636a080c04531c503fe02298d481fb01146d040f7808a5e6a07ac0452ec103ce02293ca81ab011492d40b7808a5342052c0452a31026602293fc812f0114a5f4067808a122202cc0450f89015e0228798805b00b4a508057096603f402185cc80af0294009402d805a141ca504049808a5172016c4b30cde4ecca6580450092429c04b80990cde12ccc1e854f2a1e4ecca3f85b323e2129c29193cb005a2c3c0d6840d150a0e8406a404980ce016425991f128fe06948f8804900ae019e0228059009212cc2d591f10b6651fc4a2804306da393409b812f2ae656746544059808a0124a50819f096616ac8f885b328fe251465693b31716345c021836d026a0e6c09788952ae61d740338f7326a659245d783d701e602dc41092272ade0162079c1872442139a033cb6b23d901269d980f30092019c1384049a6be148c259947f293e012400789450cde4ecc021819d026a0e6c44a935301aa0f5a079c00f293e12cca3f93b301e6010c25492712b5a2e7a079c4b30daa2514a3f949f0b5647c433796a1008a01243e28c4303c63532070c6410a2903562d9924f01c2591cc7c81b4802b00543da87df181a035448240e3802a5a8a070c71904261982067c62d008d031602291e881830b1c09d40b981ba5a82056c0452b7102a624d8046813f047412e821d2c1220a2046c0dd006e03fa022c0ad0f3a1f043d0808d008a09c4a1782450e390236067809f015a02343df879d0f821e6c3d080a90a2614443be88210632155c05c8b5d1ac20312054c0a901c206142f480c081c3027c056808d0f3a1f043cd87a11cce2d744108318815302b43df87c10f3e1e840f8808d0f82038418c809f0f3a1e6c3d080a8819f038c04f80ad011a1efc3ce87c10f361e7c3d088712b52040418c8a3b019e02a2071d5c30159038641080ac81bf027472280a2819f1e7c3d0813c81831e6c3cf8920815b2bb40cc8df51d22023415c8e7e811b023403d801900fe008ca9f9808811b023404fc79b0f422f345768e2f1d21023606f879b015a1e743d0809f011a2d7204fc0ad013e02360468361011a1e343cd87a101960ccc001840d0181027e3cd87a1013e1e743cf82711242191c73340ad81e603bc05d879b0f422f3404f879d0f3e103474880ad195e00543808ab30fb6297a056c79b0f421034723911502f602b47608e9e818b1e743cd95f0815b02b4719409f818a033c046809e819f037c3d0879b080a2f343ce879f04e239745ae8b4516860054a2580cf089e3a1206fcb491bd503163c8879b0f42031419a833302510316656809f011a491c3ce87a104e21e6c2068d351c8e2d147c78086813f32b404f879d0f361e8426c86fb32b103063c687910f821e6c19a8331300a0cdc1e8842f0f9e31b43968e9c81731e743cd87a11735027e0cc809f0f3a1e6c3d08baf32b102b66fa816f1c8d02a65ae8e1c813f027c3cd8cad011a1e743d082711a6a10345ae8087168a02a40798f8f1c8d02a63c6879106b24facc0283d10149027e752951f06661e7c3d08291051a0074013813f011a02a4717809e815302343ce879b0f422d7469a409f995a0ccc3ce87a11d2239ac1e392471e52021a023ccc91386002c6a940158f6a011ca428047002a0294050891f11ce38bc3da80431ffa00e612e9694802b2c4402380058f6a374405287b5008609fc15e8461000a00e400a86890fa2118c5ba404781522c4404f80432fbe02a402383e90142247c43a80ad0fbe097410840ad8f6a010c5d890ad00ad02a63da80dd1ba1027e3da8af8808f1ed46e8804704de029406e8b10808f02a4ace804717d2) (q (ReplayFast.packedGroup 6 0xd202bc6ab2e52015c2eb8136823b1f6c54f410f8de2305a083c2352cee0a4cc578a150ec903e6339805881e30ef43e840ed8f2617049038486807b404c80a9017007a11fc03140eb8f2a15dc37440db8d4e127406d40e99e1e043c0ae40e3922e2b3206ec9630019035e8e7942681430284c1240cd8cda0562063d73f02c2043c02b40c3a48a003205cc7db001d02860008e2a811f1f643ed8cfc80c319ac2938662808f0184023408d8dee011a045c703008d020627a804680ff189c023407d8c36011a03dc613008d01de383804680eb1104c0740718736071a031c55b0115000e0638002809b65a42dd402580860092025ccad15a100e600083928033010c00c403780860b8a00bc043002d00ce6568d12804f002c0f640038186000a012c439302d008e65684b6804332b40f0401988723f7a00bc4391bf1005665685f2801b5a840008dd0800f1f9c6e440058932011a000c0050002118403f80430d12001c2d98945001a02ec00a80171cca0d5c08080cd02aa491492c863d2e2900560058014802f00140008007128a003405d84612366006400b8e3c803300140008007128a64bc03f8075001a02ec23091b30cd216cc344804300326494a6681a702c65a2200cc0050002118400385b300fe04040218a73053a103492c9714802f00140008007002e251400680bb325e19a434487cb2c8e505cb4495a700b1005e0038945325900363448461004d001e002800100862604003800b006e09fa003c007000a2604656807f008600340128017004601ec805844312ae2c8c01980e3003200840a08385126a3fca019c3852ae2521463c8ad102390096002898132c60c242dc877302da04ec0a28902801b001c002800100fe010c0069963267e54dc2dc87290ee6049407882710065003600b838500f600144c08279000e010c138800d3012276413e80e30171005e00380050002118403f80170fa21a2c2cb98e8802f0014000807f1a7a63a2006c0050002118403f81010f2e055a003c77500961a1470c87750efa001400080071302010c13f83450e5201fc00b8151290a31e4006802501ae21a4026402580e201dc1314017800a00044c0877d068a001c13f80250d12012c34584611cca1a143ba80170c12049407487cb025601fc3228153011a0f641b28043195a09c41d4937d316a01f45c9890b2cee010c0318873110e00bc051803903ce065c040841b08ea31ec3788cfc80fb09c4b3b8cad04e201f411b80ed0fce023c52f8a63143a24ec01d407d8aa20ec43f38b83020e2ef44358c708097001400086890efa00940958043000e09fc4c08461195a01fc3e884631cca012c1e183bd00fa09cc3dc80f8809709c43dd804b001a44ca040c0a3005e2e4c95c407d800a000413f804304e22fc402540258d1201fc012953709cd001e3be8775000a00044c0846100fe010c003807d004600840409537051a028433186650f961e5c1f340a18f86402c0058036800f0d5c34483a120ce4caa002c007000a03743ba877d0e9e1f5c995401780fe1d3c00b400580fe02840e08043191a02543dd800502a21bc463c40cd84e20a5a050c0072e1201fc230845b06ea5acc06680a108b65acc01587cf06ea01fc43183d8819b116cbb680072e125acc22c8ee70f9e1df423080cd01de0dd403f828d2d0a0f645ad8eef1c7a005e8fa8d3f008d001e03f8007002e1184773845b06ea64bcb5980a1865a19640804017800e01fc9218290800f1f5c921807f008602842cb90f7008e260400b81bf00923804bd5877701d61ca44d186b9058a095c003817302a2521463c86ef11f505ce03f9245296a1f42083ca811ad6089c66b4007af5603ac4d1807f000e109c07c401782e6028400b8e0113b2002c0834017802e02842cb804721ee15ec03f8151290a070463c82632d7e14e41004173814243dc2cb80f128b65ecc3e640a181ba02840f780e3a48a144c0f540ddaa4e010c0df843b20150286b6680190046010c4ec8277001607ba000c0432e92000201ccb05160200e4118408d8f7201fc02195b328a900e612f92cb10f221cc480888706d206c2000c043007203740004039808631e401c8c7900fe054468480432d2a31e465689db2596023203fd54f00fe310a047c0d1001e16bc2e588c710fa2d1410890270d42401a03fc749011e028492c800b0dae010c3b4807f0032008403d8081070a255c09f9793126a40a482b906120760044178823f10a102860f7874924ba2d34acb408f9886075c0f7407784be01e41c088ef10fa2f3496540718466038a003c007087663ca003c45d00ee01c421d96a108be4f24003900b011e1a249958902811f10ec786407788ba031403b407180e20d5c03f96a108be0492038c0710f8e5a82038c17305b6023c213842b2d42012403895350d1204ba047c043011e1f9c050417380fe5a843bb877d08be167a0aac043081901d62db8154800b001403a4077800a01da009c0050025012e002804a82a30014b92411d800a261a071c0051901035e0028bb8817300144bc40a1800a3492047c0051ba902360028c1a809b00145a8401580860232002c015000a1ed405c959c800b1ed4b508005002b005458840278742419c06640158bbe038c2d9826f0bc2038c00a802705ce023a013c0a1123e239c71780e304061afc12b86cb092a) (ReplayFast.packedGroup 6 0x51407690411bd60104081c4e7005204cc0b24041a0ba03b4820800320b602e40208ff10bd641642858103023b0b7c0a6411ba0ba3834083c0ed20810226000805301fa110c04440fd846a62bc80b40898eea1df405c905d011240c414d82a7204e3b5c17f871c811317a470c4053801a02e42f48053028a0f6c01a8143070216bc644800b0806491430485cb118e21f43ec808901fa0dd421d8775020e10bc4fa82d730b9041e0068c8900a600d41c0800b017205149228609028616bc2e587d901fa1df41ab83db118e21f4044840320ba0e14c9c8c6e81fb09c45c990268173003402087b90172003402087b920ba03b4820800301fa416c083800f01da410480c9017044e368c6d686fd000236a2083ca97153e1bf40008a9a81fb003402080fd0f72003c000905d01da280c006904100821ee4000810725b608d4183930e820f003c80b8227023903f6006905d008203b4820800301fa040c80b869520b218fc0078227152e1bf454d410381da37cc82040fd81fa1bc437e8dc509b236a207ecda31b7a1bcc26c8db881db0a8415c82ad20623b5c05a902681031ee40064053801a4964020d05d0082410402990530102263c76b40538082410400189991dae03b402982b3204d03b6241930501ba515c98487751c19000e006800b0005010615690270082414c15c96031dad010604088711dad000e82e81070d56000c3749031066e59441538ed68007000c08386ab20ba0e141ad8e0d09a21b3c984814f25ae03f44a94003801a041c355905d070a4964755835b1c1a000c7d48103029e3b5c153903101da0102083c00d020e41741c2835b1c1a1ee48c197491eae03d2083c19b20ba3b5c0409053269e2eb207fc117056e4534150910e813705141cd8124806b1f643e380a3058e033c04d815101fe119c083803481ff03fc89f91730536471207fc2c702a6119c89f80ff15b2046a0a9c2c7087200da0a8c09b058e054493680b525a63d2c8cb82b92389054604d82c70f8e05540a8846702a5055693d9227227645cc8cb82a12389054604d82c702a208940a9d1731e960a9c8e24151828a0e5c3e382c7071e3c3c1cd809b1806054400c834328061dec16f8aa714ba0d440738f3882a31f1c0a28c03058e35c489d8397071e3c3c1cd958b05be377204dc09b058e1f1c0a2844702a20e3c1cb839b02a60554787965b02b238ec28582df035608d20acd17d23a20a9c1508f5b244e46720aac7c7058e34ca0a9c2c7151e34ca0a8c447058e0544c61966b1a6505461638d33006a045c887914d05420a9c89392cd1e25045e08b917f05660ab47938141a59a0ada08bc29b05320a547ae92cd233d041e0a2839b020e045c7a58125a27e4b3408dd197055a471208bc107028a0e641cd82c708ce44ec01b92a31e4e3c4c14d8f5c820f05141cc839b058e036c2338037020e043688782a72299041e14c82b322fd03fe7a580dba27e0acc8e240cfad3a0032052cf271e720a847ae409b858e1f1c00b805b001234cc7a580471bb901ee1138efe80974e84a0b4049801a190406e977d14e900860608144800b1f9c0068bad00163704045800d15562eb40058dc100f600146b7809b0cde037406780a31a0e011c0108b99009200bc0258dcf04763be203dc00d0136037406780a319062eb40058dc1155601ec10680db008e20a40178455166262bc0ca409b801a033c0518bad0016370404e809b0149036e006800b1b82341c72a804b1b9208ec6e740cf858e002400b805b1a662aac03ec0471e9901ee03e8a9f00f62aaa03ec07d019e36b205dc5c900022bca053d2590019029665680a9043d01d608f822301b501ce02895f880df3fcc142815a80db45347898081228d01ae12e83f280b7010c00b8466802b011c1574009802a56a41638043002e119c06088711b8e564c036806f2b86263c06e801d003602f405d828b036a01ac1d28797063203fc02d8f9b1f8a27ec0b5800880d701b400d80171b8e01bc05d81b5017a007406080dd131e4b64ae1959310e256a4163804308ce1f0c21f806b05c2016c7cd8fc513f62b0c562816b013e440202dc2af0896225c5aa811f18c10056ad482c70086005c23391d510e2564c036806f2b86263c220801d003602f405d828b036a005444b8cad18c5015e086800c804b034405382ba802f0b1c21c803706de0514060812501ba016c01a8025002e015c03a967700e6029c0684075828a030406185f506de045402d803501323c1c163804300ea3acc05298fd1ae21382055c6bd0dc21dd202bc14501820dbc061811500b6026409282c7087200dc783804328a61aaca0595bf020d005e006814501820dbc0618115004a016c01a809901ba04941638439006e3c1c4ec9677002e094c83a82bb00e6002c02b8e0d09c101ce0968b01011602a47058f54804b016c01a836f058e00940e4823480b700341b7814501820264783839b022e050402d8073127e046a039c2c7087200dc1b780430dd21acc51580bd01561ddc16e405b86de051406080991e0e045c8f6839b028217a40928439058e010c787803709c256fc9fa80cb0ab235c499493210ef611b46da8a2707ea05348b0919b212a2b8c039805a822f0514060836f073610e416380431e1e16f40d98116828b1eec00641398f26175409c414184ce2c7a092d59310e2))) (q (ReplayFast.packedGroup 6 0x4401280552a7a0054069803f005d0056163801e8023004436787950d56055a008c0670006004c16380cd027a08d4175802b0002230403682b11d2a017cb9e992900d208f400a803d002101b61638003002604f411a801520362cac80680b505424022033c00300260b1c066813d046a1b54033801500da01bc8069007055a406a037c001058e54f416586f9160101b600082b12ca1005616380010029019e163813d046a0004031967700de0094491953d0fca2242031c145078638643e7402d9eae561c0ab402b8a0e000a00fd53d00ce2bea001c0010c8a000c2d0801f13de4e5a00fc001045a394c2d08645058e175400f8f1d049a4e5a00fc145003e0402001c1452c5a191400082c7242e5c54aaa806d09be04bc015802908fa16d424783bf28fe04642ed8c41000600b44ec835b1d2a0bac062814b0b063b9403180471e224fc4792406d8eb215d43e64067820a00041154061815a584412f812104f501560078a953162336a028c6771a66199c03095d91d35012e10b80e908cd00de3ed93a8804f00043f382c0803b02245d6401598a2037a001c0c3028a007401380dd0182100c00a80032b2617742ea85db01e6007c0258795021203aca408131006e00b602a802c8097037490b80970095009e00a8145003a000c061802700ee0e6c1c8806700e5009e00e80c30c8a005400185f500a20514ac9839b072201b4094802680a30514201801d0186191400a80032b2617d400f80372b0e01c2013c257022d007e1df8128802b030c0a28003003a52d400f84e301ba01ec0289305002a002c046802680f70514001801d2b2652d400f84e30bea1384065810100f60e6c01b407b828a000c00e94b5003e138c2fa84e10196040406e80c92b7e17f4a4c8403027a01ec3ca83d92ce258ea03dc1452b26007c27180dd09c2032c08080f71d4e00de08b806c803f5264014801f01320e44a0b813e802b564c7ae803700860b1c00b805b002a471201bc1452b263d742ee9847006e002c35d815f304645341ad82ab233d01dead98fe502be01ca01bcf05072204b201ac0d10152027c669402780ee0afc6e2401d814e00d4001801d006e009c0a28071022e3c4a01bc035000600740138145259a01c407f4035800600740138145006a4a8c96680bd014e00dcc5c840328de042c08483c301720a3201bc14510424b34951943900860b1c1cc803724c6630c04d831316aa305c12d8fb6806b000c00e80a7004e0514a1c8f13006a0ccc7ae807b00860b1c1cc803725ae02dc233802b049e03bc7a58f510d82305a03dc145066650e4789813d019a491c5c9808700f62d12006c23b0019002e005800c80bb0954006405383be0032027c99b0019010631f800c806b009c0a294391e263ce41568f5c804f00340a292590f72009c01a839b009e090c05a8f5d2a5e0814085810900a65c74a8f4035801a002c01a8f5d1e260ab479c833306b63a54268960d164500d6006800b028a4a8c966882100820e0402182c7073200dc01a9263151a630c16691972312449cb618fd080834a8c05e98b928de042c08495d2804f009c08b910f229a3c4c1508140804f003492c800b028a0e6c013835b288662e40524027801a009c0a2839b0f72496402080a5254656cc05f8fa909cd010696680ae804f00340a2839b01a900760068003028a017400e8027008202541cd80af01ab496409e40af801a0c340a2839b088602bc03881110c82555c28a40af801a002c92c839b1be619b4c104095822e0432020c00d004e007402e8003028a0d6c98793210002002c3dc80c30c823b0434892db02ce01045f88de6808300340a2864125b6059c08b80e0804f007402080e6803b01040018145015e007401382c7078e424c04a816f21e65a3c7f68058804f467c0a2840307360acc893401d801a0174001814501b659a496b8403003a00ac35b80d5004e0e640778515027604e2077c00d0bae04dcbc1988c81b701740018145058e0efc06d80ef001a000c02e82c70a2a18fc3208e19027a03d43ba844306b503d600680030c8204ec09e40e1a0fe05bc86f40db801a0ccc07040af801a010402e8003015e0ccc06d82c701ea0386089828d2aae0384a3740f5828a000c06d83c3050e03d4c2e87ce81eb00345d687b91c321dd2077d5570251036e06d800c815f003405780db83aa03b40a2839b073200dc157846701b503b6ba4800c815f00348cf8145058e0acc89394390486081492c87b900a7014cac380ae812b46740bb909280830a7c0204089812a0512020c0a70082022205cc1271a8102be27380cb0519022615c82ab229901060018145068a0ae4020917f00a70e6c121943925ea1b3405780f7088605fcabf4041801a05141cd805d0a2a45fc31f943925ea5d2409e83bf0886561c7a780cb01e9000e006905d0006010400580ed2082014c76b82a7056640c4813833304e20b1c935405380064174076904126424c3c1c280ef264e40c414d9227204d0106001905d06b6041a001d05d020e003402981d500825554044811b20ba0e14001812b1d2a405c16584432b8d014e02980cd01f90106044905d020603b48208deb0082046cb0780b882070224081811b20ba0e14092904100060ac4095965102390496076905c8207010408d80b90bd2051410c81028083046c05c85e920ba) (q (ReplayFast.packedGroup 6 0x30c02d80010082004c0078015315e01c45f18010802b01c40008011058e30bc0a3803f00ce00e45858829088222fcb5880f919b9004e02980050186016c00080410162001400580c300b60004020806b01760b1c3f38209028e0054b7487290012372400986e1018e4794c578edc802b002c03580bb058e1f9c10485af00b600046b796b1117a232400587b3028e17c2005c05b000200dcb6740098dae1bc41408f63314a3cb2002c00500b600fc036801700860b1c005806f0066002452f8a61046e29a40118a40801301b400a8009007e01bc019800b00aa110407c8045006a011c7a44055807e01bc03a8033801601b400b800900860b1c5b3810f055e00cc0238f55008a01dc44b805500c901de8f2806c80df002c03680170012010c163801300ee305c15780331a66022c0238f031eaa088c037804480ef01b4005803f00ee02a401a8a5f23ca01d203bc06d001600540048077088203e40228f492386011c0458a5e80ef01b4021950700eb002c03680150012011c03a823501162c0477e407580da0054004807c80df479444b4023803a008a036c0710022001602d8001000900ce0198314806b00cc01a406980660242031c03300c50186019809c80ab00cc0be40458066131a01fc03301a100ee0198a92805700cc6bf40058fb60012008c03301760344050825d00b6030c0008609002200ac054808b00aa4d12015c03301a202040078afb0b5e172c01588c6802300cc01f80a10076016c0008013008a4d6c2cc96e916764f1c00884950b350116019803b014202b405d825d01a202a40458069008a01845b04069818a00ea01fc003007a34540008f14807b1da402d403b80b600ec050806d017600fc061800d0c1201a4668803d15fd01a601980d10fb22c2c66e8d1f00d229a201dc0cd0066028403680d10022127412887d919a1004601f80c3001a1824008803a807f000c78a403d806601bc068403b806634040018cff002626ec06880bb16e2097c01e803f023200ec57f95ef005d01be091820a802300cc06880bb0fb22df4534825f0021000e001805d80e20282001c00300a5013e0198dde8007000c02780bb00ea0484b67404f817601d40908036800702ec03a812302421bc40378001000602ec12e80d700ba00040278ef480eb02ec03c80bb04ba23bc015c87d005501ce3ed8c2480e3002c02d4065823e3b6a025c2c708ce10e4025405f80660344308800e80af1a0c02b89d880471bc4352802280b701b45d6404f80061f94027405380660362027c7e3184500ce03680a7018616cc33480dd242e505c2ba99211775007e00e801f00431f640b8401f8fb6023c3e38729005a119c00f87d9005e34cc1b5802d005e076468080c300a603443ba802116e200cc04240218eea030c029886700ea5b1405480208067141c045402d802e054c06181d90dd2141c35b86b50155008604591c2803f1f6c904401d8fb61ccc39786d70e5200cc00e8a6514c601cc3ba401d80661b5c5e2802101da013c068803300fe011c04687370dae3d7ca5a8f610f923d34016801d003e02645ac84e127ea4ca47ae805f1e06019409e8845036e58fa027c0330e5e1b5c06e804f06562992027c03301ba1b5c19586d70066023406e800f008e1cbc6818677296658b47b0403380421cbc39480330fb2340a019c0a72dd2030c304800b01a21f6467e80a314ba334435286f103e5008601082c724110086399872f0dae1f1c1d487db00e2008400b805b001200cc140808d00ee1f2415780b3008e013c7b04077a2ee59a4b2e8412806700241d4805b002e0234532825900f9008603887db07521ccc39786d70f8e1ca40108d1b050201dc233825918fe00cc44088e700f6582c1478d0d05b254e45bc407b8dae1ca403d917680ef29941d4836f0872054c78782810dae1ca403b807b8de2343404098b528d901de8478147001e037402080d12302188c681402180e21f6c1d487330f8e002c040800f00ee298c68581470d4a0a04378802106de10e40a98f0f211d00861d487c718fa02cc1b5802080e301c40c640778e521dd436b807300eb141c06140218f52008444188f70dbd01ce2b4949909c2123c38f4071870201be1d480ec80db000c0444061995a0182034ccad00e9019e656809280c701c40a2403b995a00ea029c0530289017e0d7814480ab32b4114404d981e0512024ccad076d01166568f40807f32b4750403d995a2cf201cccad032500b61e18144805732b41c54021995a0ed200fc3c5028900761de8144802b0b1c02d4013803a064400a8021046a0314061801d004200ac11a80ad003e0b1c95b9403281a004c923827105ca05240c089d8805700740c88bac8043030c890801c803f030c00e82350a0e0514201844101f24dea00ed4030042491c3be801d280600849238003003d0096341808302d20ae40724021819a08d200fc77d175900560068bac80271aac00580c328064ca40098043058e0054010804d0ec61ba409a85f50251005604080fa80270514005840300062eb2008ccad2e95000e0618145000601042fc8b0301e20452001c0030022012400140118a061912001c0030022004c1638247005a09c2009c003002200041ad850b00c62762008c0110072116cb59843b2b9a1f3c32c8044802332b400180130c120b1c066806704ae) (ReplayFast.packedGroup 5 0x14000850b01850006038800300221f6c03880050006004405d805d00b600040408007155601840358dac800f01c40098003800a000c02d800d000202041638007001600fc5348c2f001e347c683800919ba4794c5780671615002e0028071000e0b1c1c0805d0006016c00680010186182404080530fce2aac1048dad1b9e1eb42d786a7002e10e401687290e9a0064162946911fe20b4b58956b1ade03e4598400980ba00244ff82b30399001e3ed800500e200dc001805b00160b1c02e800d0002030c3048081007e003c3d585af0fb2308c68086a7002e10e4016874d00320b14a3488ff105a5ac4ab58cd101f22bfa001c0030042001a005c071058e007a001c007006e01c400182c7000e005400586f100e5002e00280710012001c005808100060b1c00e87c70046506c02598a71d8a01340b0973f1fd64f7c00d8029018e48f4013817b220e440c0129104804f000c163801d0f8e4184827905f004b01444f34023800a01c400480030102008c0128299004e3ca40319110804f00140018081004608d4a018027031e03349234027846a11040134025800a02048b08025211e05bc0b490ed206608d418f802783ba0162012c2c7314e3b14819817b21d9008e1638009068a0ae414f8057023205ec0128ec521d90056002807100060b1c00387a9003a1f1c040800b05021f6c01f800f0fb200542d7814719fa10fc35286f12666005c84783651e1d0056038801d0fb61f6467e80e316e1002e00182c7000e0074b34965d314a00c2003c05d000a001c0018043058e002c029801514d230bc5858081001e62bc0334015807a002c003800300861bc4163801515762924140992b00450056003800300160b1c1c0801500d20a3c01387e70411009e00180430de20a04011d8af046a43b200ac0050006010c0298015161a2b3c110808100ce2e4200ac0050006010c02982c715e22d7c04095390c3e314a005c0070006005400280430102002c011803b0c162a7a011c6230c2e00aa00ac005000e000c22080430de21a9400a803f010203e4007914b19b900563f380070006110402186f10d4a03e40278005010236b48a58d6e800f005402180071a3100560388011004e001a009c7e70021002606780088017010c030800b0c22379a005c00b0086280a005c05f14b9002603880050186010402d80010016004c00a803f0022003c163801f0f5616bc3ec8cfd1846051c0048cff001a3404353801702a601340168eed1dc21d34150829b00323b8c3868ede802f34cc017836b2622012200ac7db002701c405080050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40705 : (runProg 6 (evenMask 217) (s40705,get4 s40705 0) p40705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h96 h99 h109 h112 h116 h118 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s40705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7059,(R u1 Z3 1)⟩,⟨(R u7 Z720 7),(R Z4737 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1424,Z5405,Z1424,Z1424⟩,⟨Z2228,Z6038,Z2228,Z2228⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3574,(R Z7213 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z926 20),(R Z4855 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u1 Z1668 1),(R Z5519 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2427 u45 45),Z6498,(R Z2427 u45 45),(R Z2427 u45 45)⟩⟩,⟨⟨(R u1 Z398 1),Z3806,Z7453,(R u1 Z398 1)⟩,⟨Z1104,(R Z4985 u96 96),Z1104,Z1104⟩,⟨(R u99 Z1845 99),(R (R Z5634 u96 96) u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u20 Z2681 20),Z6789,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z560,Z4272,(R Z7628 u116 116),Z560⟩,⟨Z1288,(R Z5251 u112 112),Z1288,Z1288⟩,⟨Z2042,(R Z5768 u112 112),Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R Z6899 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,Z7084,(R u65 Z28 65)⟩,⟨Z770,(R Z4774 u76 76),Z770,Z770⟩,⟨Z1478,(R Z5434 u96 96),Z1478,Z1478⟩,⟨Z2254,Z6126,Z2254,Z2254⟩⟩,⟨⟨Z296,Z3641,(R Z7263 u116 116),Z296⟩,⟨(R u20 Z977 20),(R (R Z4883 u76 76) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1735,(R Z5568 u112 112),Z1735,Z1735⟩,⟨(R u64 Z2474 64),Z6610,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z456,Z3861,(R Z7510 u116 116),Z456⟩,⟨(R u7 Z1137 7),Z5019,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1897 u45 45),(R Z5650 u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6808,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z626,(R Z4396 u112 112),(R Z7728 u116 116),Z626⟩,⟨Z1337,Z5310,Z1337,Z1337⟩,⟨(R Z2077 u112 112),Z5788,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6932,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,Z7123,(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z4800 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1545 126),Z5467,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2282,Z6298,Z2282,Z2282⟩⟩,⟨⟨(R u71 Z324 71),Z3710,Z7320,(R u71 Z324 71)⟩,⟨(R u20 Z995 20),Z4925,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1756,(R Z5592 u96 96),Z1756,Z1756⟩,⟨Z2576,Z6723,Z2576,Z2576⟩⟩,⟨⟨Z491,(R Z4004 u76 76),Z7535,Z491⟩,⟨(R u71 Z1174 71),Z5056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1955,(R Z5687 u112 112),Z1955,Z1955⟩,⟨Z2852,Z6839,Z2852,Z2852⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4451 u96 96),(R Z7768 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1370,(R Z5343 u96 96),Z1370,Z1370⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5842 u112 112),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3206 126),(R Z6969 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3521,(R Z7172 u116 116),(R u20 Z161 20)⟩,⟨Z895,(R (R Z4833 u76 76) u96 96),Z895,Z895⟩,⟨Z1597,Z5497,Z1597,Z1597⟩,⟨(R (R u109 Z2344 109) u125 125),Z6370,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3757,Z7407,(R u7 Z343 7)⟩,⟨Z1070,Z4950,Z1070,Z1070⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5610 u96 96) u112 112),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6751,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4080,(R Z7586 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5222 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u7 Z1992 7),Z5711,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,(R Z6881 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z693,Z4584,Z693,Z693⟩,⟨Z1397,(R Z5375 u112 112),Z1397,Z1397⟩,⟨Z2185,Z5864,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6999 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7069,(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R Z4741 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5410,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩⟩,⟨⟨Z269,Z3591,Z7221,Z269⟩,⟨Z961,(R (R Z4861 u76 76) u112 112),Z961,Z961⟩,⟨(R u65 Z1695 65),Z5531,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2441 109),Z6546,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u65 Z421 65),Z3823,Z7490,(R u65 Z421 65)⟩,⟨Z1110,(R Z4989 u96 96),Z1110,Z1110⟩,⟨(R u99 Z1851 99),(R Z5638 u96 96),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u20 Z2686 20),Z6795,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z564,(R Z4319 u96 96),Z7638,Z564⟩,⟨(R (R Z1313 u30 30) u58 58),Z5272,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2052,(R Z5772 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7093 u116 116),(R u65 Z32 65)⟩,⟨Z779,(R Z4782 u76 76),Z779,Z779⟩,⟨Z1485,(R Z5439 u96 96),Z1485,Z1485⟩,⟨Z2258,Z6150,Z2258,Z2258⟩⟩,⟨⟨(R u7 Z304 7),Z3665,Z7278,(R u7 Z304 7)⟩,⟨(R u20 Z981 20),(R (R Z4887 u76 76) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1740,Z5575,Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6682 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z464,Z3875,Z7518,Z464⟩,⟨(R u7 Z1145 7),(R Z5037 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z1914 109),Z5657,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2825,Z6814,Z2825,Z2825⟩⟩,⟨⟨(R u109 Z632 109),(R Z4423 u96 96),Z7737,(R u109 Z632 109)⟩,⟨Z1341,Z5315,Z1341,Z1341⟩,⟨(R Z2081 u112 112),(R Z5799 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3029 57),Z6937,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R Z7135 u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z4812 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1554,Z5471,Z1554,Z1554⟩,⟨(R (R Z2293 u76 76) u112 112),Z6314,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩⟩,⟨⟨(R u71 Z331 71),Z3716,Z7333,(R u71 Z331 71)⟩,⟨Z1032,Z4931,Z1032,Z1032⟩,⟨Z1760,(R Z5596 u96 96),Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),Z6731,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z509,(R (R Z4023 u76 76) u112 112),(R Z7544 u116 116),Z509⟩,⟨(R u20 Z1187 20),Z5198,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1963,(R Z5691 u112 112),Z1963,Z1963⟩,⟨Z2856,Z6848,Z2856,Z2856⟩⟩,⟨⟨Z679,(R Z4463 u96 96),(R Z7794 u116 116),Z679⟩,⟨Z1378,(R Z5348 u96 96),Z1378,Z1378⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5846 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6978,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3527,Z7189,(R (R Z189 u67 67) u76 76)⟩,⟨Z908,(R (R Z4837 u76 76) u96 96),Z908,Z908⟩,⟨(R Z1602 u96 96),Z5504,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6390,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3778,Z7414,(R u71 Z363 71)⟩,⟨Z1075,(R Z4959 u112 112),Z1075,Z1075⟩,⟨Z1818,(R Z5614 u96 96),Z1818,Z1818⟩,⟨(R (R Z2661 u116 116) u123 123),Z6759,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z548,(R Z4096 u112 112),Z7592,Z548⟩,⟨(R u57 Z1242 57),(R Z5235 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5732 u112 112),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨Z700,Z4612,Z700,Z700⟩,⟨Z1401,Z5379,Z1401,Z1401⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨Z3321,Z7041,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,Z7073,(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R Z4746 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,Z5421,Z1461,Z1461⟩,⟨Z2246,Z6082,Z2246,Z2246⟩⟩,⟨⟨Z286,Z3596,Z7239,Z286⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4866 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u65 Z1703 65),Z5548,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u112 112),(R Z6562 u116 116),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,Z7497,(R u65 Z428 65)⟩,⟨(R Z1124 u118 118),Z4998,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1859,(R Z5642 u96 96),Z1859,Z1859⟩,⟨(R (R Z2741 u54 54) u61 61),Z6800,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z570,Z4348,Z7688,Z570⟩,⟨Z1317,Z5284,Z1317,Z1317⟩,⟨Z2056,Z5777,Z2056,Z2056⟩,⟨(R u121 Z2953 121),Z6912,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z7102,(R u1 Z36 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4789 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1496 u125 125),Z5444,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2262,Z6178,Z2262,Z2262⟩⟩,⟨⟨(R u7 Z314 7),Z3689,Z7295,(R u7 Z314 7)⟩,⟨(R u20 Z985 20),(R Z4892 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1746,Z5582,Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z6710 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z483,(R Z3976 u76 76),Z7525,Z483⟩,⟨(R u71 Z1158 71),(R Z5041 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R Z5665 u112 112),Z1928,Z1928⟩,⟨Z2834,Z6818,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z641 109),(R Z4431 u96 96),Z7742,(R u109 Z641 109)⟩,⟨Z1358,Z5323,Z1358,Z1358⟩,⟨(R u121 Z2112 121),Z5808,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6946,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7146,(R u65 Z70 65)⟩,⟨(R u65 Z854 65),(R (R Z4819 u76 76) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,Z5479,Z1564,Z1564⟩,⟨(R u109 Z2325 109),Z6334,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u7 Z335 7),Z3727,Z7340,(R u7 Z335 7)⟩,⟨Z1049,Z4937,Z1049,Z1049⟩,⟨Z1764,(R (R Z5601 u96 96) u112 112),Z1764,Z1764⟩,⟨(R (R Z2608 u116 116) u118 118),Z6735,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z518,(R Z4040 u76 76),(R Z7564 u116 116),Z518⟩,⟨(R u20 Z1200 20),Z5206,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z1973 u118 118),Z5695,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2860,Z6858,Z2860,Z2860⟩⟩,⟨⟨Z684,Z4473,(R Z7844 u116 116),Z684⟩,⟨(R Z1389 u123 123),Z5353,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2163,(R Z5850 u112 112),Z2163,Z2163⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z6987,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z194,Z3550,Z7197,Z194⟩,⟨(R Z912 u84 84),(R (R Z4842 u76 76) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1612,(R Z5510 u96 96),Z1612,Z1612⟩,⟨(R u126 Z2393 126),Z6410,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3784,Z7435,(R u71 Z367 71)⟩,⟨Z1082,Z4965,Z1082,Z1082⟩,⟨Z1832,(R Z5619 u96 96),Z1832,Z1832⟩,⟨(R u20 Z2670 20),Z6765,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z552,(R Z4204 u96 96),Z7596,Z552⟩,⟨(R u121 Z1270 121),(R (R Z5240 u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6890,Z2897,Z2897⟩⟩,⟨⟨Z704,(R Z4665 u112 112),Z704,Z704⟩,⟨(R u20 Z1405 20),Z5388,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2213 u35 35),Z5958,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3339,Z7048,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,Z7078,(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R Z4750 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5426,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2250,Z6102,Z2250,Z2250⟩⟩,⟨⟨Z292,Z3616,Z7253,Z292⟩,⟨(R u20 Z973 20),(R Z4872 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1724,Z5557,Z1724,Z1724⟩,⟨(R u64 Z2464 64),Z6590,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z440,Z3840,Z7502,Z440⟩,⟨(R Z1128 u118 118),(R Z5014 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1874,(R Z5646 u96 96),Z1874,Z1874⟩,⟨Z2758,(R Z6804 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z620,(R Z4372 u96 96),Z7701,Z620⟩,⟨Z1326,(R Z5297 u112 112),Z1326,Z1326⟩,⟨Z2068,Z5783,Z2068,Z2068⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6922,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3447,Z7113,(R u1 Z40 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4796 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u126 Z1533 126),(R Z5457 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2268,Z6218,Z2268,Z2268⟩⟩,⟨⟨(R u71 Z318 71),Z3694,Z7307,(R u71 Z318 71)⟩,⟨(R u20 Z989 20),(R Z4901 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1752,(R Z5587 u96 96),Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z6717,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z3996 u76 76),(R Z7529 u116 116),(R Z487 u76 76)⟩,⟨(R u71 Z1167 71),Z5045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5671,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2846,Z6834,Z2846,Z2846⟩⟩,⟨⟨Z653,(R Z4436 u96 96),(R Z7757 u116 116),Z653⟩,⟨Z1365,Z5338,Z1365,Z1365⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5838 u112 112),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6955,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,Z7163,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z875 20),(R (R Z4828 u76 76) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1591,(R Z5490 u112 112),Z1591,Z1591⟩,⟨(R u109 Z2334 109),Z6350,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R u7 Z339 7),Z3752,Z7398,(R u7 Z339 7)⟩,⟨Z1056,Z4946,Z1056,Z1056⟩,⟨(R u99 Z1799 99),(R Z5605 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2620,Z6744,Z2620,Z2620⟩⟩,⟨⟨Z535,Z4064,Z7578,Z535⟩,⟨(R (R Z1229 u84 84) u96 96),Z5210,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨Z2868,(R Z6872 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z689,Z4504,Z689,Z689⟩,⟨(R Z1393 u123 123),Z5361,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2173,Z5855,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6993,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3568,Z7204,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z916 u84 84),(R Z4848 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u64 Z1626 64),(R Z5515 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2411,Z6434,Z2411,Z2411⟩⟩,⟨⟨Z386,Z3792,Z7445,Z386⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4979 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1836,(R Z5623 u96 96),Z1836,Z1836⟩,⟨Z2677,Z6782,Z2677,Z2677⟩⟩,⟨⟨Z556,Z4248,(R Z7610 u116 116),Z556⟩,⟨(R u121 Z1277 121),(R Z5244 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z5755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6895,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4716,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u20 Z1409 20),(R Z5400 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u99 Z2220 99),Z6010,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7064,(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R (R Z4738 u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5406,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u99 Z2230 99),Z6042,(R u99 Z2230 99),(R u99 Z2230 99)⟩⟩,⟨⟨Z247,Z3577,Z7216,Z247⟩,⟨Z943,(R Z4856 u76 76),Z943,Z943⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5520 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u109 Z2438 109),(R Z6526 u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u1 Z405 1),Z3808,(R Z7459 u116 116),(R u1 Z405 1)⟩,⟨Z1105,(R Z4986 u96 96),Z1105,Z1105⟩,⟨(R u99 Z1846 99),(R (R Z5635 u96 96) u112 112),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u20 Z2682 20),(R Z6791 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z561,Z4276,(R Z7630 u116 116),Z561⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5261 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2044,(R Z5769 u112 112),Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z7086,(R u65 Z29 65)⟩,⟨Z771,(R (R Z4777 u76 76) u112 112),Z771,Z771⟩,⟨Z1479,(R (R Z5436 u96 96) u112 112),Z1479,Z1479⟩,⟨Z2255,Z6130,Z2255,Z2255⟩⟩,⟨⟨Z297,Z3653,Z7266,Z297⟩,⟨(R u20 Z978 20),(R (R Z4884 u76 76) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1736,(R Z5569 u112 112),Z1736,Z1736⟩,⟨Z2507,Z6614,Z2507,Z2507⟩⟩,⟨⟨Z459,Z3862,Z7512,Z459⟩,⟨(R u7 Z1139 7),Z5020,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z1899 109),(R Z5651 u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6809,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z628,Z4400,Z7729,Z628⟩,⟨Z1338,Z5311,Z1338,Z1338⟩,⟨(R Z2078 u112 112),(R Z5796 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3020 57),Z6933,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R Z7126 u116 116),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z4801 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1546 126),Z5468,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2289 u112 112),Z6302,(R Z2289 u112 112),(R Z2289 u112 112)⟩⟩,⟨⟨(R u71 Z325 71),Z3712,Z7322,(R u71 Z325 71)⟩,⟨(R u20 Z996 20),Z4926,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1757,(R Z5593 u96 96),Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z6725,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4008 u76 76),Z7536,(R Z492 u76 76)⟩,⟨(R u71 Z1175 71),Z5193,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1957,(R Z5688 u112 112),Z1957,Z1957⟩,⟨Z2853,Z6844,Z2853,Z2853⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4456 u96 96),(R Z7774 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1372,(R (R Z5345 u96 96) u112 112),Z1372,Z1372⟩,⟨Z2136,(R Z5843 u112 112),Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z6972,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z163,Z3522,Z7173,Z163⟩,⟨Z897,(R (R Z4834 u76 76) u96 96),Z897,Z897⟩,⟨Z1598,Z5498,Z1598,Z1598⟩,⟨(R (R u109 Z2345 109) u125 125),Z6378,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3763,(R Z7409 u116 116),(R u7 Z344 7)⟩,⟨Z1072,Z4951,Z1072,Z1072⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5611 u96 96),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2652,Z6753,Z2652,Z2652⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4084,Z7588,(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5223,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,(R Z6883 u116 116),Z2875,Z2875⟩⟩,⟨⟨Z695,(R Z4593 u112 112),Z695,Z695⟩,⟨Z1398,Z5376,Z1398,Z1398⟩,⟨Z2186,Z5866,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7007 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7070,(R u1 Z9 1)⟩,⟨(R u71 Z736 71),(R Z4742 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5415,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2243,Z6062,Z2243,Z2243⟩⟩,⟨⟨Z270,Z3593,Z7222,Z270⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4862 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5535 u112 112),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u109 Z2443 109),Z6550,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u65 Z422 65),Z3824,Z7491,(R u65 Z422 65)⟩,⟨Z1113,(R Z4990 u96 96),Z1113,Z1113⟩,⟨(R u99 Z1853 99),(R Z5639 u96 96),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2719,Z6796,Z2719,Z2719⟩⟩,⟨⟨Z565,(R Z4320 u96 96),Z7639,Z565⟩,⟨(R (R Z1314 u30 30) u58 58),Z5273,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2053,(R Z5773 u112 112),Z2053,Z2053⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,Z7096,(R u65 Z33 65)⟩,⟨Z780,(R Z4784 u76 76),Z780,Z780⟩,⟨Z1487,(R Z5440 u96 96),Z1487,Z1487⟩,⟨Z2259,Z6158,Z2259,Z2259⟩⟩,⟨⟨(R u7 Z305 7),Z3668,(R Z7285 u116 116),(R u7 Z305 7)⟩,⟨(R u20 Z982 20),(R (R Z4888 u76 76) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1741,Z5576,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6690,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z472,Z3881,(R Z7520 u116 116),Z472⟩,⟨(R u7 Z1146 7),(R Z5038 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,Z5661,Z1920,Z1920⟩,⟨Z2826,Z6815,Z2826,Z2826⟩⟩,⟨⟨(R u109 Z635 109),(R Z4424 u96 96),Z7738,(R u109 Z635 109)⟩,⟨Z1346,Z5317,Z1346,Z1346⟩,⟨(R Z2082 u112 112),(R Z5800 u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3030 57),Z6940,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,Z7137,(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z4813 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1557,Z5472,Z1557,Z1557⟩,⟨(R (R Z2294 u76 76) u112 112),Z6318,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩⟩,⟨⟨(R u71 Z332 71),Z3718,Z7334,(R u71 Z332 71)⟩,⟨Z1044,Z4933,Z1044,Z1044⟩,⟨Z1761,(R Z5597 u96 96),Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),Z6732,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z514,(R (R Z4024 u76 76) u112 112),(R Z7555 u116 116),Z514⟩,⟨(R u20 Z1193 20),(R Z5201 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1965,(R Z5692 u112 112),Z1965,Z1965⟩,⟨Z2857,Z6851,Z2857,Z2857⟩⟩,⟨⟨Z680,(R Z4464 u96 96),Z7808,Z680⟩,⟨Z1379,(R Z5349 u96 96),Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5847 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3257,(R Z6980 u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3531,Z7191,(R (R Z190 u67 67) u84 84)⟩,⟨Z909,(R Z4838 u76 76),Z909,Z909⟩,⟨(R Z1603 u96 96),Z5506,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6394 u116 116),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3780,Z7418,(R u71 Z364 71)⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1829,(R Z5615 u96 96),Z1829,Z1829⟩,⟨Z2667,Z6760,Z2667,Z2667⟩⟩,⟨⟨Z549,Z4100,Z7593,Z549⟩,⟨(R u57 Z1248 57),(R Z5236 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),(R Z5734 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,Z6887,Z2884,Z2884⟩⟩,⟨⟨Z701,(R Z4655 u112 112),Z701,Z701⟩,⟨(R u20 Z1402 20),Z5380,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2196,Z5871,Z2196,Z2196⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,Z7074,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z4747 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1464,Z5422,Z1464,Z1464⟩,⟨Z2247,Z6086,Z2247,Z2247⟩⟩,⟨⟨Z287,Z3606,Z7243,Z287⟩,⟨(R Z969 u67 67),(R Z4867 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6570,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z430 65),Z3835,Z7498,(R u65 Z430 65)⟩,⟨(R Z1125 u118 118),Z4999,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1862,(R Z5643 u96 96),Z1862,Z1862⟩,⟨(R (R Z2743 u54 54) u61 61),Z6801,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z571,Z4360,(R Z7695 u116 116),Z571⟩,⟨Z1319,(R Z5292 u112 112),Z1319,Z1319⟩,⟨Z2057,Z5779,Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z6918,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R Z7105 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4790 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1497 u125 125),(R Z5447 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2264,Z6194,Z2264,Z2264⟩⟩,⟨⟨(R u7 Z315 7),Z3690,Z7297,(R u7 Z315 7)⟩,⟨(R u20 Z986 20),(R Z4893 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1749,Z5584,Z1749,Z1749⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z484,(R Z3983 u76 76),Z7526,Z484⟩,⟨(R u71 Z1161 71),Z5042,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨Z2836,(R Z6827 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u109 Z644 109),(R Z4432 u96 96),Z7743,(R u109 Z644 109)⟩,⟨Z1362,Z5325,Z1362,Z1362⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5809,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3034 57),Z6949,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z7147,(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R Z4824 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1566,Z5480,Z1566,Z1566⟩,⟨(R u109 Z2326 109),Z6338,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u7 Z336 7),Z3729,Z7342,(R u7 Z336 7)⟩,⟨Z1051,Z4938,Z1051,Z1051⟩,⟨(R u99 Z1793 99),(R Z5602 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2611 u118 118),Z6737,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z519,(R Z4044 u76 76),(R Z7566 u116 116),Z519⟩,⟨Z1206,Z5207,Z1206,Z1206⟩,⟨(R Z1974 u118 118),Z5696,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2862,Z6859,Z2862,Z2862⟩⟩,⟨⟨Z685,(R Z4485 u112 112),Z7845,Z685⟩,⟨(R Z1390 u123 123),Z5354,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2164,(R Z5851 u112 112),Z2164,Z2164⟩,⟨(R (R Z3261 u125 125) u128 128),Z6988,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3563,Z7198,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z913 u84 84),(R Z4843 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1614,(R Z5511 u96 96),Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z6418,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3786,Z7439,(R u71 Z368 71)⟩,⟨Z1088,(R Z4966 u96 96),Z1088,Z1088⟩,⟨Z1833,(R Z5620 u96 96),Z1833,Z1833⟩,⟨(R u20 Z2673 20),Z6767,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z553,(R Z4227 u112 112),Z7600,Z553⟩,⟨(R u121 Z1271 121),(R Z5241 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2019 71),Z5744,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,Z6891,Z2914,Z2914⟩⟩,⟨⟨Z705,(R Z4667 u112 112),Z705,Z705⟩,⟨Z1406,(R Z5397 u112 112),Z1406,Z1406⟩,⟨Z2216,Z5970,Z2216,Z2216⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7080 u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R Z4768 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5429,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2251,Z6110,Z2251,Z2251⟩⟩,⟨⟨Z293,Z3620,(R Z7255 u116 116),Z293⟩,⟨(R u20 Z974 20),(R Z4873 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1726,Z5558,Z1726,Z1726⟩,⟨(R u64 Z2471 64),(R Z6594 u116 116),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z450,Z3841,Z7503,Z450⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨(R Z1893 u45 45),(R Z5647 u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2761,Z6805,Z2761,Z2761⟩⟩,⟨⟨(R Z621 u45 45),Z4380,(R Z7703 u116 116),(R Z621 u45 45)⟩,⟨Z1328,Z5301,Z1328,Z1328⟩,⟨Z2069,Z5784,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6923,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,(R Z7116 u116 116),(R u1 Z41 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4797 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u126 Z1535 126),Z5462,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2270,Z6238,Z2270,Z2270⟩⟩,⟨⟨(R u71 Z320 71),Z3696,Z7310,(R u71 Z320 71)⟩,⟨(R u20 Z990 20),(R Z4902 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1753,(R Z5588 u96 96),Z1753,Z1753⟩,⟨(R u121 Z2551 121),Z6718,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z3997 u76 76) u96 96),Z7530,(R Z488 u76 76)⟩,⟨(R u71 Z1169 71),Z5047,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,(R Z5673 u112 112),Z1951,Z1951⟩,⟨Z2848,Z6835,Z2848,Z2848⟩⟩,⟨⟨Z654,(R (R Z4441 u96 96) u112 112),(R Z7761 u116 116),Z654⟩,⟨Z1366,(R Z5340 u96 96),Z1366,Z1366⟩,⟨(R u121 Z2123 121),(R Z5839 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6957 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,Z7164,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z877 20),(R (R Z4829 u76 76) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1592,(R Z5491 u112 112),Z1592,Z1592⟩,⟨(R u109 Z2336 109),Z6354,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u7 Z340 7),Z3753,Z7400,(R u7 Z340 7)⟩,⟨Z1058,Z4947,Z1058,Z1058⟩,⟨(R u99 Z1802 99),(R Z5606 u96 96),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2634 u35 35),(R Z6746 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z538,Z4068,Z7579,Z538⟩,⟨(R (R Z1230 u84 84) u96 96),Z5212,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u7 Z1981 7),Z5705,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z6874,Z2869,Z2869⟩⟩,⟨⟨Z690,Z4532,Z690,Z690⟩,⟨Z1394,(R Z5366 u112 112),Z1394,Z1394⟩,⟨Z2175,Z5858,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6995,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3569,Z7205,(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R Z4849 u76 76),Z917,Z917⟩,⟨(R Z1627 u30 30),(R Z5516 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2422 u45 45),(R Z6442 u116 116),(R Z2422 u45 45),(R Z2422 u45 45)⟩⟩,⟨⟨Z387,Z3801,Z7448,Z387⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4981 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1837,(R Z5624 u96 96),Z1837,Z1837⟩,⟨Z2678,Z6783,Z2678,Z2678⟩⟩,⟨⟨Z557,Z4260,(R Z7621 u116 116),Z557⟩,⟨(R u121 Z1279 121),(R Z5245 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5758,Z2030,Z2030⟩,⟨(R (R Z2929 u116 116) u128 128),Z6896,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4734 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u20 Z1411 20),(R Z5401 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2222,(R Z6022 u116 116),Z2222,Z2222⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z7066 u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z4739 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5407,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u99 Z2233 99),Z6046,(R u99 Z2233 99),(R u99 Z2233 99)⟩⟩,⟨⟨Z267,Z3579,Z7217,Z267⟩,⟨Z954,(R Z4857 u76 76),Z954,Z954⟩,⟨(R u65 Z1692 65),Z5523,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2439 109),Z6534,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u65 Z415 65),Z3809,(R Z7486 u116 116),(R u65 Z415 65)⟩,⟨Z1107,(R Z4987 u96 96),Z1107,Z1107⟩,⟨(R u99 Z1848 99),(R (R Z5636 u96 96) u112 112),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u20 Z2684 20),Z6793,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z562,(R Z4288 u112 112),(R Z7632 u116 116),Z562⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5270 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2047,(R Z5770 u112 112),Z2047,Z2047⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,Z7089,(R u65 Z30 65)⟩,⟨Z774,(R Z4778 u76 76),Z774,Z774⟩,⟨Z1481,(R Z5437 u96 96),Z1481,Z1481⟩,⟨Z2256,Z6134,Z2256,Z2256⟩⟩,⟨⟨Z298,Z3661,Z7267,Z298⟩,⟨(R u20 Z979 20),(R (R Z4885 u76 76) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1738,(R Z5570 u112 112),Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R Z6622 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z461,Z3866,Z7513,Z461⟩,⟨(R u7 Z1141 7),(R Z5022 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u109 Z1902 109),(R Z5652 u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6812,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u109 Z629 109),Z4412,(R Z7732 u116 116),(R u109 Z629 109)⟩,⟨Z1339,Z5312,Z1339,Z1339⟩,⟨Z2079,(R Z5797 u112 112),Z2079,Z2079⟩,⟨(R u57 Z3021 57),Z6934,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,Z7128,(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R (R Z4806 u76 76) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1547 u96 96),Z5469,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6306,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩⟩,⟨⟨(R u71 Z326 71),Z3713,Z7326,(R u71 Z326 71)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1758,(R Z5594 u96 96),Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),Z6726,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z493,(R Z4012 u76 76),(R Z7537 u116 116),Z493⟩,⟨Z1182,(R Z5195 u96 96),Z1182,Z1182⟩,⟨Z1959,(R Z5689 u112 112),Z1959,Z1959⟩,⟨Z2854,(R Z6846 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4459 u96 96),(R Z7789 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1373,(R Z5346 u96 96),Z1373,Z1373⟩,⟨Z2145,(R Z5844 u112 112),Z2145,Z2145⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6973,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z180,Z3524,Z7179,Z180⟩,⟨Z899,(R (R Z4835 u76 76) u96 96),Z899,Z899⟩,⟨(R Z1600 u96 96),Z5501,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6382,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3775,Z7412,(R u71 Z361 71)⟩,⟨Z1073,Z4952,Z1073,Z1073⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5612 u96 96),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6754,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R Z545 u67 67),Z4088,Z7589,(R Z545 u67 67)⟩,⟨Z1235,(R Z5228 u112 112),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5722,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,Z6884,Z2876,Z2876⟩⟩,⟨⟨Z696,(R Z4595 u112 112),Z696,Z696⟩,⟨(R u20 Z1399 20),Z5377,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2187,Z5867,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7037,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z7071,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),(R (R Z4744 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5417,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2244,Z6070,Z2244,Z2244⟩⟩,⟨⟨Z272,Z3594,Z7223,Z272⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4864 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5540,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2444,Z6554,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z424 65),Z3825,Z7492,(R u65 Z424 65)⟩,⟨Z1114,(R Z4995 u112 112),Z1114,Z1114⟩,⟨Z1855,(R Z5640 u96 96),Z1855,Z1855⟩,⟨Z2735,Z6797,Z2735,Z2735⟩⟩,⟨⟨Z566,(R Z4343 u112 112),(R Z7641 u116 116),Z566⟩,⟨Z1315,Z5274,Z1315,Z1315⟩,⟨Z2054,Z5774,Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z6909,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3437,Z7097,(R (R u65 Z34 65) u67 67)⟩,⟨Z782,(R (R Z4786 u76 76) u96 96),Z782,Z782⟩,⟨Z1490,(R Z5441 u96 96),Z1490,Z1490⟩,⟨Z2260,(R Z6162 u116 116),Z2260,Z2260⟩⟩,⟨⟨(R u7 Z308 7),Z3670,Z7293,(R u7 Z308 7)⟩,⟨(R u20 Z983 20),(R Z4889 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1743,Z5579,Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z6698,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z473,Z3898,Z7521,Z473⟩,⟨(R u7 Z1148 7),(R Z5039 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨Z2827,(R Z6816 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z637,(R Z4427 u96 96),(R Z7739 u116 116),Z637⟩,⟨Z1347,(R Z5320 u112 112),Z1347,Z1347⟩,⟨Z2083,(R Z5801 u112 112),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6942,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,Z7141,(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R Z4814 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1558,(R Z5474 u112 112),Z1558,Z1558⟩,⟨(R u109 Z2322 109),Z6326,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3725,Z7337,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1046,Z4935,Z1046,Z1046⟩,⟨Z1762,(R Z5598 u96 96),Z1762,Z1762⟩,⟨Z2596,Z6733,Z2596,Z2596⟩⟩,⟨⟨Z515,(R Z4035 u76 76),(R Z7559 u116 116),Z515⟩,⟨(R u20 Z1195 20),Z5204,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1968,Z5693,Z1968,Z1968⟩,⟨Z2858,(R Z6854 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z681,(R Z4467 u96 96),(R Z7810 u116 116),Z681⟩,⟨Z1381,(R Z5350 u96 96),Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5848 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6982,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3533,Z7192,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z910,(R Z4839 u76 76),Z910,Z910⟩,⟨(R Z1604 u96 96),Z5508,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6398,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z3782,(R Z7421 u116 116),(R u71 Z365 71)⟩,⟨Z1077,Z4962,Z1077,Z1077⟩,⟨Z1830,(R Z5616 u96 96),Z1830,Z1830⟩,⟨Z2668,(R Z6762 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z550,Z4116,Z7594,Z550⟩,⟨(R u121 Z1265 121),(R Z5237 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),(R Z5736 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,Z6888,Z2885,Z2885⟩⟩,⟨⟨Z702,(R Z4663 u112 112),Z702,Z702⟩,⟨(R u20 Z1403 20),Z5381,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2210 u35 35),Z5872,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3328,Z7043,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7076,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z4748 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5424 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,Z6090,Z2248,Z2248⟩⟩,⟨⟨Z288,Z3611,(R Z7246 u116 116),Z288⟩,⟨(R u20 Z971 20),(R (R Z4869 u76 76) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨Z2461,Z6582,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R Z7499 u116 116),(R u65 Z431 65)⟩,⟨(R Z1126 u118 118),Z5000,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1870 u116 116),(R Z5644 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6802,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z572,Z4364,Z7697,Z572⟩,⟨Z1322,(R Z5295 u112 112),Z1322,Z1322⟩,⟨Z2059,Z5780,Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7107,(R u1 Z38 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z4792 u76 76) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1498 u125 125),Z5448,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2266,Z6202,Z2266,Z2266⟩⟩,⟨⟨(R u7 Z316 7),Z3691,Z7298,(R u7 Z316 7)⟩,⟨(R u20 Z987 20),(R Z4895 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1750,Z5585,Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6715,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z485,(R Z3988 u76 76),Z7527,Z485⟩,⟨(R u71 Z1163 71),Z5043,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1937,Z5668,Z1937,Z1937⟩,⟨Z2839,Z6829,Z2839,Z2839⟩⟩,⟨⟨Z646,(R Z4433 u96 96),(R Z7746 u116 116),Z646⟩,⟨Z1363,(R Z5327 u96 96),Z1363,Z1363⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6950,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z7158,Z87⟩,⟨Z859,(R Z4825 u76 76),Z859,Z859⟩,⟨Z1574,(R Z5488 u112 112),Z1574,Z1574⟩,⟨(R u109 Z2330 109),(R Z6342 u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨(R u7 Z337 7),Z3732,Z7347,(R u7 Z337 7)⟩,⟨Z1053,(R Z4939 u96 96),Z1053,Z1053⟩,⟨(R u99 Z1794 99),(R Z5603 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6738,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z531,(R Z4047 u76 76),Z7568,Z531⟩,⟨Z1212,Z5208,Z1212,Z1212⟩,⟨(R Z1975 u118 118),Z5699,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2865,(R Z6861 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z686,(R Z4487 u112 112),(R Z7851 u116 116),Z686⟩,⟨(R Z1391 u123 123),(R Z5356 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2166,(R Z5852 u112 112),Z2166,Z2166⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6990 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3564,(R Z7200 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z914 u84 84),(R Z4846 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u64 Z1616 64),(R Z5512 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2401,Z6426,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z369 71),Z3787,(R Z7442 u116 116),(R u71 Z369 71)⟩,⟨(R Z1097 u30 30),(R Z4972 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1834,(R Z5621 u96 96),Z1834,Z1834⟩,⟨(R u20 Z2675 20),Z6779,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z554,(R Z4228 u112 112),Z7601,Z554⟩,⟨(R u121 Z1274 121),(R Z5242 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5750,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6892,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4668 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1407,(R Z5398 u112 112),Z1407,Z1407⟩,⟨(R u99 Z2217 99),Z5990,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3352,(R Z7051 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,Z7082,(R u65 Z22 65)⟩,⟨Z754,(R (R Z4771 u76 76) u96 96),Z754,Z754⟩,⟨Z1475,(R Z5431 u96 96),Z1475,Z1475⟩,⟨Z2252,Z6114,Z2252,Z2252⟩⟩,⟨⟨Z294,Z3633,Z7257,Z294⟩,⟨(R u20 Z975 20),(R Z4874 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1729,(R Z5566 u112 112),Z1729,Z1729⟩,⟨Z2472,Z6598,Z2472,Z2472⟩⟩,⟨⟨Z452,Z3854,Z7507,Z452⟩,⟨(R u7 Z1132 7),Z5017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1894,(R Z5648 u96 96),Z1894,Z1894⟩,⟨Z2764,Z6806,Z2764,Z2764⟩⟩,⟨⟨(R Z624 u45 45),Z4384,Z7723,(R Z624 u45 45)⟩,⟨Z1331,Z5302,Z1331,Z1331⟩,⟨Z2072,Z5786,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6926,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7118,(R u1 Z42 1)⟩,⟨Z811,(R Z4798 u76 76),Z811,Z811⟩,⟨(R u126 Z1536 126),Z5464,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2271,Z6262,Z2271,Z2271⟩⟩,⟨⟨(R u71 Z321 71),Z3707,Z7314,(R u71 Z321 71)⟩,⟨(R u20 Z992 20),Z4921,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1754,(R Z5589 u96 96),Z1754,Z1754⟩,⟨Z2556,Z6719,Z2556,Z2556⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z3999 u76 76) u96 96),Z7531,(R Z489 u76 76)⟩,⟨(R u71 Z1171 71),Z5052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1952,Z5674,Z1952,Z1952⟩,⟨Z2850,(R Z6837 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z657,(R (R Z4443 u96 96) u112 112),(R Z7764 u116 116),Z657⟩,⟨Z1368,(R Z5341 u96 96),Z1368,Z1368⟩,⟨(R u121 Z2125 121),(R Z5840 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6960,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z7165 u116 116),Z141⟩,⟨(R u20 Z879 20),(R (R (R Z4831 u76 76) u96 96) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1594,(R Z5492 u112 112),Z1594,Z1594⟩,⟨(R u109 Z2339 109),Z6362,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u7 Z341 7),Z3754,Z7401,(R u7 Z341 7)⟩,⟨Z1060,Z4948,Z1060,Z1060⟩,⟨(R u99 Z1805 99),(R Z5607 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2635,Z6749,Z2635,Z2635⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4071 u96 96),Z7583,(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1231 u84 84),Z5216,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1986 7),Z5707,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,(R Z6876 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z691,Z4548,Z691,Z691⟩,⟨Z1395,Z5367,Z1395,Z1395⟩,⟨Z2177,Z5860,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6996,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3570,Z7206,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z922 20),(R (R Z4852 u76 76) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1659,(R Z5517 u96 96),Z1659,Z1659⟩,⟨(R Z2423 u45 45),Z6446,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u1 Z389 1),Z3803,Z7449,(R u1 Z389 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4982 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1838,(R (R Z5632 u96 96) u112 112),Z1838,Z1838⟩,⟨(R u20 Z2679 20),Z6784,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z558,(R Z4263 u96 96),Z7623,Z558⟩,⟨(R u121 Z1280 121),(R Z5246 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5759,Z2038,Z2038⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6897,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4735 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u20 Z1412 20),(R Z5402 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u99 Z2224 99),Z6030,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z7068,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4740 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5408,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2238 u123 123),Z6050,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨Z268,Z3589,Z7218,Z268⟩,⟨Z958,(R Z4859 u76 76),Z958,Z958⟩,⟨(R u65 Z1694 65),(R Z5525 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2440 109),Z6538,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u65 Z418 65),Z3818,(R Z7488 u116 116),(R u65 Z418 65)⟩,⟨Z1108,(R Z4988 u96 96),Z1108,Z1108⟩,⟨(R u99 Z1849 99),(R (R Z5637 u96 96) u112 112),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u20 Z2685 20),Z6794,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z563,Z4308,Z7634,Z563⟩,⟨(R Z1312 u58 58),Z5271,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2048,(R Z5771 u112 112),Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z6902,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z7090,(R u65 Z31 65)⟩,⟨Z777,(R Z4781 u76 76),Z777,Z777⟩,⟨Z1484,(R Z5438 u96 96),Z1484,Z1484⟩,⟨Z2257,Z6138,Z2257,Z2257⟩⟩,⟨⟨(R u7 Z302 7),Z3663,(R Z7270 u116 116),(R u7 Z302 7)⟩,⟨(R u20 Z980 20),(R (R Z4886 u76 76) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1739,(R Z5571 u112 112),Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z6666 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z462,Z3868,Z7517,Z462⟩,⟨(R u7 Z1143 7),(R Z5036 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z1905 109),(R Z5656 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2771 u125 125),Z6813,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z631,Z4416,Z7736,Z631⟩,⟨Z1340,(R Z5314 u96 96),Z1340,Z1340⟩,⟨(R Z2080 u112 112),(R Z5798 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3022 57),Z6936,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,Z7133,(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R Z4811 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u112 112),Z6310,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩⟩,⟨⟨(R u71 Z330 71),Z3715,Z7332,(R u71 Z330 71)⟩,⟨Z1030,(R Z4930 u112 112),Z1030,Z1030⟩,⟨Z1759,(R Z5595 u96 96),Z1759,Z1759⟩,⟨(R Z2584 u58 58),(R Z6729 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z503,(R (R Z4021 u76 76) u112 112),Z7541,Z503⟩,⟨(R u20 Z1183 20),Z5196,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1961,(R Z5690 u112 112),Z1961,Z1961⟩,⟨Z2855,Z6847,Z2855,Z2855⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4460 u96 96),(R Z7792 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1375,(R Z5347 u96 96),Z1375,Z1375⟩,⟨Z2151,(R Z5845 u112 112),Z2151,Z2151⟩,⟨Z3211,Z6976,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3525,Z7188,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z907,(R (R Z4836 u76 76) u96 96),Z907,Z907⟩,⟨(R Z1601 u96 96),Z5502,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6386,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3776,Z7413,(R u71 Z362 71)⟩,⟨Z1074,(R Z4953 u96 96),Z1074,Z1074⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5613 u96 96),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6755,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z547,(R Z4095 u112 112),Z7591,Z547⟩,⟨(R u57 Z1239 57),Z5234,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5723,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,Z6885,Z2877,Z2877⟩⟩,⟨⟨Z699,(R Z4596 u112 112),Z699,Z699⟩,⟨Z1400,Z5378,Z1400,Z1400⟩,⟨Z2188,Z5868,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7038,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z7072,(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z4745 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨Z2245,Z6078,Z2245,Z2245⟩⟩,⟨⟨Z285,Z3595,(R Z7225 u116 116),Z285⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4865 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5544 u112 112),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2446,Z6558,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z427 65),Z3830,Z7496,(R u65 Z427 65)⟩,⟨Z1119,Z4996,Z1119,Z1119⟩,⟨Z1857,(R Z5641 u96 96),Z1857,Z1857⟩,⟨(R (R Z2740 u54 54) u61 61),Z6798,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z569,(R Z4344 u112 112),(R Z7650 u116 116),Z569⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2055,Z5775,Z2055,Z2055⟩,⟨(R u121 Z2952 121),Z6911,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z7098,Z35⟩,⟨Z783,(R Z4787 u76 76),Z783,Z783⟩,⟨(R Z1495 u125 125),(R Z5442 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2261,Z6174,Z2261,Z2261⟩⟩,⟨⟨(R u7 Z310 7),Z3677,Z7294,(R u7 Z310 7)⟩,⟨(R u20 Z984 20),(R Z4891 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1744,Z5580,Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z6702 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z476,(R Z3973 u76 76),Z7522,Z476⟩,⟨(R u7 Z1149 7),(R Z5040 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z5663,Z1925,Z1925⟩,⟨Z2830,Z6817,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z638 109),(R Z4428 u96 96),Z7740,(R u109 Z638 109)⟩,⟨Z1349,Z5321,Z1349,Z1349⟩,⟨(R u57 Z2086 57),Z5805,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6944 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7143 u116 116),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R Z4817 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1560,Z5476,Z1560,Z1560⟩,⟨(R u109 Z2323 109),Z6330,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z334,Z3726,Z7338,Z334⟩,⟨Z1047,Z4936,Z1047,Z1047⟩,⟨Z1763,(R Z5599 u96 96),Z1763,Z1763⟩,⟨(R (R Z2607 u116 116) u118 118),Z6734,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z517,(R Z4036 u76 76),(R Z7562 u116 116),Z517⟩,⟨Z1197,Z5205,Z1197,Z1197⟩,⟨(R Z1971 u118 118),Z5694,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨Z683,(R Z4468 u96 96),(R Z7813 u116 116),Z683⟩,⟨Z1384,(R Z5351 u96 96),Z1384,Z1384⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5849 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6983,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3534,Z7193,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z911 u84 84),(R Z4840 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1605,(R Z5509 u96 96),Z1605,Z1605⟩,⟨(R u126 Z2391 126),Z6402,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3783,Z7434,(R u71 Z366 71)⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨Z1831,(R (R Z5618 u96 96) u112 112),Z1831,Z1831⟩,⟨Z2669,Z6764,Z2669,Z2669⟩⟩,⟨⟨Z551,(R Z4203 u96 96),(R Z7595 u116 116),Z551⟩,⟨(R u121 Z1268 121),(R Z5238 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5737 u112 112),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨Z703,(R Z4664 u112 112),Z703,Z703⟩,⟨Z1404,(R Z5383 u112 112),Z1404,Z1404⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z3337,Z7044,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7077,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4749 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5425,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2249,(R Z6094 u116 116),Z2249,Z2249⟩⟩,⟨⟨Z289,Z3613,Z7248,Z289⟩,⟨(R u20 Z972 20),(R Z4870 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1723,(R Z5552 u112 112),Z1723,Z1723⟩,⟨Z2463,Z6586,Z2463,Z2463⟩⟩,⟨⟨Z436,Z3839,Z7500,Z436⟩,⟨(R Z1127 u118 118),(R Z5005 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1871,(R Z5645 u96 96),Z1871,Z1871⟩,⟨Z2757,Z6803,Z2757,Z2757⟩⟩,⟨⟨Z599,(R Z4371 u96 96),Z7700,Z599⟩,⟨Z1325,(R Z5296 u112 112),Z1325,Z1325⟩,⟨Z2062,Z5781,Z2062,Z2062⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,Z7108,(R u1 Z39 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4793 u76 76),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1499 u125 125),Z5453,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2267,Z6214,Z2267,Z2267⟩⟩,⟨⟨(R u7 Z317 7),Z3692,Z7303,(R u7 Z317 7)⟩,⟨(R u20 Z988 20),(R Z4896 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R u121 Z2548 121),Z6716,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z486,(R Z3992 u76 76),Z7528,Z486⟩,⟨(R u71 Z1165 71),Z5044,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5670,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2843,Z6830,Z2843,Z2843⟩⟩,⟨⟨Z652,(R Z4435 u96 96),Z7754,Z652⟩,⟨Z1364,(R Z5333 u112 112),Z1364,Z1364⟩,⟨(R u121 Z2119 121),Z5815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3095 u58 58),Z6954,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,(R Z7161 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R (R Z4826 u76 76) u96 96),Z864,Z864⟩,⟨Z1590,(R Z5489 u112 112),Z1590,Z1590⟩,⟨(R u109 Z2332 109),Z6346,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨(R u7 Z338 7),Z3750,(R Z7360 u116 116),(R u7 Z338 7)⟩,⟨Z1054,(R Z4945 u112 112),Z1054,Z1054⟩,⟨(R u99 Z1797 99),(R Z5604 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2613,Z6743,Z2613,Z2613⟩⟩,⟨⟨Z532,Z4060,(R Z7576 u116 116),Z532⟩,⟨Z1224,(R Z5209 u96 96),Z1224,Z1224⟩,⟨(R Z1976 u118 118),Z5700,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2866,Z6869,Z2866,Z2866⟩⟩,⟨⟨Z687,(R Z4488 u112 112),Z687,Z687⟩,⟨(R Z1392 u123 123),Z5357,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2171,Z5854,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6992,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3566,Z7202,(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z4847 u76 76),Z915,Z915⟩,⟨Z1623,(R (R Z5514 u96 96) u112 112),Z1623,Z1623⟩,⟨Z2407,Z6430,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z370 71),Z3789,Z7444,(R u71 Z370 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4978,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1835,(R Z5622 u96 96),Z1835,Z1835⟩,⟨(R u20 Z2676 20),Z6780,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z555,Z4232,(R Z7603 u116 116),Z555⟩,⟨(R u121 Z1276 121),(R Z5243 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5754 u112 112),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6893,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4671 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u20 Z1408 20),(R Z5399 u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2219,Z5998,Z2219,Z2219⟩,⟨Z3353,Z7053,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z7083,(R u65 Z23 65)⟩,⟨Z758,(R Z4772 u76 76),Z758,Z758⟩,⟨Z1476,(R Z5433 u96 96),Z1476,Z1476⟩,⟨Z2253,Z6118,Z2253,Z2253⟩⟩,⟨⟨Z295,Z3635,Z7261,Z295⟩,⟨(R u20 Z976 20),(R Z4875 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1734,(R Z5567 u112 112),Z1734,Z1734⟩,⟨(R u64 Z2473 64),Z6606,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z453,Z3859,Z7508,Z453⟩,⟨(R u7 Z1135 7),Z5018,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1895 u45 45),(R Z5649 u96 96),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6807,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z625 u45 45),Z4388,(R Z7725 u116 116),(R Z625 u45 45)⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨Z2075,Z5787,Z2075,Z2075⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6928,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z7119,(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z4799 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1544 126),(R Z5466 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2276,Z6294,Z2276,Z2276⟩⟩,⟨⟨(R u71 Z322 71),Z3708,(R Z7318 u116 116),(R u71 Z322 71)⟩,⟨(R u20 Z994 20),(R Z4924 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1755,(R (R Z5591 u96 96) u112 112),Z1755,Z1755⟩,⟨Z2560,Z6720,Z2560,Z2560⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4000 u76 76) u96 96),Z7534,(R Z490 u76 76)⟩,⟨(R u71 Z1172 71),Z5054,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨Z2851,Z6838,Z2851,Z2851⟩⟩,⟨⟨Z663,(R (R Z4444 u96 96) u112 112),(R Z7766 u116 116),Z663⟩,⟨Z1369,(R Z5342 u96 96),Z1369,Z1369⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5841 u112 112),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3205 126),Z6961,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3519,(R Z7170 u116 116),(R u20 Z158 20)⟩,⟨Z882,(R (R Z4832 u76 76) u96 96),Z882,Z882⟩,⟨Z1595,(R Z5493 u112 112),Z1595,Z1595⟩,⟨(R (R u109 Z2342 109) u125 125),Z6366,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3756,Z7406,(R u7 Z342 7)⟩,⟨Z1067,Z4949,Z1067,Z1067⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5608 u96 96),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2637 u35 35),Z6750,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4072 u96 96),Z7584,(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1232 u96 96),Z5221,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u7 Z1987 7),(R Z5710 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,(R Z6879 u116 116),Z2873,Z2873⟩⟩,⟨⟨Z692,(R Z4564 u112 112),Z692,Z692⟩,⟨(R u20 Z1396 20),Z5371,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2183,Z5861,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6997,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3572,Z7210,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z924 20),(R Z4853 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u1 Z1666 1),(R Z5518 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u45 45),Z6494,(R Z2425 u45 45),(R Z2425 u45 45)⟩⟩,⟨⟨(R u1 Z392 1),Z3805,(R Z7451 u116 116),(R u1 Z392 1)⟩,⟨Z1103,(R (R Z4984 u96 96) u112 112),Z1103,Z1103⟩,⟨Z1844,(R (R Z5633 u96 96) u112 112),Z1844,Z1844⟩,⟨Z2680,Z6788,Z2680,Z2680⟩⟩,⟨⟨Z559,(R Z4264 u96 96),(R Z7625 u116 116),Z559⟩,⟨Z1282,Z5249,Z1282,Z1282⟩,⟨Z2041,Z5760,Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4736 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u20 Z1414 20),Z5404,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u99 Z2226 99),Z6034,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3373,Z7058,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40705 ok40705)
