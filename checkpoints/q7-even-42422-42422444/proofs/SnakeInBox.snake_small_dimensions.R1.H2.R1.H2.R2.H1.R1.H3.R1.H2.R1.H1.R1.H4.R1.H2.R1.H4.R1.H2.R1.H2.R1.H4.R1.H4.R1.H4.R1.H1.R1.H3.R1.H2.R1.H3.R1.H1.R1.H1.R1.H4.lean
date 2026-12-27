import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212171) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 810742494416699432) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 1026937271729553492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876169) (lf 7453250300183650320406) (lf 1876169) (lf 1876169))) (node (node (lf 614411) (lf 1117015862219309152) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 7379508371979579588652) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 7231817306008113594376) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 96762392346656) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 136351522422836) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 666609712812425228) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 8781478932684030279718) (lf 3277089) (lf 3277089))) (node (node (lf 10537361557) (lf 125358687682646) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 7527172407557188288576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245099679) (lf 5682272796012252938260) (lf 122610245099679) (lf 122610245099679)) (lf 3260753))) (node (node (node (lf 1597573) (lf 1138814) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 981883680853491752) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1008926171754922074) (lf 1646665) (lf 1646665)) (node (lf 129207784521898) (lf 972859988790345750) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6346382602072256233604) (lf 109961632350236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 9150503889449974857772) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 6789140484234552836104) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 112162668904506) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 9150422830154240180278) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 675616915288408076) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326251) (lf 828755795293700138) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 128658162139236) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 1053947874377547840) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 81369229426708) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 94567329153068) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 918844280247222312) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 1117021358905032810) (lf 14564270217) (lf 14564270217)) (node (lf 974947) (lf 6789149501329412243482) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 13422362664) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 7379517383576880857140) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 6789167505832317108232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 128655746220096) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 8486466144289054965814) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224275482) (lf 882782497342226444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473719) (lf 972874282441506864) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272048) (lf 1008916276150272072) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 7969759133148945661972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301))) (node (node (node (lf 1122313) (lf 1026926274868150283) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 981902372551442472) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 6493920521460625080328) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 792723697592205344) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869908) (lf 7896107282434980642868) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12618104422856315822162) (lf 7231979435594699227144) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3227927) (lf 8781623046772594769956) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 123158993305676) (lf 102815008776339) (lf 102815008776339)) (node (lf 136352328261812) (lf 7896107285733515526202) (lf 136352328261812) (lf 136352328261812)) (node (lf 1745053) (lf 7969759128750899150860) (lf 1745053) (lf 1745053)) (node (lf 3227973) (lf 999900278654894136) (lf 3227973) (lf 3227973))) (node (node (lf 99517413499043) (lf 864776898818342940) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6051225692985136201750) (lf 16040911015) (lf 16040911015)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 12214951990) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 954857684640038952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167501956) (lf 1117009264277127252) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925227) (lf 828744800177422358) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 125353654730852) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8264952087519248678956) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 765686706262507528) (lf 14966972619) (lf 14966972619)) (node (lf 16711884985) (lf 909828284765110304) (lf 16711884985) (lf 16711884985))) (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 8412724202890844700724) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 6493920523659648335884) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309861) (lf 8781505954281794551846) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 123159932829786) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 9150503900445091135552) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 6272586620770541846548) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1053928084040663068) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 837769590141796392) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933703852041) (lf 1117012562812010586) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 765696601867157530) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 119857237147676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 8265123224305089069100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 7969732104954111623176) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163))) (node (node (lf 954862087049461892) (lf 125356808634426) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 6493947545257412608012) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 8781505956480817807402) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 136354877866086) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084410014100092207262) (lf 954873080621727816) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772459235) (lf 6789140490831622602772) (lf 15772459235) (lf 15772459235)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 864791188308672519) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 1026930672914726952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 6124949611188743929864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 6789167515727921758234) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 14630469672) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 14564368595) (lf 8781415865796572561416) (lf 14564368595) (lf 14564368595)) (node (lf 3162383) (lf 7969822192339821985828) (lf 3162383) (lf 3162383))) (node (node (lf 117659959222418) (lf 116561655005256) (lf 117659959222418) (lf 117659959222418)) (node (lf 11511056563710617616424) (lf 8412724203990356328502) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14698504347) (lf 6272631652368769122316) (lf 14698504347) (lf 14698504347)) (node (lf 3277113) (lf 7453340390867895566392) (lf 3277113) (lf 3277113))) (node (node (lf 12013887651) (lf 6863008536317934354460) (lf 12013887651) (lf 12013887651)) (node (lf 12953518256) (lf 8265096220299510841420) (lf 12953518256) (lf 12953518256)) (node (lf 15369789605) (lf 7010591491709087449108) (lf 15369789605) (lf 15369789605)) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 963880277192015879) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1035947767908483112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104516) (lf 7969660047360073564168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523800663) (lf 909817289648668704) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 11543756844) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 8043699249423435006004) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054551) (lf 882780299124572168) (lf 14967054551) (lf 14967054551)) (node (lf 3162395) (lf 7010528451209908797478) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 136353133035596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629402) (lf 9150503897146556252218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 7010591487311040937996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 909831583702794302) (lf 3490121) (lf 3490121))) (node (node (lf 125906229502117) (lf 7896161312436369653788) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1117004866230616140) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 8191048005539336503318) (lf 16040911075) (lf 16040911075)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 1035922479140667432) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430101699) (lf 8412724221582542372950) (lf 14430101699) (lf 14430101699)) (node (lf 1630361895557480490) (lf 7969849206241004863510) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 128651317035019) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 882780298318970888) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 107757508788256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981046450943836164) (lf 119858981978166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 1035926878798266420) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 7453151215494289850380) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 909818389563260966) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 954868682575216704) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 693635711844433940) (lf 53332690018385) (lf 53332690018385)) (lf 3539285))) (node (node (node (lf 1089541) (lf 112159514787880) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218129416) (lf 1116992771199516712) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646789) (lf 1035951068054077536) (lf 1646789) (lf 1646789)) (node (lf 16040943823) (lf 84667764310042) (lf 16040943823) (lf 16040943823))) (node (node (lf 385035) (lf 128653330300956) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 1008900882987483180) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 6494001586253917896712) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761))) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638600) (lf 7453178237092054122508) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3375413) (lf 828759093828583472) (lf 3375413) (lf 3375413))) (node (node (lf 10625756967207516225552) (lf 16644030584) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144030826654) (lf 8634040106774604464200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 8191093040436098662420) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 1116992771199516683) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 981896874993221672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 7453115184498247565320) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 828746999200677914) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 15704342568) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7969786148149640167432) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 882795692287361060) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 1008906380545622070) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843419) (lf 6789149493632830849036) (lf 1843419) (lf 1843419)) (node (lf 3162431) (lf 7453367412465659838520) (lf 3162431) (lf 3162431))) (node (node (lf 29139809902627) (lf 7896026204447548293148) (lf 29139809902627) (lf 29139809902627)) (node (lf 13624713411) (lf 963882478899740748) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7453367392674450538516) (lf 1892455) (lf 1892455)) (lf 3441003))) (node (node (node (lf 109960827576452) (lf 1117004865827602443) (lf 109960827576452) (lf 109960827576452)) (node (lf 96768634421388) (lf 1026943867054456872) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 6124994647185017716744) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 1071946878649925664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 101167217918100) (lf 918833288486420532) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804250415255) (lf 7969903241739952013320) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293467) (lf 6789194543922755797030) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 123159530176596) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 8265096210403906191418) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 7453340366678639755276) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260747) (lf 8191264203610218119236) (lf 3260747) (lf 3260747))) (node (node (lf 1026919682631049378) (lf 8043744272225569259548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853827) (lf 963886876946251860) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 7231862349700968775702) (lf 16040911015) (lf 16040911015)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033524320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 819754091852234792) (lf 31338833174565) (lf 31338833174565)) (node (lf 126457663258818) (lf 1026938371241181270) (lf 126457663258818) (lf 126457663258818)) (node (lf 129207851638955) (lf 882787995705966614) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 864785694911365164) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1071931485487104008) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991329) (lf 118753162035232) (lf 991329) (lf 991329))) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 7379535399074901999670) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900403601495457864) (lf 8781316788803793485836) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162411) (lf 8191327237512327004198) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 128657893703776) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 1008911878103760960) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510223393) (lf 765693303332274196) (lf 6510223393) (lf 6510223393)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 136347495235595) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 102263037575208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646729) (lf 1053967665586847844) (lf 1646729) (lf 1646729)) (node (lf 131407411994799) (lf 6493992588950267789338) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 12080021544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 1035922480751755308) (lf 12953460881) (lf 12953460881)) (node (lf 8043744303020015894674) (lf 747672310303211528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 8781415881189735350308) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044238822162438) (lf 119859653066816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 9150503894947532996662) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454554312) (lf 747674506507845644) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3506485) (lf 882802289357127728) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 1008892084880736284) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228129) (lf 8634058121173113978952) (lf 35738356228129) (lf 35738356228129)) (node (lf 8634112179769926238370) (lf 7010510426915794632724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 918839882200645643) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 112158642372648) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 5682263782215928414216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1728691) (lf 972862187813601306) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 109962706092076) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 8412580087702768582708) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 828737103596027912) (lf 14295802005) (lf 14295802005)) (node (lf 3227925) (lf 8191264186018032074788) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 13422805064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565532897460) (lf 7822284280641524072506) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843413) (lf 7969741114352389636108) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 909828285167910968) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 9150404801462079504412) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 8191264177221939052564) (lf 16040911075) (lf 16040911075)) (lf 3285391))) (node (node (node (lf 1138699) (lf 1053962168901124186) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 125352782102568) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 693629111553441800) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 882796790993436704) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 8191327221019652587528) (lf 14967038103) (lf 14967038103)) (node (lf 3522845) (lf 7453313359374526644262) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 136353669906516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454634) (lf 8486484160886587736122) (lf 104466155454634) (lf 104466155454634)) (node (lf 105785658223678075989245982) (lf 7969876222341210996748) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490125) (lf 8781650085962545086532) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 1026906485403975708) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 8634085149367948017748) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040039) (lf 7453232285785140805654) (lf 2040039) (lf 2040039)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 10470121500) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 819749693805658152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 9150621005030519259220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 7010591492808599076886) (lf 16711983305) (lf 16711983305))) (node (node (lf 1155211) (lf 123153758814219) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 7822230229749414133804) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 7969687068957837836296) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264353848) (lf 972874282441244704) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161207443) (lf 12080627764) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 8486484157588052852788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 6051198665889813790732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293473) (lf 7231979452087373643814) (lf 3293473) (lf 3293473))) (node (node (lf 10537312397) (lf 126458199326806) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973774) (lf 7969669061156398088212) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293521))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 1008905279020367912) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933703852101) (lf 8486529214475047567450) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 999881586957221910) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 112160655638556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7231862342004387381256) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6789149506826970382372) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 116560715481146) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 6051225687487578062860) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375405) (lf 7969822195638356869162) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 1116998269160849472) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 972858889278324756) (lf 7181475939) (lf 7181475939)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 864790093830291508) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 954873077803057192) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7231871359099246788634) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 13690830888) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 7527091336166825705524) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 7010528434717234380808) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 7231952429390097743908) (lf 3260685) (lf 3260685))) (node (node (lf 118209782210711) (lf 136352327729216) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023605) (lf 963870384271835190) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 76971182915596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 999895880608383024) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 774704906270769180) (lf 11476983971) (lf 11476983971)) (node (lf 12953567416) (lf 1026930674659786824) (lf 12953567416) (lf 12953567416)) (node (lf 1603336999258325028) (lf 6789194534027151147028) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 1116998270033264704) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390292621) (lf 1035945568885194792) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 6789068426640514777096) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 828752495148040224) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 8043681235024925491252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 855758701360300040) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277079) (lf 8781650068370359042084) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 125358016593996) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 1679517) (lf 7010555458514021908492) (lf 1679517) (lf 1679517)) (node (lf 3260741) (lf 882809985938522174) (lf 3260741) (lf 3260741))) (node (node (lf 125905692565667) (lf 8633995046589074866204) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 1035940072937799756) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023655) (lf 6125012669280108625942) (lf 2023655) (lf 2023655)) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 12483387450) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 981879282806915112) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430052547) (lf 8412697199984778100822) (lf 14430052547) (lf 14430052547)) (node (lf 61030076604459) (lf 7969822184643240591382) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8486313016404165951532) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 792708304429383688) (lf 16040714443) (lf 16040714443)) (node (lf 136905708208312) (lf 101160438923296) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9150593965840568942644) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 6789068428839538032652) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 125358956118106) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 918839885556187200) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926440472734) (lf 6789095454835348815892) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424597))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 864791188308672552) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1477229061658452036) (lf 9150612004428334268512) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 13503584176538449985582) (lf 828746997589868570) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385041) (lf 123155772080156) (lf 385041) (lf 385041)) (node (lf 11215908654132681310224) (lf 8486484153190006341676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 8191093033839028895752) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 864791192469504054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 6789095450437302304780) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 7969876238833885413418) (lf 3211569) (lf 3211569))) (node (node (lf 10625612834976808796176) (lf 15436071014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299327662) (lf 8265105225299742343240) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 7010501419716539875348) (lf 15369789635) (lf 15369789635)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1117002666804314152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 6272523563778688778248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 8191120065332397817882) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 6789194527430081380360) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211535) (lf 8781478931584518651940) (lf 3211535) (lf 3211535))) (node (node (lf 117659959279767) (lf 117661166649416) (lf 117659959279767) (lf 117659959279767)) (node (lf 11511308769138242404404) (lf 8486511180285328752694) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122610245066907) (lf 7010501415318493364236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 855785089639366712) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 7084369465202851627036) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7231952420594004721684) (lf 125909316706469) (lf 125909316706469)) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 963880280748900424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 1053962166686400552) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495237412451287052) (lf 8191020976244990836744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800631) (lf 90165322481696) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 7969876220142187741192) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 13691240524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814563866) (lf 918836587021303866) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 7231952416195958210572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 972881979022901310) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 8265105231896812109908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 747680004065984534) (lf 131407143526567) (lf 131407143526567)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 1053936877918584872) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503909059) (lf 9150593984532266614870) (lf 15503909059) (lf 15503909059)) (node (lf 131407411962059) (lf 8191210135125922136086) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 136348771008632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 837764097147093036) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 909801896485847048) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040505) (lf 972885277557686304) (lf 1040505) (lf 1040505))) (node (node (lf 10182981059645083369476) (lf 123157516910646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505339063) (lf 1053941277307781172) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 666609716033650700) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 7969903258232626429990) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 14630764634) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 9150566950839874437184) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (lf 3359063))) (node (node (node (lf 872488965) (lf 119856096297000) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 100064014286888) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 9150639026026098540640) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 972862187813208090) (lf 16040943791) (lf 16040943791))) (node (node (lf 385055) (lf 136349911810076) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 8634103141776224976940) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 6789149491433807593480) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 7231889378995314442276) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 112163071557696) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 8412616117599299239990) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570708) (lf 693631313797922828) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391797) (lf 7969822198936891752496) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 819740897712603164) (lf 1335331) (lf 1335331)) (node (lf 860289795624386718) (lf 9150548940839411433544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 8781388850795878055956) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 1116994970222805003) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 630578719991365640) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 7969849208440028119066) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 16643981352) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 7084387492795500675124) (lf 12550824099) (lf 12550824099)) (node (lf 14564368581) (lf 7010591485112017682440) (lf 14564368581) (lf 14564368581)) (node (lf 3326223) (lf 7969876235535350530084) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 126457259802696) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 1026920779055136822) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794261) (lf 7231871351402665394188) (lf 1794261) (lf 1794261)) (node (lf 3244351) (lf 882806687403638840) (lf 3244351) (lf 3244351))) (node (node (lf 29140078370853) (lf 8412535038512355262492) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 8486484170782192386124) (lf 14161584323) (lf 14161584323)) (node (lf 1612353545167495266) (lf 882786896194338836) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457387))) (node (node (node (lf 13422895236) (lf 112159515197516) (lf 13422895236) (lf 13422895236)) (node (lf 1433647) (lf 1035951066443415592) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 6272568599774962565128) (lf 13758980237) (lf 13758980237)) (node (lf 16712130791) (lf 765703198936973344) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 7896161325630509187124) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038163) (lf 8191264170624869285896) (lf 14967038163) (lf 14967038163)) (node (lf 3326235) (lf 7969786164642314584102) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 125358553464916) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8486457139288823463994) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 855760900383555596) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342667) (lf 972885277557784644) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 8191093041535610290198) (lf 16577781927) (lf 16577781927)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 864790088797028392) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200129730) (lf 1035945570495938646) (lf 126458200129730) (lf 126458200129730)) (node (lf 130857656139978) (lf 7969876227838769135638) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 7896107278036934131756) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 6125057697579801018376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991297) (lf 122052099571744) (lf 991297) (lf 991297))) (node (node (lf 99516339626117) (lf 12214845494) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 7822257256844736544822) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987481672) (lf 5682272791614206427148) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195179) (lf 8781623047872106397734) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 1026926276613275712) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321433) (lf 828743699054985236) (lf 15101321433) (lf 15101321433)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 8456044555) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1008911876090232872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270277) (lf 1117018060370149476) (lf 14564270277) (lf 14564270277)) (node (lf 1076488969238724782) (lf 7231862351899992031258) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187979) (lf 12214255656) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1053936879261270060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 7969741112153366380552) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 6789194542823244169252) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291965446) (lf 123158187999296) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 918834387998048310) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 765688905285763084) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 7969876242132420296752) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 8412724213885960978504) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 747678907372978196) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 73735) (lf 954868679756480523) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1008922871206674472) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 666607513789169672) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 135255098540210) (lf 8191327230915257237530) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731785) (lf 112161729380396) (lf 2214731785) (lf 2214731785)) (node (lf 31339638579237) (lf 8486367063997741006900) (lf 31339638579237) (lf 31339638579237)) (node (lf 972894631594852500) (lf 7969822176946659196936) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277077) (lf 972867685371740196) (lf 3277077) (lf 3277077))) (node (node (lf 102815008792731) (lf 116561923440716) (lf 102815008792731) (lf 102815008792731)) (node (lf 1116998273120780468) (lf 8265006138411358617658) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843405) (lf 7010528436916257636364) (lf 1843405) (lf 1843405)) (node (lf 3547567) (lf 8191264197013148352568) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 819740902544556060) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 1008918475173527628) (lf 1859779) (lf 1859779)) (node (lf 1892579) (lf 972858889278717972) (lf 1892579) (lf 1892579)) (lf 3309935))) (node (node (node (lf 106507) (lf 1117012562409111563) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 128651317035048) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 6125012661583527231496) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 909818389160312864) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 8043744285419708792884) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 8781623031379431981064) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178785) (lf 828753596270444582) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 14228111444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155454618) (lf 1008908579568877626) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195735) (lf 8781532961585907662860) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178833) (lf 999910174259544138) (lf 3178833) (lf 3178833))) (node (node (lf 30239724216359) (lf 9150620974244193681436) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892553) (lf 747680006884605974) (lf 1892553) (lf 1892553)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 327691) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 1035944470984310868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 7231952421693516349462) (lf 2040009) (lf 2040009))) (node (node (lf 1269899) (lf 1117018059967332363) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 7896017206044386557996) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 738665108095631368) (lf 7449862223) (lf 7449862223)) (node (lf 16712130777) (lf 855785088431357984) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 9150566944242804670516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 6124985642184786214924) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326241) (lf 7453340380972290916390) (lf 3326241) (lf 3326241))) (node (node (lf 86321998758028) (lf 136353804124246) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244535) (lf 9150485886046581620800) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265145767599913156766) (lf 6051225691885624573972) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342673))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1035926877187244072) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 9150612001129799385178) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 738675003700281370) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 116558702215196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 8634031084182186917932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 7453223270889304653832) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7231871364596804927524) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 117660227125306) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8265006136212335362102) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 6125012663782550487052) (lf 136904298930391) (lf 136904298930391)) (node (lf 3506477) (lf 7453340383171314171946) (lf 3506477) (lf 3506477))) (node (node (lf 14966579351) (lf 15301853284) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 918844283602698312) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 6125057704176870785044) (lf 7181492323) (lf 7181492323)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 963880277192015912) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 7453232287984164061210) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 14227767336) (lf 1433739) (lf 1433739)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 7231889363602151653384) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 7453313358275015016484) (lf 3293453) (lf 3293453))) (node (node (lf 100066162565266) (lf 12885934144) (lf 100066162565266) (lf 100066162565266)) (node (lf 66524279119913) (lf 8265123229802647207990) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967070923) (lf 972854491231813644) (lf 14967070923) (lf 14967070923)) (node (lf 3178809) (lf 8781623053369664536624) (lf 3178809) (lf 3178809))) (node (node (lf 12013854883) (lf 6715425576528734748700) (lf 12013854883) (lf 12013854883)) (node (lf 12953567408) (lf 1053952272424058952) (lf 12953567408) (lf 12953567408)) (node (lf 195719848296484) (lf 7969786154746709934100) (lf 195719848296484) (lf 195719848296484)) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 105561572507659) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 117656200593448) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 855774093314916384) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112755220) (lf 900818889976905780) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14564384979) (lf 7969849198544423469064) (lf 14564384979) (lf 14564384979)) (node (lf 3293463) (lf 6494019617145101828134) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 126457528238156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8043699252721969889338) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008926177527169180) (lf 7231916387398939181068) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3342661) (lf 7969876249829001691198) (lf 3342661) (lf 3342661))) (node (node (lf 125906229436579) (lf 9150503880653881835548) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 9150639015030982262860) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781927) (lf 6272586621870053474326) (lf 16577781927) (lf 16577781927)) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 12885426183) (lf 548871) (lf 548871)) (node (lf 100067236438178) (lf 1008900880973791272) (lf 100067236438178) (lf 100067236438178)) (node (lf 14430101705) (lf 9150566962934502342742) (lf 14430101705) (lf 14430101705)) (node (lf 1630363545429098570) (lf 8781478923887937257494) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42334217805837) (lf 1117021358502264843) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 810742499382820908) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 828737101985218568) (lf 1827023) (lf 1827023)) (node (lf 8523735135) (lf 972878680487821344) (lf 8523735135) (lf 8523735135))) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 1008905281033994292) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 7010429357724455305228) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 882796791798988838) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8265096213702441074752) (lf 34638576148527) (lf 34638576148527)) (node (lf 1004422578034032798) (lf 7010456383720266088468) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473749))) (node (node (node (lf 1597603) (lf 85771236130844) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 918834384642424872) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1477229061188648968) (lf 1026943868799320160) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13503584176538181550126) (lf 855768595756744730) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 8412724198492798189612) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 8781388844198808289288) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 6494019616045590200356) (lf 3547567) (lf 3547567))) (node (node (lf 954862087519248516) (lf 136351925076026) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 7010456379322219577356) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 7010591507102250238000) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884652048) (lf 136355146301546) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327646) (lf 8412679177889687191624) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 7231862348601457147924) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 1026920779927552054) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 109959619084328) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 6789032397843495747592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 7010591495007622332442) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 15301640232) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 8486322028001467220020) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 7231916385199915925512) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 7969849213937586257956) (lf 3244303) (lf 3244303))) (node (node (lf 963870386419851410) (lf 119860189937736) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11511308765289750364200) (lf 8634085132875273601078) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 122610245001371) (lf 7969732107153134878732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 7969849224932702535736) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 7379517370382741323804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 954875279644983372) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 828743700665794580) (lf 15369543845) (lf 15369543845)) (lf 3359083))) (node (node (node (lf 9740205152083120300038) (lf 1008916274136809479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96768634470540) (lf 1117012562409111592) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920055308) (lf 5682272789415183171592) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798679) (lf 972867685371379744) (lf 7986798679) (lf 7986798679))) (node (node (lf 96766755176584) (lf 105565196386356) (lf 96766755176584) (lf 96766755176584)) (node (lf 101716973625493) (lf 8486421107193269551156) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667287) (lf 8781532959386884407304) (lf 16577667287) (lf 16577667287)) (node (lf 3244315) (lf 765703201487142950) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 117661971955796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 7896161328929044070458) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 7453313345080875483148) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))) (node (node (lf 125906229436549) (lf 9150539909450900865052) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 8486466160781729382484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 855766396733489174) (lf 15504007335) (lf 15504007335)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 15033171975) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 1116987273641295912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909071) (lf 1008923972731666518) (lf 15503909071) (lf 15503909071)) (node (lf 131407411962027) (lf 8781505945485701529622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017453136398098442) (lf 10469310492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 8265006130714777223212) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 74772159660040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040481) (lf 1071964470836232224) (lf 1040481) (lf 1040481))) (node (node (lf 10182981059645553156100) (lf 125356540198966) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 1116991672091082804) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408169) (lf 972868784883367974) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 125359358771296) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 8412724209487914467392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 738671705165398036) (lf 53332689952801) (lf 53332689952801)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 864793387331960872) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777865) (lf 1053965466563592288) (lf 1777865) (lf 1777865)) (node (lf 16040911055) (lf 6125057707475405668378) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 10470015004) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 1026915281496997932) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 7231871349203642138632) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 116561118134336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 900819989488533558) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117012018962530504) (lf 7969687071156861091852) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3424565) (lf 7969849220534656024624) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 864776894657396764) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 963880279876485192) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 6494001592850987663380) (lf 15772442819) (lf 15772442819)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 102263037575179) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1053954470104891432) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 7969624018563054534664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 8191210137324945391642) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1032232) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 7231952413996934955016) (lf 14564368533) (lf 14564368533)) (node (lf 3178773) (lf 8191237164420267802660) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 128656283091016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 1035927978309894198) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794253) (lf 7453232280287582666764) (lf 1794253) (lf 1794253)) (node (lf 3277119) (lf 7969876246530466807864) (lf 3277119) (lf 3277119))) (node (node (lf 24741763391493) (lf 8486322014807327686684) (lf 24741763391493) (lf 24741763391493)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 7969876226739257507860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506539))) (node (node (node (lf 13422952585) (lf 1117009263874179083) (lf 13422952585) (lf 13422952585)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 13758931085) (lf 6789077433839769534472) (lf 13758931085) (lf 13758931085)) (node (lf 16712130775) (lf 792724797103849504) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 8043735278220454035508) (lf 99517749035156) (lf 99517749035156)) (node (lf 14430134423) (lf 972852292208951304) (lf 14430134423) (lf 14430134423)) (node (lf 3391773) (lf 7010591501604692099110) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 126458065109076) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 954865384040333370) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 7969849200743446724620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440973) (lf 1071964470836330564) (lf 3440973) (lf 3440973))) (node (node (lf 1026919682161262724) (lf 9150593952646429409308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 981901275455766612) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 6272640665065582018582) (lf 1892581) (lf 1892581)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 918833285130780712) (lf 31339370061863) (lf 31339370061863)) (node (lf 126458200178888) (lf 8412724223781565628506) (lf 126458200178888) (lf 126458200178888)) (node (lf 130857656139946) (lf 909809593470238742) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112711552868493) (lf 102265050841116) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 6272631650169745866760) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 794689) (lf 999917870841004064) (lf 794689) (lf 794689))) (node (node (lf 117108525670533) (lf 105565599039546) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 7231799293808627335180) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260715) (lf 7010555475006696325162) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 15033417824) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 1035933475868033088) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313240) (lf 855765297221861396) (lf 15101313240) (lf 15101313240)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 9329164328) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 1116998268757737512) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 1053968765098475622) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958065) (lf 8191093043734633545754) (lf 1958065) (lf 1958065))) (node (node (lf 1302673) (lf 12482723880) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 8781397851398063046664) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 125357211287616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023607) (lf 8265096208204882935862) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909840411) (lf 828739301008474124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 909823887121399856) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 85770363011100) (lf 11476967587) (lf 11476967587)) (node (lf 35737953509409) (lf 8634085142770878251080) (lf 35737953509409) (lf 35737953509409)) (node (lf 195719848542276) (lf 7969741118750436147220) (lf 195719848542276) (lf 195719848542276)) (lf 3457381))) (node (node (node (lf 188423) (lf 981890277923356683) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 1026937269984591912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 6051198663690790535176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 747687700647411744) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 116559775957036) (lf 3288473609) (lf 3288473609)) (node (lf 31339638579221) (lf 9150449850652492824628) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8191183105831576469512) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 999889283538616356) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 117661435084876) (lf 102814874558611) (lf 102814874558611)) (node (lf 136351858475188) (lf 8412580091001303466042) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843357) (lf 7231889365801174908940) (lf 1843357) (lf 1843357)) (node (lf 3178821) (lf 8781560007372927746104) (lf 3178821) (lf 3178821))) (node (node (lf 88253503491431971867082756) (lf 837755301054070812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8634103159368411021388) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 8191327227616722354196) (lf 15504007335) (lf 15504007335)) (lf 3342703))) (node (node (node (lf 221195) (lf 119856096591962) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 136347898544168) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 6272586614173472079880) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 91264834125856) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 8486466143189543338036) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650839) (lf 5534689831825006821388) (lf 16577650839) (lf 16577650839)) (node (lf 3211553) (lf 7969822193439333613606) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305586188) (lf 119861129461846) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466155389082) (lf 1026922978078392378) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025162959) (lf 7969903243938975268876) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211601) (lf 999917870841004112) (lf 3211601) (lf 3211601))) (node (node (lf 56628003282983) (lf 9150638988642703196188) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377182341) (lf 1008922873220038740) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999689) (lf 7969741119849947774998) (lf 16711999689) (lf 16711999689)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 900814488306286632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 1053958869493825620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354878750920) (lf 7453313350578433622038) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1400971) (lf 125352782102539) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8043591158634331406380) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 747672307484590088) (lf 1695947) (lf 1695947)) (node (lf 16712130745) (lf 882806686598234144) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 981883683269722164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 6272559594774731063308) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227941) (lf 7969849215037097885734) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 14362329174) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 900825487046672448) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973726) (lf 6125012668180596998164) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375445))) (node (node (node (lf 1597579) (lf 1026906486276390940) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 98964502642728) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 1026940570264436826) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 747682203089240090) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980976582794) (lf 117658213859356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215841098488869093392) (lf 954857687458938924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 738665111048454152) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 747687703466000420) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248530) (lf 123157785346106) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 8412580088802280210486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 6272586616372495335436) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522861) (lf 7969849217236121141290) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 128658296356966) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 8265096218100487585864) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 6493992585651732906004) (lf 15504023779) (lf 15504023779)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 98964502642699) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 1008916274136809512) (lf 129205167022243) (lf 129205167022243)) (node (lf 99739700883462732043010058) (lf 630578716770140168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 747682205907861530) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 14362001448) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 7896026217641687826484) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 7969759126551875895304) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 828752496758816804) (lf 3326221) (lf 3326221))) (node (node (lf 117658348609682) (lf 112163608428616) (lf 117658348609682) (lf 117658348609682)) (node (lf 66524816023593) (lf 9150566945342316298294) (lf 66524816023593) (lf 66524816023593)) (node (lf 14967070875) (lf 6125057699778824273932) (lf 14967070875) (lf 14967070875)) (node (lf 3227961) (lf 7231979461982978293816) (lf 3227961) (lf 3227961))) (node (node (lf 15235080355) (lf 810733703289798684) (lf 15235080355) (lf 15235080355)) (node (lf 106115624272048) (lf 1117002667207360584) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 8191147083631627206676) (lf 15369789637) (lf 15369789637)) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 918844280247222279) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1008926169741606952) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7231790284410349322248) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 882795691481792544) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 136350985551916) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 7822338320538517733428) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 7453367386077380771848) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 6789167522324991524902) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 128656551526476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 8486421110491804434490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 7969786150348663422988) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 8781532989073698357310) (lf 3457353) (lf 3457353))) (node (node (lf 99517413499013) (lf 918820094346887196) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042054213) (lf 1053954471447314508) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892519) (lf 7010456384819777716246) (lf 1892519) (lf 1892519)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 13422911560) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 1026915279751708712) (lf 126455515504802) (lf 126455515504802)) (node (lf 15503909065) (lf 981902374967394390) (lf 15503909065) (lf 15503909065)) (node (lf 1630363545429098538) (lf 7453340372176197894166) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 855758700152094728) (lf 1958095) (lf 1958095)) (node (lf 8523735103) (lf 972881979022753824) (lf 8523735103) (lf 8523735103))) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 1026919679543509044) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 7231790286609372577804) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 9150539929242110165056) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 7231817312605183361044) (lf 1843297) (lf 1843297)) (lf 3490133))) (node (node (node (lf 873787397950750852) (lf 100059182333963) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10920724719606218145800) (lf 1008906378532012072) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 9150621011627589025888) (lf 14564270277) (lf 14564270277)) (node (lf 16040943847) (lf 882790193923620890) (lf 16040943847) (lf 16040943847))) (node (node (lf 253963) (lf 126454307012636) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 6272640657369000624136) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 6789167521225479897124) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 12483280954) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843240136) (lf 7231817308207136849932) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309873) (lf 7231952435987167510576) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 15704506474) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144299262110) (lf 8486466154184659615816) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772475619) (lf 7969732111551181389844) (lf 15772475619) (lf 15772475619)) (lf 3293535))) (node (node (node (lf 11074117765) (lf 1053942377691824182) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 954875276826345512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 7231754255613330292744) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 7231952423892539605018) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318986) (lf 15435874344) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 9150404814656219037748) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 792708306576998408) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 7453367401470543560740) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (node (lf 11511308769138242404392) (lf 9150593966940080570422) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 999919527894007962) (lf 6272640659568023879692) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506491) (lf 8191210153817619808312) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 8486466156383682871372) (lf 1614019) (lf 1614019)) (node (lf 125909249589412) (lf 7969849205141493235732) (lf 125909249589412) (lf 125909249589412)) (lf 3391851))) (node (node (node (lf 9664798852) (lf 1008916274136809483) (lf 9664798852) (lf 9664798852)) (node (lf 95119165653132) (lf 119855223881768) (lf 95119165653132) (lf 95119165653132)) (node (lf 13758980293) (lf 675614713043927048) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 999889283538255904) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 9150503893848021368884) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564384919) (lf 909801896888844296) (lf 14564384919) (lf 14564384919)) (node (lf 3277083) (lf 8781415882289246978086) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 8043735281518988918842) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701855) (lf 828739302619283468) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244363) (lf 7969903274725300846660) (lf 3244363) (lf 3244363))) (node (node (lf 810742502000967812) (lf 954848891365916700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904068) (lf 9150548947436481200212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577847527) (lf 6272631657866327261206) (lf 16577847527) (lf 16577847527)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 15033171979) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 94566456066088) (lf 26940786663461) (lf 26940786663461)) (node (lf 117661570236610) (lf 8486529212276024311894) (lf 117661570236610) (lf 117661570236610)) (node (lf 131407411765419) (lf 7453367393773962166294) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95117487743109) (lf 94568469331996) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 972852292208558088) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040449) (lf 111056043720736) (lf 1040449) (lf 1040449))) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 7084387493895012302902) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 8191020978444014092300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3457321) (lf 999890383050244134) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 9150593972437638709312) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287299617) (lf 747678904554356756) (lf 53332287299617) (lf 53332287299617)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 128652189450280) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1116994970222805032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270217) (lf 1117015861346893920) (lf 14564270217) (lf 14564270217)) (node (lf 131407411994831) (lf 6272631660065350516762) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 11543085096) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 8634112148975479734316) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 7453232278088559411208) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 8191120070829955956772) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044682629126) (lf 117660629778496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 7896125297933001785398) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570696) (lf 738667307118886924) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3473717) (lf 7453367408067613327408) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 918820090991149084) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228145) (lf 8265123239698251857992) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442787) (lf 6789149498030877360148) (lf 15772442787) (lf 15772442787)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 102263910547514) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1117004865827602472) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 5534689829625983565832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859763) (lf 7969876230037792391194) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 837768495193604148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307415701) (lf 7453313342881852227592) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 8781532974780047196196) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 136352864600136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184565) (lf 1116992771602710582) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794205) (lf 747674509326467084) (lf 1794205) (lf 1794205)) (node (lf 3309887) (lf 8191237175415384080440) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 8633895967397272535068) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663171) (lf 8412724216084984234060) (lf 1663171) (lf 1663171)) (node (lf 1612353544697692198) (lf 909808493958610964) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3260783))) (node (node (node (lf 109960827576452) (lf 1026940571136852058) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 123153758814248) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 7969669054559328321544) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130743) (lf 828753594659684384) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (node (lf 101167217803412) (lf 8486457135990288580660) (lf 101167217803412) (lf 101167217803412)) (node (lf 16577716439) (lf 999873890375827464) (lf 16577716439) (lf 16577716439)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 128657088397396) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8043744288718243676218) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424395685918) (lf 7453367388276404027404) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457357) (lf 8191327254005001420868) (lf 3457357) (lf 3457357))) (node (node (lf 1026919682631049348) (lf 1008892086894460956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999717) (lf 6789149499130388987926) (lf 16711999717) (lf 16711999717)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 1032203) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 963869282075574312) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200178882) (lf 9150593986731289870426) (lf 126458200178882) (lf 126458200178882)) (node (lf 130857655943338) (lf 8191264178321450680342) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 8633995055385167888428) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 6493992579054663139336) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 109963645616186) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 7453160222693544607756) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309867) (lf 7969786166841337839658) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 9150639008433912496192) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 882786895388737556) (lf 1859683) (lf 1859683)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 105561572507688) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490495625) (lf 1117019159881777254) (lf 13490495625) (lf 13490495625)) (node (lf 1949872) (lf 6272640667264605274138) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 12885426216) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 7084369478396991160372) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 6494019600652427411464) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7969786163542802956324) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 126456722931776) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136297) (lf 954863185017077814) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275530) (lf 855760899175350284) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 7969903263730184568880) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 9150593976835685220424) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542244) (lf 8191102047635353419796) (lf 195719848542244) (lf 195719848542244)) (lf 3506533))) (node (node (node (lf 319495) (lf 1008911876090232843) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 116556688949288) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 6124985639985762959368) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 765702099425329184) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 119858310889516) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869924) (lf 864790092957876276) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 8781478916191355863048) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 8191327236412815376420) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 119860458373196) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745101) (lf 765688907835981836) (lf 1745101) (lf 1745101)) (node (lf 3195205) (lf 972878680488017976) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414894044026257412) (lf 9150449837458353291292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15235375299) (lf 1026932873683042380) (lf 15235375299) (lf 15235375299)) (node (lf 1958119) (lf 693636808134836246) (lf 1958119) (lf 1958119)) (lf 3482023))) (node (node (node (lf 352267) (lf 1053965467436007520) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 7084360466799689891884) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 6789095448238279049224) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 972868784883023904) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 963869284760207412) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 5682263784414951669772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 8191183122324250886182) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 123159664394326) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 1116994970625966138) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162911) (lf 8191327223218675843084) (lf 123710025162911) (lf 123710025162911)) (lf 3244369)) (node (node (lf 56628540153895) (lf 1116978477951549468) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172896167502018) (lf 8634103163766457532500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040037) (lf 8781397859094644441110) (lf 2040037) (lf 2040037)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p31860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c11d5105852a18ea367c5fb00e102e636780b8a0db11ec83649e382e6278a881c0491f79440621c8074a0c3118c06c9060a1ff007c03750fda0be024a87dc43900e101de0258076a057011481546db8fb21b6a87cc3bb035543de2f0820ea1eb10c420c46a181721a8436450f38fc61f12850d0a10361413e82780b8a01f09f4807476d8ff61db2878c0870512033a22cc08908b143be2778146a1db016c05c86c90ff21ac40358007202143ae15b80ce8af31a442bc50518172414409b50c58536431222ec08908b943a62128494a1cf01b4872d0730361438e18081348da302e436887b10fb618b2366c6cd01714386247863aa02f405c05c46cd8d9a41c403546d38da602e286fc2f9210d0e663488398a1bb016c09b50db8c16113286cd0710efd435e36480b8a023404410247e38ffa1f8c3264a29870e28a286ac5d108393e6e0298f9aa1a7016c10d803700cd434615a83c4a19f41c439650cd885e105a865c3cf082d432606d821f04ee04d2863c69d035943162ef863aa1870eec155502785f2032484347138b2a126a09ac05b026a1ec438982030026001c813413580b61ae43728134a09f413c10347558fb21d52817c0b9205e06c2860c25305751c7e3d8871ea07b021c81e50bf878a0d8285ec18d1f1b16547c650bb834a13ac0a347618fda1d8285cc1bd04d942de07b90129fdf3fbc83f505fa0be02e285ac04f04ca06f40f746cb8d9602e27c6c47d0172126c7c686c88daf00d402d80db02e201a436b810ea16741cc0d550b1877e0cc2824c1bb209142be07b8ffea15b016c069808f00d242ae83886c0846f0d9411b4541894a15a42a050a98ad230b2853c28d075d429603f8236a147067c198474d8ffa1d32850c6e10dfd427e3ec871ca13b1e143ac86c6a1371c7c3d886c4a13303a413382baa0cf020c074826720cd1aae3558784a12f23fc4bb810d116142561459093837642462f3820ea11f0a2c106508d8e6e1c5e3ef8716a0f741ec620508b817a415a844c28b2001421e2f38212a10b1b4405c47898ffa1e22841c2c105c142060759056a0ff0b0416f507d833e0eca83dc699186941e634d8c408daf1b5c3fd86b29383270c34989c0a027068c809503985da07ba38dc0b920721c6a38cc7f90e3141de0248fbaa0eb1fb438750738dfe41c63f686b4a083017c10f9040a0df017405c9051027941b607280b88e971ffc3a5506b81960eca5d0cb9f0d262e8235fc7fb0d7d0a9e80682a6a0d316fc80cc64d20321eda833c04f0141416e03f805f0372416c11c870d20cb1fec38d504fa09e1c3a831c05f20b541860c481730172024482fc6c90ff21af2355c0b90d561b4a82ec6cd0171416e0dc82048e5f0174397505981ea1cba09ac067000a04d282bc04700dd415602e8134a0a7414405c472f8e5e02e2370c7ed0dc14146370904f8fda1b32397c6cf1f5e04d2354c6a90e5d1d163a286dd8ff21b72826c05d006e036c825c067201702e480586b0a0930a5c187820ca08f1f643775023891a1622385d0230e1541160c88134a0870a5c1965041806a019a81fc7f90e151bae3fd86eaa07b06f412846a18d421dec24b503b81721bac81cc7fb0d9540de35090358df606b280bd0170da140ce0d59031817240be80586fa82d302140b4502d817a0aea815c0e700dd40a607b81448dc71b8c3ec8710a04f04d403390258dba408e3fc86b0a04306ac08786fd8dfa407e3fd86d6a03b02e436486a10e8a0d2e349834aa037012403750198ffe1f820fbc08703ed3e760448f9ca02f080c80ac6a90e251f3e3fe87cea0270c440a250118e2602e435486d083ef0a4c12641f183e2007c0fb443d887a01ca0b6c08502d9403e0dc820282db03fc0b6500d81721ca4805c7f90d91285650a90098d26285a803c0bd200b02fc1d95003852e40060dd820c9fff068c0a24ffd852e3fee0dd820e9ff31a4c4744ff7804200b40f74ff5810a05b21d6c48d0b190eae1d680c907551d0e06583ae8d5b1ab43a14fe79fce1d2a7f9c5210d153fc60e281c70cb505e60a881789fdf1fc4399c7fd0e65138633684e09fdb0b141784feb8cee0d543454fe99f4200ba39ec7ff0e793f9e3ff87309fcb128c26147e58fca19323c5c7f30f151e86082865a8d5f1abc3d0853e9fc71e1c7f0c7ff0f411e4e3ff87929fbf0dec1be82d304951cd63f987349fbb0f147edc2b90562033a7ecc4a50a813f5e31e83c49fab00a401585b89fa7072c14a824a9fa30a4c1244fcf8522092a7e6c5051f9712842604fc9803a00ac2004fc79af2096c79d4fc5837e06f41bf4fc386f60dfc7e0c087037a0a4c1254fbf89f213cc0844fbd81d601ba7ddc44100e53ee617580fb0245161e1eb85869f6f022424383d708b93ed62ed865a9f67048c01481f48ea31fe43a84fb1883219e420b4faf8fb21b8a7d6c4871f5710647d4c5db1f4f178c32d4fa5858e0bba7d1c0c7005d3e860df81c10cb53e7e24384169f3b122422e4f9b85da048a7ccc491019d3e5e327865509fd3e5623d84988f5711f424c85770ef61fe43d54f9381ee04927c8c0eb00e13e3e21f80709f1b1fe43bd45878112121c22a45838b0e032c2c14f8b896212cc32c82ef1f1307b40f2802e9f0f070c12447b98ffa1ee27c2c10702cd3e0e25584ad005d3e060e1829104293dfe28484930855) (ReplayFast.packedGroup 6 0x16842df51d38f861eda8e8c7b90b7d41a62d09068825b03e40b24127825a007409351cf85260ec28e6c3d7083110263da87d087ff0ffc0108408a3971cec16f51c98cae173a3d2c7a50eee11aa8e3c2c706fd47163c487b90b7a191c26051c383d20bd28e0c2c705e946fe33e832aa37b129c26d43fb87f6173a8ddc24506fd46e62d4861a8f1701f4040854309461e8c3c584c2a36f0a4c1d751b58b5a16ac01750eb855e43aa8d9c10d02f546c6393825ea35f091430e51ad848a0de28cec2b50c7d3c16160836c9c1f06f41254611810201fc3084e079c1e381c8ce8f048c23168c30845438946150a83ec29306ea41f28d5c08109061daa8d4c01d03dd43361e790cca1e743cc2ea4e5580a2028a709c2ed00a607d26f4cde90322384a6f4cde91bce066472a4de9832e064c0cd8de89c2706540c98e12a34f1b7435e51a582ee023a8d1c27907760e528d0c5af0c35467e02280a29c1f381c707519d86020bfc7a4519b833a03fc0b251998a963e128cbc105058e05928cac0eb1f1f012c7c75193833a0512859c3bb031a42ca8c8c197060241528c7c1f103e60b24178518d879e13e48a1518b81b200fc2338092a02f01f402f82830326405a88ac5b7222917be01580fb01fa107c2f4c5e90bde196a8c4c5b90cb5387e70e847d1c3d461e1ed83d90cb51c6e03f827f06ca1c6a385c70b0409461614682baa30706d4869870b0405460631e861ea2ff0b14177517d886e01c28bdc48d083d45e61b183b29ebb11fc7ae85df21e945de23e876aa2eb008c0a251738346033a8b8c029024545be019842508ce01a4855d0ab012145b6214806922d71aec3c2849aa2d317fc1b05167834a05128b2c3bf075140d636e9034a2c7006c037516183460a341df83110751448613e81b900fe017c82e908520ea1c7c890515f851e0aea8aec3b1059a0dfa8adc39f019d45660d38f98a2af049409680fb05dd455631880cea2a703dc0a647598eb218a28a8c5d10831453e1ea8404a29b00cc0b990b2a2970c8c18d865a9f330a6c7cc5149891a13e420e51478b5218828a2c6d90d81450e2468416a1cf439c80751418066019a89fc2c106cd44f62338090a2771a241af5139805a07d289bc597035944d62188416803304dc7d78018a26702fc05e83aea26317fc0f8512f879e1002896c02d080544ae2e481f2a25310a403651279f4207ca892c76b2069448e25f8110a243080c11d82f906c60ea288fc3c90751447626e85d1083d446e838806aa223123c87ec3cf083143a63b59110a1cf1c443a48348a1bb0f3c2188404a1b71dec24a50d785360ec2864c3cf0809430e17c83b0a023023c80886c087ab0f541e9865aa15b019c8129044a0b71cf4398432f82ea0cba827c561025140e681c8146a09b1ad403350398cfa0ca2197c0f30ddd0c9e1938653065d404683880669f67016c8734fad80f643f23ffc05f20211ff602f904e8ff7062c82647f987ae3eb2377c27f0ddd08de03f82368fe7037c874471388fa1c4a3f6c27921851fae04090da8af312142bc46d781e61b5a3f4c07b21591f960298fb28fbf062c86e47dd831643223edc27d20b51f66029903880d7016c035406780b6019a034c05b00d101b602d806c82ab01f40aa420380be080a049c07b012508e603f823882af01f40ab415980fa0562047c07b011d112604084488413017c104420580be0812103c05f040d04f602e813c826f017409b413980ba04e209dc05d0275111e040844688970204225409180f6024204ac07b012908ee03f823a889b020422647c78fe61f923ddc7f30f8d1e5e3f987968f6b1fcc3dd46f58ffa1bd2352c7ed0d491e763f6879c8e8f1fb43a347078fda1c1a36cc7ed0db11dae3fc90d68d3f1fe434f475b8ff21daa39dc75b0e751c9e3ad87268df31d6c37c47a78f6a1e9a3c7c7b50f1d1de63da87788ed31ed43b446f78f6a1bda3e9c7df0fa51f263ef87c88eef1f7c3bb47678fbe1d9a3dec7df0f791a9e3ff86a68f9b1ffc3e647c38ffe1f0a3acc7590fb91ece3ac87b28f0b1d643c247658eb21d923d8c7b10fb51c263d887088f5b1f643d6479f8fb21e7a3a4c7d90e911c063ec87008d471fec351475f8ff61d7a326c7eb0c991f9e3f4864c8fc31f9c32646a78fc2193200cc6a700311a9635280188d471a8c00c469f8d3e0062859c0db00b642ca88cc365032609fc1ca511780b6062406e821f006a05c4859500f80be403a822c0f500ba41127f9c6751fe53f4e0438fd29f9f021c7e74fd1810e3f427dcc0531f71115604484548153020c05440a58106029222bc08908ad116e044845a84a3021c1284249810e0922125c08704950936043824c9f0f021c7c3424f810e093a051c0830145028604180a0814f020c0534f85810a3e120b3c08502cd0596042816482d702140b54f9f87ae3e7a7c8c0491f2142ce8598066a1cf165c21490e6a22b16d401746b58d6a1fb439682aaa0830374820511384f203841dd82a48ddf01fc0c983650dde0552888c77b0931427e03e909ea21f09e4154509f82b21bbe11d909f0ddd1d5e3d88756a0db0bfc09a470f8e1e1fb43a94e079c0e37e417e8ef89c0f0c0417d8e068ee71d643b946e98ff21ba281bc2ff043a28aa364c0e1010241b42cb90370d9144360dd910b853243da884c1bb03e5441e01084188e37)) (q (ReplayFast.packedGroup 6 0x49460ed85c4a28b02448a281108f2b1ee43ca524f8b4216f2926c2b50791492e3c284968a331adc3cf8518a493085c10d8cd0991332248ea5247857e07642d091d50cde4062922c75f07d5490e10486e30279490613082baa47f1e44841523d856a07ba75dc21f04363aea91dc12505ed48e62a48454a46f110403a51a3831a468a8e5c2770ffd460632a86590399458e0da828504094536094911b8ac2048a879c4952137446c3bf4759808a1d6221ec04b087941860108027005a413e7c184da8edf1d843b750339f461062792c48f08313bb606080bf0c753bae2388ee587a21152756c18d077240ca2a5c54b1fe91bc67f8820c82ab0d9412b86f102aa00140098eac8de31bc4823871f0d8608dc003808e9d7b14f40ac439983360a1c1cc4ead84ea426a74fc05d03324212739c0fb003e0b240914e5f8a9a161a71fc27d04111d6607380708e4308e43ac87208fb31f643144e398cb6122c30983df08ad38de3e687309c2b23ec456810d12e538360a38023019d37be1078025019d37862538d9b8cfa196a6c6c04700e5362e1f38d818b4616f2321c6430c8a48da6a7c3e50b7935261f391c49a7716842de84691a5b1de43df4d218b5208fc30e4d1d8596046417a4d1b80a202a2661cee71df2182c7804cbf8b4616fc644d1cb0f8131f6041808703d209ba385c70b00d531ce70a8e0d05f637fa625c089010e193c31048899d8637c417f8ea490ff075c2e2487983fe43ca43bc527246121364268d2108c23472426c46308ca386241ec189229920ce302853090631494918482980f2031406183b307851f9e3f3878f098120266cd8d8b02e6342a03cc809103a01e441186931081209e2df88258f7a1cda411c083010e0ad41364803857e0b8203cc809103a01e434988568fb31ec484241d59b2a05cc6814079901220748ba8083010e02148278829104e01e44118d3b1e4a154c2af8833106205440468d2680f3009412980790fb234ec401407980f20314012820d0176006c0438e9f03aa3ab410f883d1939075604280871c6e0314012820d077e352203cc0c5004a0834044808300f2021c0ea884d10ee20946fa8caf1dd6353c02e82251dca18f41df8eef1dd239cc7768483050e4182412c083010e086c65f8c7318960efc6618c89060205cc41248778176458a426c0bb0036021c0428e3f043631f441ec60100e1209e1298025003607cc41491751012207482780c50186021c41e88270d260ecc44481d71d61209e1298025003607cc062820d0176021c042838310f2075c413884d00de21fc43b81511bc238fa43fc5531e4a34ea43cc0c5004a083404380851a9238da41ec693107920a68ba8809103a413c0628025041a022404382351bde0efc8c08828909f346c69283011a5920a6427882910f23604792855910fd360604180851b0236326f7c0c5018636661d983c490f321e42a8887e997f086c10b8cbe9ac7096412a8d629a9337bc6a488249a97352c12b8ebc9b13075c9174d3b810e362469d817302ea366269dcd890106021c68381711a75352604180871a9205cc72f4d298106021c0428151011a38e469482551a4d21e643c8828a09f157440cc699103120264048357209d37be7588def06023a7a410c5a3046a183a405c4450a7d202640488031016008c00d83570246031406183b310420e3c6c64f258046006c0924e01846a11147928e0106023baa91bc4c3246b0b843c8c73b0f21413e04180230036021482781849c73020c04380851a4638dc12b8e389bc30c04636821b1bc1360691a83011b02377c0bb8d1aa2eb030c8ba488191021a544495235810602147138d8702ee3492714c1d723a936260418087010a349c71481771b1148be2d185be90f3054443c4e85804a07ca43fc69910fd36767428e4c9b1b020c0428d3f9b1a48bc6ce81751a7d48ce3a6873e9b1b3634716469f83721a7a729ce531d1e05cc6ba52318cea1a2a699c17702e234ca6c6cd8d02ee34b2917c17102e63432916c1751a893a166b481731d0948ae14881c3041d29768129054949f0a2c7fd4a4394ba293c1f28a42a45312347d552278392072c32d522580fe09d484250f5879e43d2911c0f520a1488622b855508b9487e04084810ed5487672284651c85486e141819b20b9486606b80e1188d077610d81b503b915de2c885769ae311842338d70a42f03a413180a4a42b067c1ba8164a4273d542128f5ea42337342128dcaa41f123c20e520d8512186c125520b85120984904c1bd0491481e25884f707b6196a902c5a30b85480e02b914ea403118c2308d0e860f1a5c48343038606191418351ff8066118c04850a58a7a111a84dc2572135386e21484251c35426e047909b21491c662f8821482a7411c3618090802f120c305828101b2118c04886bd0e321d6c224844b001a005c8d581530475448e0209122a3fb021c14980cea3f718747db51f986e60eaa8fbc0f101ea33fa8fac1051fe9414602e9050a3e7015c01751f18b6247be33d865a872f09fc0dc830104121c3c1cb51ed8566027413651eb819a0304107801f00e147a6277819d01fe05328f3c4e923cb123420e51cd890e4732829c18b20a604ea8f1c19f06ea0a4c1d451e186ea3f428efc67706a61a2a8eec0e90149476e1cd82cd06f1476614683b2a3af3bf417e8dfca3ab) (ReplayFast.packedGroup 6 0x15c4608537d8cae0de24e3c693138d4dee5c5808d15314de633c865aa6ef209c17247d1986e4d2c61747bb8fa21eec2ea5375859a19dc32d52fba5f6092a902c3e9240930362508c0ca6e70f8c7f153718d2624029b7c69918594bee2d692faa65b128c250897ca38b0cdc16f507b978e1a545df4b0ba5be2c2a3bac77508d12a461f491c48f8f1a6c5c5460da0f61a4c996453f8d2a2aa45488aad09460afc33585a30fc21f1c3e987a30a7e18329b6c0c1019a0aea9b5c2cd06fe4c7c0b35359a6b23eda8aec16722ba0df291ad235098d4cd68e58d04a40b043499a9204a6634cc43df536987d2360250bc1d9142d4d9e16691db073619dc1aa8fcf06514d9633b835506514d8e1f485bca6c31cdc3de91d4a6bf0afc33786a6a6bb0afc16f535b8cf60cb29acc555259127d697089f4a6af168c41353558d2e26c2696c34114f9170e34b89a488d711ac69685c2a6a70a749a8c6250c7d4d3e02780a8955f2af434a8aae941b0764506534d831641429a5c5a50c4e18329a4c08d08d54b7e34c92dea68f1a4c5875345954e1a5455153438d262be2970c69925c14d0639d82e298772f6434a8be8985730ec34a8c2aa67f1a545ef4aeb95e21a54575533d859a0e6c1bd533b8b9e18042005339809e028a82dc30520b6200a99bd32b13c31a6c4f053358f7e1f0439d878f05c64cce32584c4a6631e3c26352e3a5c64cbe34a869918114cb634a8c32a65727fc34b89dea6532e2434b8be893eb27fc34a89f496172c5434a8b0aa64f07648ea4d3b892634ea992c49308d13f2e1f48fcaa6470b348f852c987ae4b22990c5ff0d1945760b3915ca63f0b341d38378a63b0a6c31f531b8d3a1a54432478b821a1e2a98cc3bb0d222192987c0bf01824c3a98bc1a913294bbe06583b0981715b46055079a0f21a5c977507997221a6c6044ba197421a5c83c468d8d1a2e5e34c869b0d262e62346c68d0d2e1a7461b468d97461a545cb453f8d1a14fa950c69512892b7656e869b25412b7658a869715b94c56015802102514c4e01081f4a27f12c40174fe79fce44fa988c78f0f7d4c3e128802d08b94c36195930b833a03fc0b353098fe21ccc3c482e10c96130a908d21118c54c1e08688b4a60b00bc16a93038966196a7f1c4a30a863f8c26049e18d262782980c10d113d1a8607286a0a427484c66d4fe19fc2150a97fc48b0c7d4bf61598270972b2e5434b869d18592e565cd869517293c167828fe720fd2e365c686970d3a2ff25c6cb8d0d2a2e4297dc1bd0b9d4be61f38fcca5ef07ac2e752f58f8e1f42829c05d20a54bce08688aaa5e30ce41a288baa5df1a4c5c752ed83860a4412852eb817e02f4128802902c94ba607c812aa5cf143c288850317654b96287850312954b8e5fd869317f94b8634989f6a5bf1a4c58652dd8c960b8296dc90125b31a4c48152d784a24b5614a863ea5a7197c3328ad0a5431a4c56f50f381be43ca0aac27902a91c6e0c9871a9f67037c7d9526f81be4a82836c0e124dd358e110906c9a97358c6a54d3b87ca34ea968c0e50555486e02f921aa59f036c0d64397832e0e5a2bbc47d0aed17be24785ee9f33020c7cc5265807a499275dc2211d7549b602f926c9d7b065475e41dd806e077289ec0d92279469601d91a4a2df03648b7423784fe08da389c0e30e251fb607087ec8fd7120c3f54579833615e23f4c0330fd14ac60e292b0a537015c94d528d88f64a32966c1a124ed4a060749280a4d700ec935521981ba486238cc2990e31435e0d390d6a32703fc8c952cb858e0de22a5c1a10a954a0e2ee9282a33306848cc4fd38c2a3f4a7c3c2911f0d4b262438456a58f01f403f8f04a58b1244961c295019d4b0624684e921994afe0ed825ea57b1ed42df52bb8516084a95cc029003a07d295bc01d00564ad620292b38abe100a958c30b04214abe0dd8210a55b196419652aba04a01a2954c2c706f5444e12a9112a54f12442c4c1a70b1138fe0dc8e3ea45b014c0954e3387d2481269acd35245a38ca61fc66d0cc619a461f52a58cfa19ec20d52a38cfa13e41964a4187d20f9c5204c0398060fa45f05011806640421d6c4f30759152e083854a9f33039c7cc52a18852165c24d46e38dc604ea94fc1b50506080a8cfc0e7233d4a760238f92a53709842e69299837a07ca94bc1a102594a5606c847f1f594a4e32d83d5252316cc017528f9236240c19c89b0a51b0f342308446a5170dfc1d952898bbe3c927e7c1c31f9d40460699010a50f036c0335285848a09aa941c64f0caa3fc4145820ea503098c02880a0a4ff03ac91b527d80ea01cc0608021082d49be0bb926ea4f717d42025279894613028e5c1b5239549de2a68166a4eb062c0709050a4e70be48f14d5580f602046aa4d3582ee05c469a52718aa61002937c25b011d49ae0bb926aa4db01fc0dc86a2a4d703540485145807603548a252698abe14e2933c3010fb9499612d8092a4c7037410f82770ed64144358800500cd49860dc87fea4bf0b9492ec8250b89418e13e9062a307086c8c1525ba0ea08128e5c217239549660c581b098a733bc2328c52a4af0a0c8714edb9db6086c78a52558e660b92929c18b1c4d488e77b821f1e5d45160bb914498b71b7482a4c598322488a622cc4518b6310c0b98c58988b3114623817518f131160bb81711889))) (q (q (ReplayFast.packedGroup 6 0x46e431081bd281550661628c0ca82f0b146cd541588a646e281cc34711a9303681c832697df2fbc6068bf2a7e73e24a0393f2a7fb19eca00865a96432c849fe53f3822e0bc29a6c0f126994ea61e79032946b0f3ca034a33946628e41c28a3e945328d45148a2a9d774fcc6508ebb1d454e9e9d493a69e4f3cd476682551e4d504e0e9907ea8230cb4a07c1030cb529be52f927914dd3106620823516fd503633e9302a81718843198248a813045c017540785920b2c0175401859e5002a02ceed0c7d500e0658418a7ef13c45f5c4e70cb50d0e1a1869317d54fce9fb93f2a8030b440174a3587160e3c51a53ff8532083a931c05f24c54ff65af838f16514fee17b82f5058a0d7a9fccd1d05ea0b2401753f7844a085c65953b5823e0bda9d7c67d09660b4432d4571894a15c42704c37986e4fdc9da4ec59d8a3d42696cb7520fe2be258ac65906510d0e4a283431a5a2c521a1c343275d30de5e38c090a1e30da9fbc5130a222f02746cf4d1e660eec74652e5876e0ee4741497f870a24ba2b5c56b131215c44bf4c33a5ca30ca9fac9930ad2261a9f9cef11d76332a5f5c90117d6250a9f8c94312320cec4694b59867a0d1c45d4b2396b20e3c5914b2187160e1c59053ef81f603f432d53ed868225127f3d07f070e3f9a9f5c6891ea51c6e0dc871aa7d3198460d515b957e0e3c569439d873a456a9f3c9351262141449b53e3a7c625e29f2c51312d94f8e4ab850513094f8670792caa7bf497416f53dd8d26246a9edc919066e234a9ecc55d02bd3b2e05f80bd07613b162318f529d5f3abc765860b1d894f5e1e7841aa7ab1a4c9e9c69b128929862508a60a7a30a341d853cf8fe21a0a9e6c69717114f2e84e8498a7932a5c34b8abca78f2f1c34b8b849f8f3f1c76953c586ae0f0a9e1c0c10b194d661f2887e97df128c2528bee8c97192c9cb53459fb60f22948c6790cb616c62d892909c67141c60a415f82be1a4c719899ca57b015c2019293805a07ca859c67925253b3e3c287049a5b34b45d14e338d32057e0af899b02be2c4e34a89b0960f0fa49988e32942f427424a453f843e42ca234c53f1329057e234815f132a11a40af853f8d2a2692234c56108d214fc4cc47d18f22131229fc15f27862c4c2b1855708d24d9c30283ff131223e44b88961088a3b3c0ed853f156111a62b084688eeb076c50b44698d2a4f0c58985570ac618143e889930eea1a5423489ae8eeb1a549a28c07179a2ea40ed85a3088a124c1f292bd0ee91f4634a8af90fa22c1a767d35907d211140f88ecea7874f0c34b93c113394f0e49d93c18d2a1a744a246af8d5e1eda9dfc0b90f5a15d29ddc089019d282e0ec8a0aa7731da43df4b13858e0d5c589818105e14ede16a9384942f285c54653a38b421f8a9b9c3e7179915ae2b5856d12f94cbe9d18335068222ea992c5a30c1d4bd612f87270f8147160eb88b8a04707fc2ea4d81898a4c446c04bd983b64d725dfd187083d2d3e1f492790cd74c442e2415f8ac2158c0af85ff0cd64b8c30682c70aae2d3c0a786011ede26743498bd9177e304c9b94f6f98421a4c9c64c3ba04613fa589c2c706ae4712575c3e31ee63dbc2318d7888d325ac23489588fa31a545758b1308d22b920afc15f0bfe19aa0afc56102be17fc971415f82be1a642b185ff18764e3430087d082bf0b1c2b1856102be2d3a619cc3312913f8e7f1894e969f18045a752e789623e2222cc48908b1473e258865aa38b3f0c1774fe38a0a25fa619c50912d930be15f81d32389307e7e78bfb861e0de25dbc37f239e0dea335c5570cd52d3e1bf837b05264efa335c6010cd51a9e0de93a08cd72c2c2b193bb0cd61a649c686a70fa3128c34a86990c1a2f1c28783e3264a3f8c26046a78d3230ea335d3bb0ac62fec2b086a7169e4b9c60f8c33057e2f642228c370cd617d461792f50fa11a9e3538bb7168a2aa428982bf0cca0ce434187f10e660b7c0e98a668d4f128c349860d16a22f049dc82bf0cca144c93c87870d4e16942fa8c3088d3128c222850f07c6124c26084691fc71ddc3c64bfb8ac64edc2b08bfb0d1a18349c68c3b267a11140a78c131fc60f8c4ab4bfba65e2fea9dbc5630d1a4cf40a793bb0d26183434c8c2127722f6c9db84451fc54efe97d824b277b007c0168400a77715849715373888a4dca8f7c5a723dd4ee65ed83e317814ede289894ea76b2ff428a8ba88e1f1c3c1ca52e7983e128c5fd4c139336255c287897897d70d044694baba74a0de25d3cba725ce4ea44bc4ba7974e2eac6094ba797d62fec2868ba69757141c2898baaa7672564349895698272efc2828c12a763197c332866116a94ebe56f8347144d4eb61bd837d010e4e929d5c085010e0df29d4c50b0a2a252a9d3c94f0a1a25fa2c2c0c10b094e9616982d5005d4e8e4838337117d15062a08910a7430a2412552f58b4a4bd29cfc3791fa6196a9cec1110dfa06b29cdc33912254e6616985ad0cb54c965f48bc7088a4c9282cc05d20b14e5e0e982dea72b16b42d39032a727123c20b53919f4207ba9c7c3d108b51e5e3cb87a2981715ac6054a0d83b628329c6cc1f0d2a30a29c5c02b0042048a9c4c67b0b66196a9c3c04d01d202829b5c2cd26d603e41bf538586fe0dec149824aa70707645085381843e3362505c1db14154dfe1668de09823) (ReplayFast.packedGroup 6 0x21cc4208d29105932f604480870c4132be657860b197955460b981acaa9f135c20251c7810e02148e3554d895e153a16bc02d00560b5a8a3c0870112451a97bc3fd25ed552e12292852a9309bcaa3c0e9014555167d2944900a64e7aaa1c595031e06c2aa0d355128554fe475953d921a043444d553b889e186a564c699159154e634c88caa273015c0fa4b0981e2066409b4aad8d26297a544ca231612075c5444a7180ae44e42024a0d941a2ab40e98a708f97192416f46ad8d5a1f2aa9bc1d7150554d63498958aa671a5c4a15531848a476a2ded0190b7954be35f926aaa5b037ca4453f59626266a806c90103b6268a2b5c56b27ea2672387c0e52019081e14183010e1e081aa95c67b066154a6160823506d9549e2d7861ca73f091412381f2a04719bc811519986ee46649cf5525813209c2a91c1d9066e548615f8cbeaa3f13a47cf436787060d9a896c01f2259547602680a8aa370a5c18786f0aa330b241775517884a3ceaa37d46f005d35860d08d6087bb12bc1ee551583fe0b0c1825513a7f60d82a88c0dd01c2039464a4c6f83220624637550f8b2a06ba740c0df01b63a02a86c05b01ba09d405c550b8376384a867d4e1044a433a9cec0f103164e72a82c5510aba059a3b7c3cd08921dbc1f6546d808a51b2357c4a30b460fa42de84450d5d202e252880a9d6b01540914e2b8b5e3ad2695d5051a5605d471555098012037c03586bb0f0a1ae4354847f25a21a7424d55078c5e4682a82c1771a5534960bb81711a4952561418206962b194458a4e2f852e08326cfc29504a1350633781ff292934be697817502e23502697cd2f02ee38ba6c3cd871a09365e01080709b2734546c981731b45363e6c781731b3d361e6c381731b2d34ae69e81711a550cbe0dc832ea72301249c8550385da0f22a70c03729c1540601b8068a9ff0bb43f254fd8426083c18b8ff0a9f7009c20154f98d262692a7bc0f5026d53d69f78122a9e73e8470954f1a44e0922a77c4890a9a3b92a76c4891dc953ae4598693116953a60e190f6a9cf14ec0b354e5a44e3f42867d0cf0549538e13c902e9bcf06346f354e1844a019aa6fc03300d1537604688e6a9af0074a6b436985860da2a6dc1a50295536603f807d1a4d403613d900d25a1535e0158402a143062c85090549e1306d41024ee99dd2182c78447658eca1b1a89bc0e3226d53560e182910419422e07b908b0289534e0648144a89f03fca2754d1890e0f5c20f54cf83e24424a66c2c506a2014c17854cb928a26740d488b4a9934a0c52785cea98f03dc0a454c58532084a401c10d1005530e23d8496a983122422a54bf8cb2194c27f54bda5fe18c430d54bb86a23fb2a5cc35122fd359e02b8d66a96f4eb407f802ea96b039424b54b382fe059a366c05b0d9952c62f390f483df07bca248fd0a8d300d4079817101b6055ca348068977f4ac420f8bbf005a0c5c10854af8332137ca1b54ad8dbe407c08941cb849a09240e5861aa957164c0c792cea95312fc1f554a78b521872a52c3011e99528e06e806aa9431adc034549f8b5e46baa4ec2830729115e30b84568f5f1d5c3d7549b81b606ac8398068a933195c327832ca92f474c2eb549585860e1418254938f721f3c8ea9325039e08cc1355491848a4b2aa47d1af048a4df2836c03b20d94b4613d92d09f33069c7cc526581ae49928d2c0d52349523616983789ebb11ec7ae548b831650daa44c425007201a2388c7110d6e521e03380070409316603e8c58855b0acc15680cea90b198c341548380aa3f240925481808e01c2a3fc7b90b8951f60869082a8f70154200547985960bc298ec28d263951de138826f055a094297ec09925f951d60a09473a83a13faa38c141065951bea00940ca8db039c05252e5a5ca3cd41de8e8e82ab035c0aa48638d2e218aa35c6570c9e0caaa34c6eb0d65519e25184c4a8bb0e1c4824ee19d9a5174770546580aa04a25bfcb7f1745518e77a821b19a551862d69438a7d3086c80851cf8cfa473a61fcc3f27d1517e1378271055e0942a2bc8d5287f1a5446553f383da4fca981c8bf067e241a859c63328ae18fa78fc23504b93c7625390b29c6f08d4a098e370c1d3ad6317861c9d6319e49814d5b810a021c1bf4d4b9a963c746ad825b1d61359e044943e9ac3069c1bd4d4d9a9a3c7c6b382591d7d35366a6825504b635826a6cd4d04ae3ad2a2ec6911dbd516e05d80c505755166144824c9b3712bc6cd545785120a3c30e545585120922a29c23506cd51460258072a89f06740a3502d819240b28c2d1332309457e776915ea87b1574a1e513d807e44f2a26c1bd049d512e349942ea8930b1c178543da87a511e4ce8699136151162d4863d0c39510e0cf8ff4a35300a48d454419e2633c410f8f3ea87f0f44017543d8d2650ee34a899aa85f50bc481539ba73623e2a1cc01f005a4ceaa1bc0f1026d50d615a82709caf3a4c7878ceb1e76375488b8e56a8671a4ca18c699133950be1a288d4a85b03a4a02542b856a09ac1e2942985260942a13cf250c7d438631f829b21c1304e61b8693182508e6305823887bb0f7422a5425865a0ca40d18146a5cf505ca0692e69e67336c799821f1df94f0e05e93c2a847128c3f35421852e083aa0fc29b0c75507624684189883310455e4b7f96fe0e145ab541b8b52)) (q (ReplayFast.packedGroup 6 0x345c2b68c4300de007cae38d190d2223522b6d5c5204e340406d805b034a345c0d18d0d21be061c03386b720e21c043a4856d29aa341cad790ff88fa344a2b6d0271a02069468b81a31a1a437c0c382f902860c544638d0b07720d3c1a481b105b215b4a175027a1fe409a849d0931a05409e6808cfd1886437c06d90271a32571c0dd81c31a06341c01b80670d621ae436e86a92b7e444c68655bf830e067cadf91f7026d409e6218841204e571601b95c51a05409e86f902701b6061cae48067001e2972ae4c05b21be061c06d9027215a412c67f8287033e343286fd0df21ff179c05e80c921fd437e0648c430bce3fec1098d032b5a089c67e8d0b061e437c68055c7819243da889d1130c59437e06490df1886036c68680cb019257146818225044e3424685863d1a320a1c2f3820f24562efc68384dd16fe01fc68b848520a557160649092ab87535403f8d06ab83037c36655bf8bc213740169597891e107aaa1c2811a3209d468485e10ff5549e0d1814ca487037caa147d788f60f34224462d8c7a34222bdcd1908fe03942e88273019a137420787d719fa01740cb8f091a0a0a442f68d07244a1ec4314862d0c161a446888d1723f613a42bd4f09832e017418087db20ba41bc83a801304111f6e007801124851f5e20987d68af715ec2a98d150bf2304a31cccfd0332345c0c88cff0ba213740dc8f091a1a0a34684829b1a3219e406680c5082618e4acb8d110c161f6c6818fa1005e04147d54f0984e6065c18086e30411281e0388c428c7308cc31c952684d3174468a82730096015c6218d0301be10a4a8086b1207e09a468382911a0a086c78442699a06174411992591a0a0a2c684826904aa0894503475787761dac37d90850eae0be418a91a3223233f41b18cff0e5e06ac07795b2ab7b062c0c695bb99fa0c7c686530f8202503a92cc1b704fa086c10247fb81d6310c6808d1301a202fc3fd8d0524b2435c107525981a203ac6218d131a021fec68280bf041e03440758c431a2634043fd8d05038a071c016818b00b6030420c841f28ba108426e8d152a02165c35886b720e21b7438095af0276496468682f9076a3b2a86bc47b08fa344468b8b7f29a11fee03f818b04fa086c8c187fb1ac6495c17c847d08fe342c6868d171a320efc86b52eb828a33f28f1c18f1a0117ae14b8029020a17ac32d940d0cf208522f5c029052e17ac107516589f2345a420c47f1a251e860d386c9908216322a5c3750a96069c24691fd01a20a4c3648d0901d6482c6218d030f4234148c18d6305f2459468547a1a9aa48ac33d83190bda196a364c3750a9612340d391fd0d9234447cf854d261e13dc7fa86190f411b26add83750a9612340d391fd01a20a4c02e808108f61b4c3b986c91a2a4b042748d0f2402105c1e68449005a182412846c981a2017423d808101721c041ba80870b2e1b240d8816f076a485497591e3003a00ac2d793fcab7701748e6941d23ce34440158d15242a05bc36455b98092340c10b85451a1156de21c85e723d61062adac0eb019d56ce0b78164ab63063413c876a8eab0ee40c6807f04fe02e4756875502de44641ca8cff06c60592ad7c07f04fe4172ad6c2270436342c18a8d04a3e70f548f955aba9c2019c6818031037600e401783d51a1d56a60c3818b031233f467f84eb01fe051aad3d0bb1a2910fe21f9450a66b479c2e885e7266953a6139827504ee09ec6838d0529d23462ad2c3bd0361568e23f8d18a1ff43fc107406b81be01aa390c2810e4156868228cfeab3f0f347c78d0ea4c301fc930559d85f2566e6839599a3c633fa3edc21704aa1f6aacbc54d1f6d0a9e13b805f0ffe421415381b303721ec41298d070c5247847e8860906e24e12acacd0101da06348ac8d0c8e17000c008870aa1c7438c67e559399fe56460c48d00ab1f0eec686558d9a0206248c98cfe8faf0a1c23f84170832137427c84ef0ba2345c68a8691033618b42bb87ad0fad562e2189288ab1322944558511116534ae1778fed1737014c09247ab8b2a1eaa5aec5f1298920266958808964f2d4c5cd838516f92c7e58f8b27071e2d7258fc38b070e2c7aa2ec4ed09ca196a5bfc4f309ee3fc24bfcb5b12fe25125add45d12352c865908b7e964b2c941c78b5aab0f16842eb41ab81b606aaac2c6932b071a645585563aac625eaac0c4fd0cb555fea0091beaafb050cabdc67d09fd530e46e8897021a235a746d2e51d1950e69008dd29baf50e46eb84651a2550e623384611a21426e06f909b2985101e01681c72872101a885c48f221617c4016841eaaf303c4397557788fe45b2abac057080d55ce1e6957082570134095557188c2530c305956f8efa1db4224556d80aa04aaa61c461298555ae45c88c5021a22528b6c0df22d955a684e8496aacf0dfc0cf8378aacb06842a38168a8bb51744835563a60e240aab0c6570c2a4a2aaafc65b06e2188258ec38707162c72aaec8cb117e06a444a555b820a0592aacc69714ed555e1078330aaab2cfc5ba83851721554e4ac94ed8d2e24c26cac33711811516075807488df11bc2a294ec9b2722fc34b88d49b0b129c9bc4d359a6a364a694c083010e09ba43ec01b004a07d2416c693105911b6046846c83ab07546c248739a6e38940ba8d9490af05d469c48418aa2162a416c85710fa) (q (ReplayFast.packedGroup 6 0xc8601580290e3217c430982d12add02ae1398fd10052083468985eb1a22121c1d682811a0e18647e880b7016602ac077802b05f20b4418f8321281a196c67e8417096e415421085870dce117c92545eb875a3f44139802908864bb4168958d1a1a0c7c2f591a1041d17ae01585f12b2e12cc2f58108ab1b0b441d68fd100560a1c13f8d191a0e17c430a956fa81a565a976cfd104e61bb6014820c875b3f441398029041a3f44ab78d190502341c97682871a1a0dd467f802b004600749d2836301de02c417c831f19fa042425b83ad1f6e345c6888ebd0dda1b84822556f9fa209cc01490f69fa309cc01180290162341413b827d1a12341cab78fd121d6092a7e8cd0504fa341c1418d0d1fa20dd40158023003a4e94ab782851a3200a430a958d1a2e1e84259930509f60422ac6cd0504fa341c1428d190c2e344430482831a1a3f441ba8cff06c609dc68480b1004609ccab795b51886340468980b7016603bc01585950a7a3af437686f320e21dcc3d9844d0aea002426e9393084215b27e8cd0504ee3424058802304e655bc1418d0d019e09f468380291fa20acc8db556f9a0a0a142478d18a2f345e475e50f38916184c9105031833656341888d0c978b47346218bbd8862343c5dcc039140f164423e916c881b02c40a341c7a1e62dfc68b81c5038e517468a85911a32070c683828100fe11fc813802d003e103420c94b1084210e46878c4300b61aac8fd84af1fe213f467e819920165222355c47f1a22375c818860b079a55ba206cd191a0e0a0403f90270182121c2068d110c46182c50385738b2211fc02d8429177a15445e28bb9093615cc35550f3805a107ca689597083611e42468d111a32345c8798d050386341c3058435087210c468a8c431a1e48042c883cd2ade1fca879c48d1a2e11e48794f8d831e3e32879c421086a10e42188d151886343c9008591079a00e43f990f30efa086c3b68d03089206f43058d06ab2b065c838805d204e56bc68386b1001e1dac1418d050bc248aa885c19700ba409cabb958f0d6241c436e813b20aa1374007921b22163462ac7d0272912343c1ea8069084210a468a92830bce517420d5577832e01748138003000a00dc82a8d030dc2293c2f88d19243711fc143905ca177017c0dc807f204e088417d9017201e33fc83a921b2b5e345c0cb8cfd01fe42eca51d1291a294cd602f8d0700fe1ac43b593239a1a063468052ab843e528a921c42124861c4c68b52439a1e165c21c92431886346401c9576a48710842cb9027091e0a7421c85df21ea310c0768d0f29121adc35d87010f0a40c4044959522b2563c0d85031a04e34446eb847b0929401624780b1051e56d400d8fbc90cf137429d85748dc70efc1d8456d81b601a22a5c3b5204e34040c79031248508e61408238876f0edc0108fbd1a1253a468080e107ae344404083cf1a1e0f6401580b11a2611dc6eb847b0a9634542cb8423092a219c3be877b0eda1dacad8928d03160624686853b19fa33fc8a484f9029a4c8ca21454b9a020384ad4933520ee340a1dbd41d076e179c68243b7891a105c27c8cfd09e61374a0e85d11a0202c468983b7204e176c2ef8fab1a320a1462c8f090a9633fc68695b9010a0dcc03893fd2009152ea0e85d1091a105c26e84f919fa062c2b68d0d204e498462c8d070a9633fa1dbcd1308fe0eda2b6c3010dc652521dbd2891a3102c61db8c4301621084ae243b78162108468990270ada34140658429084a345468790f5219a4b042e885df09ba13bc68b8d1919fa56fc1428f0918b234340cf8cfe8163344c813856d1a0a02c423f847d08f6346468b8d11034a069c0d083d719fa343467f8301076e310c8228faf0d6e47deac58581a912343a1dbcd13016211ec688847d1a2e0edc68a84372a3d0ede2b68d051a2602c423e8d17034e34340d28cfd1a0206848fb847b1a220f5c23f8d19204e165c8c886e70f0a127422f92c90b0e18bc2c095968163344c0c38d01016234340d1819f034e33f48fb8d17076e345426f81370dce18b63c28712876f18b4ae340b19a26409c1db862d188602c4680856d1a0a017c0c38283255633f40d28f8d1a2d4aae2b68d0500be344c81380b1030e0a0c82e907506020824009872e8163344c813856d1a0a032c040807d0162344467f83d7033a067c0d08cfd1a1a345c78484dd09be105c21b8d148c5b344c813856d1a0a18b403e8003001e33fc0ce819f19fa343495591908c5b15b468295d11a32574c13b862caba7574468c8d13204e0edc2b68d05030e43b410f862caba3344c81383b70ada341402f8187050a41748769071043652240348d031a1e00c41e784310b9a4ad2ae7c4ef19f9573668495cb8c7a3462813c0e31a010ede2e883b7188610e48135113837a09841255027819602f46cb8418876f409c2b68d05050608040fe8d0d22260eda813c5d10196409cae4d0f51a1d409e689856d1a0a017c0c380392912409c35881ff0dba1dac03e800f19fe41540ce8cfcab8f310c05e9236ab8b02f403a55bf890a120468c8d112b430f5c9445113a04a01b2813c56d1a0a017c0c3904b00fa33fc0ce819f204d437e9138250a04f438c6864f8781c234021dbc1a3033e568467e425581ba0edc13c90cf072a094c12a8d0706c63e1a2b6d0df017a409c0d181a51a1a) (ReplayFast.packedGroup 6 0xac09c8419017233f40cc847d029610e4621414b805604e420c8421083e137405c8cfd015603bc09b90511f5e000ca504139817233f405580ef08f212342438d171a22344c0cc8081204e41446899027017233f402e8479091a345c0cc80ab090e3444040876b0d6200ac26e84df0836345421784371a1e522462140ad815a123468b80b919fa11e40cc8d13204e03bc05584871a22020439740ad9a2600ac05684190ba2105c0559027046e345c2748d15076e310c1908139085234243728faf0296405435b8d0500d2001c1044321805602b420b82371a2e13a468a80ab02721b947d7901508521adc1c083651a0908de813802b015a10642e884170966137405c8cfd015603bc0cc847d20de01f43ed8cff1a0a041419040ad846e3ebc35b83ad188602b4682814b1a12344c1c0cf8729120656a588d0e829700a40a5828b032902b61d68c43046e3ebc35b86e5202a1084055836507023424056814a875b08dc3738785086610dc6808d131a2a490c684814b200a568a1c0c4310b02344a1b2c21f2556001c1014237817233f411b83258316340209cc0b919fa03bc26e8138846f02e467e80ef20a9052e05c8cfd00ba02ac077802b046e0a2c14682891a0a3434683819700fe052c1d6905c846f02e467e80ab01de00ac01180b1019e56d40688c431a02062c82a872f1f5e01f400186b719fe01a408281070701065642090f71a31052e3709075027a447471f4103891a121c68b853d1a2102e605580ef005603fc080810319fe01f405c819502963464147829b052a0a646848d0d1a0e34147c3836500be08dc2bb8d170be6344475e8481207508de0a586131a31052e08181011f5202e40a58d090516341402f819501fe33fc03e80ab064a08dc1d686ca864b03fc67f80b9029634241468d0d0512341c1b2828b1a0a06e40ca80cd015603bc01590650dd608ec0ac86090c1614ec22e8d10829702e40668103020200ac014814b1a0a0c8420f81410421052e05c80bf003a052c10f90fb1885052e7c381950172033407f8cff00fa00ac0a58d17090a0c94621844d0ba217ae21c8418889b3e1c05f91cb2036340a192c19501fe33fc03e80ab01720334081810100560c941c0c4211f550c9687686cd0ba200e4ae4414b8172040c080802b02950c8e3f68d00829703340a5419581fe564a0a5c4f91f52107a05ccd010646346442080ff19fe062403e80ab004602c41c080cf01a20c94682805f0da61e140ca8d11020200ac05c85d129a210647df84211a2e1c4c68940b9864a341402f80ff19fe01f4055802301620e0406780d10172411c0ca8d110bd6052c6868103020203bc01587fd24c20be468383b306c6056429d845d0c32196c27e85e3083d06561918d190906008c0588381019e03440a58d0d064a341402f80ff19fe01f408080ab01de11340a08fbf0766345c1b1819520763af2226c3231a32120c2f5802301620e0406780d1029634341928d0501fe33fc05580ef0056107c2e887190d92345a191c0b10296343407f8103020200ac38d83230cb655840a086ec86470e0405880ff0202040c0a58d0d0e36113468885eb0046033c0688cff015603bc19183b307620d8c1da8fdb1a120aac39586eb1d7a345c27d87a08c27040408185e8889b184c30b844d0cb51c6e1c0814b1a1a040c08085e9283d1c6602f807d032a1ff405c82f9208e45e2376c5af2b2d17ae01180b10702033c0a58d0d064a3414081810100563eac21c8c430442087c6858d0906220efc765444d86464a2a1c0c381064a34141d6844d1a0e06e423c80c10296343402f80ff19fe01f405580ef091a121c2478d171a2234640ca853d0c161b4c84f877306c61facacf8c430442087c68591611a110e061928d05075a113468380ff19fe040c2468487091e345c2a78d111a32065429e860b070229aa226c0ff19fe564424380ff19fe01f40558479064a341402f80b9208e123c07780291a220e0412883631d7a11321c0cd1108f201f4055805f0da61dcc30491b9070214f4226c48d1a2d0e0623c802b003a113422583cd08be343c21884028297052c247814b020604042f4802b029615dc0a583ad01fe33fc1928d050056040408186ed0702411c1c180ef0052345c38c8d111d7a0d9468385eb0c2a196c27e95968e3333fc910805f0c12185c38d8d068ddb15dc68b84811a2217ceacb90f32b0115de27c95968703052c1d680ff19fe064c1928d0500be01f40818101015602e487f8d171a2611ec68884f90bd253420a5c3ad1a3203fc67f8193064a341402f807d0156052c11b80b90f5a0e0426e80ff19fe064c27c84ef1a2e345434885771a250e0607f8cff00fa02ac0c983251a0a017c11b86d30ee600ac1c08d1729a2106c68884311a2614f49468d0e870300ac8bd4237820203fc24284831a2e34447df94d0829702c411b86790cf6052a11bc5d11a3203fc67f819307060c94682805f00fa040c08080ab01de00ac00e80290cb616bc2d385eb1a0e0e040dc83650be608dc11d82530c16344442080b924c2411c0ac81f30a76340c7ce81d71a2e1a445be45f380fa02ac077871d20ca411c3658159090614ec7db8d108bd70dec12843ada04e344a192c6ed0202040c192865b005217b410743218bda17cc32d40ab875a3f442f58d110642346414380ab1a19))))) (q (q (q (ReplayFast.packedGroup 6 0x16c23c848d090e123c68b8d111a321b24818819919f91b26305807f0fb117c60e38c430a960884685821b1a06344c8138d0900b602c4878828925361234243848f077e343c68b8d111a323404686842501020a1485e454b9a26409c68483650162152c68585f121e21b2423c848d090e123c6818d171a2234640da808122c60a1480a86e50ffd17c62a58d0b1a26409c6848365038e310c02d80b11a0e01fc13e906320ea40542f886e3019e11e424690851a2e1b968188e9f19f91b8e6838089106a1b8c68845f19a0e01fc81381c71886016c147828d1a323434991921a8a97344c6848365038e310c05885f11a061b2468390630e1a40fc83286b10a961b946888089019e0a3c1468d191a1a11fc85d46e58be2340c3648d071a120d94831870d20ca40fc358854b1a26071c62180b1088611ec85d8d0d051a033c41a86e38bb6177c3118d190c1620da2a5c1b904fa01fc6898d09038e310c02d80cd08f21234243848f1a2e344468c82390a964302364cd131a12071c62180b121e24a6c2438d0f1a2200e4212909a8be3344c6848365038e310c05885f10d6240fc92c91631a0e346424790f08be3071c621902721a50a2614492408ae717d4a6743659a261b2431e8d190be234142e88365239a34442418081050a071c621805b0162409c2b9828921e20aec24682611a2e340c10d803723c6412a2b9d0270d9218f468c85f11a0a17441b291cd1a22120c0408285038e310c68381b90c161aac68783cf21ea106ca0e936d1a2e094c30f82390ae61c7c68a8e9f2b9d1aae24184252ae50d9621085f11a0a18f468c8285086a10c46898d0f0dc602c48788d07038e310c01c8d13204e34542f88d0508fe1aac04480cf051a0d92355c6ab1a251b262f88d050ba202c431e82b11a32344c14286c9084210d42188d151a1e1b8c87880cf1a0e0224355c6ab0b2e3402371c48d0d72345a364c0b11082071c621805b0be647342468d111a2e02042a54365a66a0d9235cc4311a1e10d468a81c71772310a309c7090d7117ce0678027083117c62e8828b038e310c1c08d12877b3fc410743b7a2ca33f20e3c1c71a3210e4944802100e5071e689847f0c4a17cc68494e9204e34042f88cfd031610e41de81c71a0a0edc03f808100fa341c6888cff1f3e473426e85d10fb63c2468682f920f90ede21c8613076e345a309cd13204e11fc2f88cfd00ba17cc68494e91a02062c36987b308721654874845f0c2634447cf88670b0d184e68994512401071e21c8d130bce56dc8f592b1038e0f6c20e91cf04210ef621c8d1308fe17cc68494e9204e34042f88cfd0316017468583bd076e345c2ca86130e061bec354876b25a201fc007821d1a0e428468282f929a917c62f88d128c273e1cad245f1881a34042f8818f22c91036055840c8be317c468485f381d644022f8c5f129d2340405580b10be6342c1de8d01204e02ac058814709de13e468b859d08fa205c40a902e8be710e403a927d028a01cc06084f5061a00847d545f19a0202ac2ca85972b4e345a2f5c04900e516060cc819b2b750e061c0848f0aef071c8484381889a02c46f741ab816212340d5828b089a37ba0d5c48d1a1206ac20f84dd09f22dfc67e83810d621b74108820f05f20a5c09d81971a1906ae0d58d150852409c01683cb079e0f5c6878d1108f648ac9ff8d072ae234620d5c43523cd0656ade80db05f2016c05580b1032a34240d58d0b07721d544208d191a26125c7d9847b08fa34546888d170be213a4a684497844e340c2f08a4e8357065468483171a25065613f807f2b7a036c17c805b01620a7424b875708f206ac2c080690aee06522c0c479007206520d5c3bb0d6206ac3a88363234515de21084272b7e345468b85e723cd06ae05580b10d621adc3a88701223206acad98cfe892f342468583bd04520e0c1e388be889b4aec5278d03006e3404689805b01a202fcade83171a16089c0339071041e48ac86b8d072b5e1fecadd431785f20c541878317061633f48858d0c875b00dc1b2c56d1a010c8610f8f8720e201b2153cf87093504c668780390852087c84d8d110d761e1435c86a90d621b74214821f04ee3e1c0588487239a534487a84dd1a1e2ef468b84f919fa052c68682ab076a04c415390c302750a9e05a819106ca33fa098c0390d6240fc3598429043e09dc7c3805b05260a6c6838d1900fe403c23f876b2a1204c4936414b99fa065c87141398b52173a05cc3cf2b1502b60c7921e815702e467e8325017233f405683ad1a0a0bfc68583011a1a0c84621814b0272174417c80ab0162113415386e31a110a9e05c8cfd0642310c0a581390ba202ac077802b1f0e087c153848f0e223ebc09b84dd082e108438590ec854f02ac7c3814b027217441908c43043e498468380b919fa02b41808d0d05f23464153849700fa0ed4acc44979f0e0a9c155801124b61cb2226c28d052634246838f87043e49821d6c5e702710c8621c801d00e508de689847d1a2d052e09c8d1308fe177c68c41399a2600ac09c8419084202e467e9027046e345c1908c43029602d40c88cff0862343ca4486bb0f0a125c22f8e5f1bad0d9601c90272136125c688845f1cbd052e0158139083e02e41908c43204e137467e80ef026e052c7d7847f0d6e47dc68c4321805604e42f54237a04e) (ReplayFast.packedGroup 6 0x109452e80688367344c0e3810301da040c06881c71886016c0988cfd032e417437082f9015602c42268d010cf60c5c822910b1a1633fc16695b31d59065617c813119fa34340cb810301a203040e38c4300b6495c8c1821f1a063424689814b82661dac82e872f0d6241d400994890412343c2e890f48267040c689813119fa03440e38c4300fe003c683905525363ebc68786b7291104c60ca8d0503fa08dc11d81031a0203440e38c4300b604cc1108d0b062234340c682830ed601fc68381951a0a071c62181330436340c08181311a02344c068929b1a1e522431e86bb1a321e14420814b24de3452099c1951a0a07f417c823b207e040c6808d1301a2071c621805b0266201480790711a0e06cc1da820104aa34340c694950506486c2e8876b1a323bb423d86171a2109562068d0106220dd46859449030a0d0c418955c84030654682823b207e07f417c900f1a0e040c098920b1a064a7c8998d0c83670654682823b207e07f417c900f1a0e103433e81030262340468980bf038e310c45f82b304025154a7881b309ce080c68a80b31f6508060ca8d0503fa0be411d87511a020d8c1cd8d0d031a52720cac1fd05f208ec3a88103026234040e38c43089a0c7c18a95bd1a1a342c1dc819506c60e5414385e11a3106560e38c43020604c468081fd063e34340ca8d07062a342c1dc844d0416515490582b31a0656b445f41fd8262103408181c7188607f4682844d0cf209520fec1031a02103427c8d17031e344c23e84ef1a2a165c0e38c430852167411d80d100b607f4134840f148e2cc4437820084d329cc5a5881b040307ec3b541fd82063404689840d09de34542cb84f90b3a345c11d80d1038e310c02d85d1178a344405681fd040228ba12ac103081a02fc27a86f08477040c098840d038e310c11d8d05089a19e412a8d1509ce3fc484781031a26340420682551a2a13ac68b85950476341437d80d1063e0c54ade8d0d1a160ee40d84255881a040c0e38c43026208ec682844d0cf21ac468980d1017602ac21483ad2912340c687908903760c748f9423b8f321ac40818d011a26103426e80d1038e310c099821b1a06052c68a84290b2e15b4a4485170062343c25d81ab8b9a43720a5c4ef081904ce0818d13081a03440e382a7188504c620684ef1a2a071c62181310852344a098c40d09f2345c2778d15038e310c68481311a0a040c06883210efe344c23e8591093504c60e38c431a1202c40558145062a342c114831f1a1a0c74206867d05f2040c06880bf017613e468b85812b561ac43a882552125040e05580b1020604c42468d17033233f40a381030262123468b8199029633f2098c1c718860d940d58d05043e040c1348cfd032e343405891fd1a0e04c411d86b1207e403c09988c684d304c4206423b8262344c0e38c4306ca06ac682821f1f0e01ac0368d0f0842432a098cd13038e310c1b281ab1a0a087c7c380b1047634348fe8d0702621744831903f0d6209a4153c4ef294509a60e38c4306ca06ac682821f1a2602c411d8d0d23fa341c09885d120c640fc358806b1a1e103c0818cfd0322066467f8d17010a13cc27480cf04d218e2098c1031a26071c62183650356341410f8f87029633f40cc8d1709d23454214806d21ea04c20a5cd13029606ac6828365038e310c27784f91a2a345c214859106421dfc153423b8206065c0cd83b68207344c0a583650356341413b81c71886087c7c380ab016208ec68381031a1e00e4212806b0d9a1ac40408011207e3444101848705f247f437241038476341c0438d1302960d940d58d0504ee071c621821f1f0e016c05883cf020641740408d11090e47f40678d0d052a0aac2e8857b0e160c8e2108f9e85570204688848721e9040e11d8d07010e344c1b280b10aee040c20c91fd019e105c68682950af5040e83a81c71886016c1b28f87029606ac6828277090e344404086cb0dd6087c2468d17243e1ca415583b5019a08ec68380b1064634341d891b705f20d8c1ba820319fe004c081815886470d940d58d0504ee3e1c0e38c4300b6121c688821f091a345c90f8729064508ee689814b06ca06ac6828277038e310c10f8f8700b602c403f81b924c2489482e85d10e3e1ec4838806b1a1e0f3c2bb91cd1e4a10646888d19019a182c387823b0c560ed41c391211a1915de0e38c4306ca06ac6828421064101ae01c842500d5052e68990ff1a2e0d940d58d0504ee3e1c0e38c43043e08dc0a58d0d08fe11ec68c8d11011245621c0c5df241d08de05580b1028e13e411b42918a8e059a0d5c1ab1a260e041488d070532346406683651f0e071c62194b10bce343c8e686ab1a2106ae68981c71886179c35c81ab1a2d152e162835305e10e0668985e70aee179c058848f1bdd0d960e38c431a12344c1b28d050516179c1c043659a26342405886e306ca11fc23d8d191a220a3c9dd43659a12572c68483650be2341c13e8d13204e071c621805b0a9601fc82e90751c7e0be437180ab01621b246888089019e0a34372cd0d06024baa364cd0906ca17c4683827d1a26409c0e38c4300b61b242a5c6e30be2341c0dc81c71886152c1108d0b1a120d9405880b526460a341df80cf0c7a0aec0448d1904a6344430587208dc717c4683827d038e310c2a582211a16344c8138d0906ca)) (q (ReplayFast.packedGroup 6 0x14349f247bb9292141c4a547ad98663f8c4b846ed89ae1bb23d0c0552a9d1e662d393788f2f0b5c8c3477384260a5c1bc4765848e07323abc2c105c51d56195832d052e0ef23a8c35322fd1cbe1ab872985de194c34547218b424d8a38fc2c525cd1c761148cb88e370b0c3f1403f807e0fac3b280908e33076c3dc87330f9616fa281c5031f951c560f890b903e91c4688a86208e1f0cec476470d831606b2385c5570aba4a9a336d38b0b723f5400f81228c9b1684336864c8e130b049ef47039b9e37146c18c691b46499c6de46f38dfa1bcc76246fd99d2118c67346f3844e088475246c9909a385a35ac6b50d92294a376c055262a1012372c909067624c2371d187082d1b3600f802902491b2652186b507c6292235cc055229d1ad65208a42892f119c24b46ad88ce11947b446ab915e25d408688fc88bb155422e84768c73068c14b83a88c57109ca5590730ad917c689b86fd2245179624090a48bc30fa46c0458181fa44fa2bdd5150d5a408a2bbd1b503d2173a2b9c0f902cd125e74b84651a85113e02680a2881b154c2af840d135e113c24b8573088a30a42908c0e8ae710344d8855f081a113c24b85590a56148460a8bb50bfe17e460c8d3b1835125e5f4852117a1113e2af896b081a113c4d8852b12b1113e4d785530ab2113c24b44f185e23824165814889c3461c20d44978a0213744c9856b13561294405879709c1113e2ac842109ba11362fc8536881b1564a1843df83b24dda1dcc69917b50ede11991db16f5071e0e391c905e908de0ec823705c90eb61d683b71916086c73a43b7844a085c64343ad9cc2321410f8e5c82a700fc06a817302a6055a1b2c029003a07ca192c24504dd0c861ef845a863b4d4c1154317a7d63dca18acb0114422a1c7148b0285774cf48ed839b01fe48ac19842b38c5e527a155c63322a90a9e8e8871484d3501c17a4255a99a52e211dc2c505de46fc0f38141005d08de41285c0841b194432c832a84134d2c2d287ba840b0324107420399f233ec3488ce4840319dc7f5936506560f049418beb289d07f616081db2a5208d495f817505c507be086923f098d071e1f983fd09b24fe20e1c6d9022106ce1228620832b079c09082f4826b195c327832882673204721821b1c7504c6074804f014a158c833410381f252ca05bcb5b12fe0e2c1c7891c8167011c8be400988fa0364231853d02ae1bcc82387730d86111c00480908163067c0c240af81c645da055c28b2112293c2b982ba8023139c2788ff0801f113c8d04007800e0be400880af1a09001e0e3810301da00446828007026233f4081800f1a0e550c099400f816634340088d05001e04c467e81c71886040c06880ab0162070c09a8cff215a00c401b8d03209209840f740b38206344c0088d05001e04c467e81c71886001c05b80b301a20a1cabb8d1900ce1ac4aca8c5a826b0dd490a85571fe900460088006801f001c0078d05002309dc14295cc801f001c05b81c71886003c6868279050e34246898d1903660c5c24b8d0a801f071c09a8c42800f071c00380ed0205001e00388412b95001e0e38c43001e001c6828011026b02bc1878d0b0452089c6848133a12a340a057c103017e421a008c13119fa0c9400780071a0a00440988cfd020603440e38c4300b6412c00280370e5e340c17c8194802302ac058807f010201f46838d1119fe0dd42a48ff4800f004408180d10266342405783b50d6a004408180d1038e310c03381350006001a057c011001e04c467e80af064a001a09ac131064a33f2003c1331a1200440988cfd0206034406081c71886016c3b5905d2096498c3589075000e1374036820508424352057c13119fa040c06881c7188601fc03e80af1a0e33fc939813482670044007813119fa040c06881c7188634040c58d63026a342c17c83bf026601fc03e959a826704c467e81031a02062c68980d10182071c621805b0ed6412c3588005007244a48288d0f1a2a13748664011801e04c467e810301a203040e38c4300b6087c10d82211a12340c68583bf1a2634040c581330ed61ac4a4480111a1e001482884dd02970f3c89a4133826233f4680818b00fe01f4ace81328023040c06880c10176071c62180ab291201a468784290b9a015c68a90dd0d1243d486683cf06be500478e400f826233f408180d10182071c621805b1a1a065c0088d091a26003c68283012306052c681400f802234240078d0d0367071c62190891a0600dc081844d026233f4689819701a2016c84794d5038a341c2f295af20e2563a008c00f038e310c0088225043e07f468181bb1a09004608180d1038e310c0988cfd1a1a065c00892571a09004600781c71886004401b8d03032b06ec08180bf041900460988cfd1a1a065c0e38c4300b6040c068904b001e34340988cfd020602fc03f80030022341c0ca8d03037a07f40d986b1207e08048008d0484030c0410141fd820602fc0e38c43043e083468241b3820603440e3806718850656007813119fa34340e38c43044a06546828301105d0656ae1800f9a1a065468281b303fa343c68980ab00fe341c0e180811a22040c6b38d03001e0be40988cfd032e03440e38c430402342482a902529c108060e38c43062e342c113880483fb06cc007800305f204c467e8197020603440e38c431a26) (ReplayFast.packedGroup 6 0x360e339868a9b03089465d41fd8f6e1f043a587270e7607f2254c4a91f09358e32d837729e1353e349840c978b015c8c74a898c36188414a94f085270a4c5e2442d8b4210b2506c69326dd21ce5068a8883ab21cc0ea4d239a4605d40b98da09a47001c0b88d4290e721cc0bb81711a4535163938f1e9a8302340034d3b88fe12142418f7a9a6306140af8ff49a3f01ec0408d309a3301f482c4d1780fe01f472540ad8b2a02b24e5c0c3238e0eba049c47b08c6125484e8092937703640718d44936b473ca37484d80564b3225bc69313cd12d632d84b7096a00ba19ec33d109a272c19f89de909b0cec1a389d8867b26cc4dd833d13691b2642686c91a3e119c70e4d1588fe126a637c0f5214131b611392868ecf48b4ab685ce8c9b4d04326442d8f7a1d9c3e485c1085a086c2eb4c2d88ea3952608c1b3091646ba3b8cf850cb51b5e36b8189032237aa36bd2531bc51b566378c79031631b2352c5b704861872350c6a10322062c0cb8e2c8d431a840c481931bd91a866f38dde8d3f091413644578916115a2f2c087258902b623d80e3015a436a278c19f06e6556a1d4c5a103b2170218fcc11185906fe7f78682837350747cb41558eea289c08ac1d703b22a32089c4af09fd043e23f86a080cf37340899449021e466c72880f300fa3fb417b82f122ea0b2c0338f3120ce482c8448d6f1e423bec0dc805f022a05140a6c1a3078640b208ac03b04a6079ca0383cb0d4a1b048d28e8a80cf0bc4165810f1fda019c7ff8f4a80cf0bc416582f71fda37340899449021e466c7288067022a35bc0ba81551e42534c904406785e20b2c17b8fed02265124087919b1ca20b646e681e700ce051405e806f1d161b5c66c41158226013c18f80a0821f37347048e8b0226512416c8fed05ee0bc40878d6f009e0c7c83380a31e6206fc0708e5102e240ac66c8035112a13c410f814d1e95043e0c580f1007605dc06a810f20421b6437f90c68227512416c8dcd02de3fb417b82f11d160b2c08a8e09022635bc29f803b01aa13c47a54113a056044a08ac113289240ac08a818482270bdc7458fed02de0b646e68cd9006a036c1d48f4b09e2044c70444f1831a03c408790210daa0eec36e8f312322422477d43a985e20b2c17b94490a7e0ea4278453f830a155ca2144f1a8923fb41d543a982620f2218fd4491b9a02fc05e80e901ce3cc47458cd9006a0c7c0b78fed05e2196432986f11df614fc88f8f4a863f3a2c6e680e719b200d40748f3101a2512416c83a91c12466c72880f302e2062408790210db60ed41dd86b71e96410418f8efa875302fc05e80d101d23cc47458dcd01ce336401a818b1b9a03c4a2482d91fda0bc48cb8e5102e240841da83bb07523d2a0dfc55516fd044e8c98112829b400c77d41139fda51248ba8dcd1ca203cc03e803500b60bc416582f7037e05bc16c810f0daa044c06880d301ba35bc798804f04ce02ac905802f1df63c841e5869e8227373416c803502de3944079810f0db61adc7f69175025e0bc417b806902263d7c27784f08227109c08980571ea504562ab816c80cf0bdc21081e700ce01cc66c406785e20bdc0f38fed289245d416c81e100ce37340898f5f006a501c1e582cb05b213bc51a91e907ae05347a98e511eb2069474583e301e63d840b885e5021e1b6c3b84113884e28d47a940679b9a10840398cd9006a019c08a811302de03c40798e0923363942033ce8b0db61adc36c86c104a610840398cd9006a036c8d280671ade099c798821f1df6179c1084d1380fe09d482e4d11a74e255a118d08d0461343e1f4933126c534362d4860694e716846a7450f91de23e428788f286d30da49198a729a1705ac0b48d098056500a683c3591fe534161e7941c9a07006ca7d476f88f61dba621c0d918853406245845499ff4c741d74cfd8cae19540a08108855f0abc31f4c8b841a0a5c3684ad7818a500464549dd95ae27740868b748357015c0d54ce99f9255b2645c67d208655fa640c0d32281316e4b7810d11ed310e231847b1f5930fe2ed90f4986725e4459810d120130a67bc8e950b2a3dd21b4c38506d1306e32b8754981f1a5449d4beb8d2e26725e8c2c1197d07be1f381ee964f2c9c49e427f850609fc7734a758d2a29d23c8c79105c52c9e466834111f52c7e58f8b26978b194c32c90de977b0404a934bb9aa0e565c30d4b7f820a05aa5bed3ab1fbd219e0c488668bab199c2ea42bb85a20aea5adc18928d118ae01c862a950f062c09d4a7386763502535c07f2a191f5e23f94b482ab064c0aa463988c21f5a18fc31f0c71297606e8e8094a7034ca6f4a49856a09aa32fc6810cbd291e03d94d882db06740b64a4385a25042520c4791eb91dd616c87748cbf197c61f450d8a1a4f8a510c5ab272925fe16793889297186c310848f258521be0298fe890cf0354aa84841832253da098c26702610a460d080f903020a4241bc54d1f3920d614a86171c1d1b4632892ac8d23066c34886d0905f193c32b84e090370a5c1094815a7723dfa281c50326224d8a338c6710b42202e0ff85d68fff19bca8a47fd886a4a2238ac2b50e2a50d2117c1ff045d073610581cc8ff7168481147ed8382172470947eb821a131a3edc5bf104a1d5a3eccc0d028917562d286270ba91f2e1ee865a8f7707a49fd450d8f76))) (q (q (ReplayFast.packedGroup 6 0x37410f904c931f2a3c5998d45163109f613e828505063ca24bbc9771342263c5a78966a4b34a4c2025075a112400c1e05031805600840924f7d9a6a395c45088a507c6228a752c5e30dc50e5e6638cbb18ee339410183969cb710947be4d7fa38e0b1c25a4d7b99f23df46bf8f771cb645ba6bbcd5d1aee182c6bd42a581ba09dc152872d20e241d4a4346a784c21a9a750c2c50cf60ca41d182c50cf640c271ac5e3230e3e8c3714cad8452089c1108ea0994b089c1108e5d1a8e3a9c7528e3502e645ba64ecca5195a182c64e52579242258c6a288da9aaf355c2128d5299db00d40198006996f331c67d860b19e132be6578cb699cf036c0d84cc5998a33b43058ce69ad7015402b82f680f30d448e38078907b35ac743883d1c9d26164cd85091309494e1a893f9238201e2925cd8d0bd60bda921c2f50cb2136a739d089211e0bbc73982f6a483403c1784d8b87ce4cc46c550dd80ae4372835c0cd20d548fe2128e869f270bbc17880531f2548ce2f6832c8cd70f9c33592f8a44b3b1c66c821b1df5426e84d82f68bbb1774a10521f8b42343a90dd1b5280237828f8c69314b116c68f885b127f935f623084671af914be2978efca42b191c26245078a0e2a42811c5a50c4e408a900cd2921d6549406751f79802141c60c51eb84ca11da8f4d10b08ed09a60f08268a3c70b4c120837f2ace15ca5b8c15f16e147764558515114147460ec935ca3970b7c3228682a34b169c6c251a19a4a0b1c7d29449270a07b47f75199a60224d28c8c211003e01ca8c1d2bb298a18fa56dc1ff15b5460610f8f2ca2fb08d431393248e37128c38d4b8b8d262e2a8bcc0e3273945de1209180a2eb22b498b893c827f008c09f50958b4e425268ac0e51a29101e0dd8406a27f038c89f4c2b941a30aa725c19f1c9531b601b8c6c9a3f01f468f429386e20a4a5dec31b177945961ba919884030d54100457b8cde15ea8b1c47b2ae145861a283de8413189c104429b85365582695c2c51a55043e13d810ea2ab0384ad840af831e02ba203c01f080d450614594fca19f0374867513f831e543a103c197040d31f69d594b68aef31f42bb5135a7e644724f0c69313c1426e02a9156a04f531ca3c81489e9f0f945e54f498826501a719c3e707ca256a713c51312f5361e349902696c70f9c1f28b62939703144e54d699f0a2eda692c1e51ed1302e0d391d884cf099c8ee45118a3e46f218fcc0b063d00267a58f491e9e39340048d688a17142c2888e329757426c5244161a1d60984ab3413f805600745d593ad047a0584067410985aa12cc09f81610211215e6c38d2510ae389a899cc050a2230c20b1c163276d37ae016802b004207cc6f5512989e2067c09682f0a2434bc445c511f96a2144459f511d85de0bdc08d9406a233390ca0382f08d230cfc48d4485890a1a425cdc2ef05e20d945cd4f6985923da2885c0210141440684d826aa1ff043491a50fb829e05ea87bc1511e0943ce1f982c9201d43c602a8124a1db1a5c5da50e381920e7c9f050df8d261a645a850d78d3229da86ac6951661434e26d90c78ab214da056c05f01592a5634d8699152942b691590aca1874fbc09250c18e764b7285ec4b3213942ee34988d4a17302fc72a50ad841e0a2c13549e18d364dec4f050a58a3e154c5fe84fea14316a49d74e9d81da0aaa72dcd7f1cb605cc74e509fa4564ffc30e4bfd834e30ea5f8cd3525c1142e5fe850b17e1427633e9474a1374ce41364f899f1216ac38f50958b5606e2849d1cd08ed42360a3832aa10f22b44b1808d11c541ce7ea93aea0df26542888972a0c700b401081f2a0b3007405250558d261a646185051841a0ef218fc31f1839072e0e5861ea06340c4196504b8eea289a254cfc302be12a2823cf8327f9410e1b284b8a0830e941d380cea07f0ca419683a522e540ee17887911a5540c61628311028e03dc178500f8242403a7e8c26b1fa209b2813c9870a0e25ea812c9870a16267280dc0f902d53c8e11a8f22a02b0b341cd930d2679403e08c802ea00b0e6c1e15001a89e0cc23c8c0f70659130e250810d0f22130a7ffc4b125213fbe07c81248fa3128c3e890829fd3079c0174fe3aa6a4f1a5ddc69517753f7e1368fa11fa3013c0fa4fcba6160cc27dfd1871f553ece1a088ee9f3b12949234f7f8b463dfa7c3c2b90c7d3dfe0fe85be9ef31a644a74d6f8f6e1f349924d6d894e4a42156c2e723e5056e0ad82ac98a735bc628cc5108c611846b54c519ea2119c6b646fd8dfa314c230846718a135be6b78f5908ca3d4a7bad40320512f161738bc49ee7313c1984f1d9e3a22827b4c6cd05e93d760b3857306ca4702798c0e9014d3c8631290229e3f1f1481147cf8f9e1f1278ec10d11dd3c661f489469e13029c074863e95232a449e74ec5aa0e181a6a2d22f1a8a1f0275ec10120253ab6122937d03653aae0548d1b009e04e274ac5c70cb53a0688a865a9ceb0b5416381229cc306a44a74e4b86ea05a220fc4fd0cf6107a721c11b281138fe07b8146989f4c3c0a346fd8dfa313a716c5590a69384e1608c889c133b7c67c821b1e3137b611382211d550e3616181fb071a0c126dacdb518c2086c6d34deb824a0bd26f3cc77060233926f1c52d1fd5377e07a853b02ad373e99982e09b47063c0d64da18cb20bc264fc21d193d) (ReplayFast.packedGroup 6 0x379415a94351caa13641e280bf017a47041d94e2f879e00ba6f2c67f06ae02ac2af84ab1a3615642a984d905ea47045bf8c4c895712ac6fa8de49c1717a48ce4df58b5a173a6f2c4ab003e02ac33f802d24a60b241ab84cf0c0e16cc7d34da18ab22612255c67f06ae02ac03c88290c0e12ac68e8da10a6e136c09082e91c6936862ac80aa9053173c32b85ab1051355e0ea821b10ad12ae32c84ab1053403c17a46d59f06434a33fd24b0daa02ac33f82f709aa13643978df48cff1b54055867f00ae136426994bb28920bc4414865305960b24a03868b1ace0fcc762467f81561b542ac8e0b0a6e3684090811905d6133c9268d571bf6292c6f285f50cfd379630392991c55355e2ac85371b4204846ab85f51f3e483c8dc4d57a21238ba550caa105fe22cc4b488e7011a355a550c6c913ca2da45508bd5046a05446f246d58156156436a4e2f9d42181a6bdcffd149e0f0236ac0ab0daa0bdc26c86d51f4a52e492682ef0592093c6bd872f0cae02ac2e793b30aa62dfc2af82f7024202a481382d91f3e26142a983b50c0e179c4f1858302a535ee05584d505ed054e909834902a51b561e480ab1c1614dc71785c90b9a368417584cf0cb6157c92681ed0152154c0f285f50562092c6bd867e82a7320c63b8cf118aa33ac67c8d790daa325c29e80f502a535ee05585371b4204644c2936b0b0605ac2b58d7a9c5f02ac2af924d20c638bc02b84029c5f382c303924d015614dc6d0812103e6133c2f18fa09c1717e492685ff20c6106a6ffd25712cd37ee8e388289a231a544ac4985930a34426fcd407248126169d389849b43368426d4d7999d631542338cf4996b32d465c84271e1932d62148423196902ae0558cdf8bd6363403a94b9238202fc05e82b91b311436010841a8157337c7b494b9015635746bc83570a6a14346fc8d3b072d37e60558cdf1ed235e41ab82b50c7a0efc6bf945523824aa407c812500aa37d609c8df49af349341e482ef1f4a18f4a2a8d7899bf02ac66f86310c5e107266fc63f0156337c1ab863d1bea3e7c8dc4df58c0e36067cf95069aff38aca53860699bf49341e4863d19be5124178920b1af3195c30e4cdf8d9a014c0f981250bfe17d42e4944501f24fbc905933d0cfd302e94c83748c2731a464b817718a9077630981dc96671b5463b8c6919a2325c64180f1008203840b89020942b47c452b43758c3a187c044911484b30d5c1e440ab815609643ac94351ed2492c6c6807506ae0bd48e080bd057214d42869197049e337a12ccb3301563da4a5c8c0b06ae14d42868259058e47049c280f9024a01346ae8d5f078a34ec1ba8d4d1429357e15883bf04960de26aed08f1c5e0f1269dcd3b249232a410f8ebe9a773bcc6c08ea8905f0154861425984b202ac2fa93d7105e173a12ccc0b06ae181c12c86358bbe18fa12ccc0b06ae14d42868b3301560ae412c8c2d07fe155469d82f516fe18d269dc2e900aa37ac202425998160d5c1df85350a1a02ac7b494b9211e18f49d98b33049e0ed44f1825905ea0b2c0a487711bce34941cbd0bb11a5096630385350bc6176c7cf850d13c6174417494c721861b8c026848d08ee0e5c69286b5142a3b4c79582591af1349676d821b084a3b4a66fcd351a9a225a624c0550809302e05594b907863e9417b9157004241ac20b4b33815650d47b4942b238201348ce85ef024902ae2f580aa8ee34f7448c46359a6a53aa055cb3306ae01e405583c518161dc402781ed0c6a181a3b8cb3305ce31241ab8079015631c46058fc321c652ec66f86070cfe34942e48d7f0ee1337e1e285f51eba18d42aa80a88c6b03b41ce86350c7d037613b80dc98f7545c7a04c0b81560f146248b3306ae14d42869049076a302c00e802100ae013c7cf841708ee032c0b28f7c9817312459983570a6a143405583c5209231c41da8bc31816156c0548f7d033e15440b44c0b98922ccc1ab82e7015631c4605920f0c7d302e60580a10bbe3e1a639c18b02ee03c48104c7183d2181c2ef919c81572ccc1ab85350a1a0b9c62494bb056a0ae41df9067056202ac88992cb18e2156c2a8859d29b6559422c8d351162226c44e8897114638044544c719816106c33f9186981714d428685f506ca178c37180cb02ca3132599cc4905e2194ca5d9449078613c41e4906718e22ccc605859c96670f0ca5d94490a6a17e45994c718a621eb43458c4d9a6a27d2624c2ed00a60bac9268125173600ac2fa841a949b3de483d434986920bfc70d8e2093c7278c65d4a4b80a63e8432d886f0b5607ca4f6ca4d0d26292a4f1cf0f084a3c5236bccdf189a34ec5dd401788ee1b5c00b89ed195e321c6248c7b0dfa278a4f6c4771aae37d44f68ef7084a3bea4f6c0d319ce1bfc38290710f0a3204639833f02e627f44f689e513e60f8c2228f0a98df48fc74543498442439c1a487490d6e32046ae84251abd005e00b8c87189231c463d80d518dd005e36b8d57002e37d673c84251cf9005e069803319ce1bfc38286e10f0a31cc82281731bea37ec6ff80171bf131ce7228e47243a3e525e1c5cd24b12eee06a902e969f3a8c6a882591dcd2cce835841c8c172eec5e142fd9dd20bf4639860b1be92c667998a8f951e08741108cd0951f32ec1148ef29343268454794a51c152a3e17f82fb1c2126868eb8f0681bb)) (q (ReplayFast.packedGroup 6 0x173c2cd8551014e406c32a859f0b560c842ec93b30a72163c28084dd1f5613bc23c8de9072e01943b8813312d226b44c8892d1c02239a099c05b148e4ec434187f10fea1fbc37a87c90e7a0e343b586fb0266339c451892102f2257a099c6c918b2213c0998bbb092d0e3613e838d0bae24aa35cd0bb136228dc1c78a308bb304e42e783210a021bf450a85d927621a0c3fa877112ca1c5c11745d997c22ce45f284d383fe32ba25cc0dd01560d5c03c82e9040e520c1a882a58bea20a42e74207a34a12e206ec0ad077e01e41ab83510156181c33c82b5056218f415c820705ea470432c8657059251549d986f11e9203742ad855f0aaa14e46098b7f23f60a9426980511899134e4f18d2528ad0a966348c8319ca32dc6638ca9192e03cc0db81710ddd03763038e2b014e4b2402c83ff0ab2154c2698b7f01ba313428a8d570bb1037662285d9196e0372103c0ad06ae18f415a83bf0c0e02ac33c85d100f20d4426e83b505d21dbc152845f0ab6157c29c8c131ed21ae46f5832f0b02013420a84f309ea11747ed8e2b030e51541b18203149a12b44f18d25040e1eae7b584251ec9080e67a8203192e33e44dd87aa8edf423c9418d850d990a961ab82e90c0e02ac03c82a50c6b176ca2e42a585d20a94206c32f095e1594279859c865f19e47da42a585d234740908d6c81bb31a46418cbb198e31541978ce4815b18d42068357015601e415282e703da0794309855506a24abc176855f0ab6304c2e692690b9207a42dd83b5078a18fc06e80ad0142424a056d2a708be03b477684730c1218847258e57015a00e459989ed0ede5102599cddb1d323c547a091171cb102b66688cbb19e233e464b8cf504ee02b206ec2d913c64a248e6848f0056507c80986211c96395c5998c7b0072037252ac5a9129517a637e8cc514a910360558079054a0b9c20681ed03ca07a40548613078a17a48704a0998e20e5a2f4c5c9297a03b41ce91cd283513ee2138c44881b0a9420683570c0e02ac17384e50bd110361ab860701560a941738079081a07840f384fa881b0a9420683c500f24d3c2ce80ed22b218fa3e5c1e50c27169c63b45d9a3ba22ca27dd19d0bb231da206c7cb054a0bb4173807906ae0d4405582d9141207b40f281e90b9202a42068539182631dc95783c50aca3f0425a861314ea464c80984fb270a00acaa6906b244129d66768c130a720ed4526839718e2019453a4c718ee207fc63889aa94eb37f473f8d5918e636f24e0c1ff115d184e6688c550c26331c12b89c0881b0a9450485cd0b921f2c17682e706ae0d4405584a7237a154c2068d850cb6197453a8c710d2626a44d68969132211141044c718d2626a40ff877094eb1a4c53a4a09854a0bb4173835706a202ac1da86070cf20f145048539182631c41ff900306ca418c809934f1efa067c0b384af2452044a504c0ab094e0a941ab860705ce17a62f4863e8ff332ec6bc8de712151f2e50482a505ce01e41ab835101561f2c0f681e50b520f142b284af096a1fe427b862120fa553263bceb11ffe00ba3e5c6070cf2541c2d794bd0f952ff68e68f252371282605582a505ce28242d482ed0b9a51748de4a1381e252b4a1b4a0f9bae50e46e84a09854a02ac173851d06ae181a28ec5af1b090a96152855b0c6a0a9428e8a088dab317410b8c5e8a3b02ac28e82f50cae1b5228ec51d2906173c2d592890c7d28265048634854b0a9431a83570abe14e4504c351015617d441486d58daa173a414c6570b5642547ba82f48e5f032c81446d5817218fa33fc02b080914fe34c8968854b0d5c15280790a7e14e40e3863586ae18d4303453f86ae0a9417a853f18260f1432986592a3634ec1a4453f81560a9417a82cb0aa60f14329865920262ff4a5f451591a6145446542a586ae0a9426a8538854b0f1485b835706a202ac1da853f18263da4a418d5d1a760a9402680a904a61b5433f86b48dab33ac7878f3b1da609dc86742a586ae304ca4190b701560ed4152867fa12a173a152cd3b0c0e1ad42e88ceb1e1e3cec7e382a48a7f048468e80ab094e0ba403c8357252212e630384d91051047ea5c8fa5076502ae08f80ab0bd6363403980750eb2470400e80eb0a7e0f12256ce211c3631da1a4d53911a5047e08f84ad0bfe0d2425c80aa895b02ac2ae8536823f0d24055811f095912e62b0856307fd047e1ab868b0bfe194c2b182f1023e0ffa256d43d01550d2605585610aba14c41a480ab095717fca1e4349895a12ac0e780ab0ac215743d685630aae0ed416c84b91fda51241789075204e194c3458607276636044bb921313c63e7c2ef919d231e51340278349196d12e625684ab0156155c2b081170236493483181f309723e842f1841a895b12ac05585570ac20d5c17386070bb6178c2ef865b230e467482144ab8e5e02ac2b0855d0f5a155c9d9856b0b063ddc72d8cf8895328245078d8b142502ae33f807906ae02ac25582ed095a368425444ad83ca17340f686d4895319fc25582e706ae02ac25486070abe133470592bc895319fc1ab86070cfe12ac17683570156156429b90612726467433f84ab05da02ac1ab85590a6e136c25690610aa6360417384a902d614dc9c9863f20ce3132254d0e3095120a66fa8828895702ac33f83571b4212ac05584d3095619fc1a880ab0abe) (q (ReplayFast.packedGroup 6 0x2a7217fcab7154a487c54f42cb8596267c17f83171aee189c3798bde862f1a5461c42ff91a2189c53c42cb8596075c7618ca519450b2e4688d8b118908be35a822f11c609661f283e7153908be0e3899f03f624540ff8b4f194a32ba0fdcbff07c62f720e3cb6307ca0f9c0eb8d451795047e4ca811f029a22240e381d711c1071e4688d8b14b5061e7868e1905fe0c5a0a6c3e507ce2f2208fcb3d1692362c5a6401780ca0f2400b81c700ca02ac2ac867d058a0954a5d94b921863e4c19685ed149d005e03283c9038e061c08f81ed0156019415a8dfb0ab20f0c2ad801705e21f2c092802b029a47645fe91a0829b019417881ed038e15646848124802f019415a80ab038e37ec2ac814d0aa23e2c0f6908907863cc4418858f076a194c32b82c709e2501ca72906b045e0e3420986212766507c5048016829b3e4c0a682cb0289061e15a81c70ab6047c95e90632112073c05580650ab20f0c418858f076a2e6c32c8653058e0bac27894e523b241ac2a8814d0afe106422a94bf1c56140479884b527660a7431e897704b2005c92b822118a2019a08fc0ab00ca071c15a8dfb0ab20f0c2ad82b11062163c1da8fa505ee0bbc08f912920d619643298657030e05342bf855100f25394a5f822f071a14043109157004210642fa93b31e6218f412c81fb0ee225dc4448eaf193a109419741fb948e1dc400b805f03f6086410d86d7191909669d986b511a222ec2f4883d21762a820e3c0650156117433a8ff3038e52ec12a82c50d9a430c7c9946b0bba0cb20e3c45d038e019492680ab1fe6145424b8259015617fc7f98b9b058e17e42aa82b9097210647db91e88a2b02ac33a85ff1fe62e6c16386570cb217e48e68a88892f35ac5e1909a88bb071c03280ab08ba52e4a5d8255092e07a42af86070cfa176224bc0ab08ba0954a5d81c700ca19f4162855f092e3e4c35c90c2892f0b145cd445d854a071c0328dfb08ba473424b82f705e2419c1c68476892f117415a81c70c264e1c24b8053239a2f0c23b449788ba02ac30980650a29117615a8dfb0c26019405584151fb6053424b8065056a37ec05586790c26071c9c3845d05d61b2222ec0ab0826105433c82b51bf60ac47d282ef0cb20e34a788e2b08b9145617786590ca61452364cb9b05d63e2c525865b01ee1ae629c909489a7134c40446138abe071a2ecc2c521863e4c919432f865e089c1108ea68a7f25244a88b07128d145629c91570042507420c84fd8e5e13fa269cc450442215a197cca7043232e20e3c0650156071c33a8ff30bf20cbc1628d2b1f2612cc3aa432f838e019405585ff0bf23fcc19782b517360b2c16384b908320084831923a897341ac9e2432f84b2071e03280ab054a0ad40e394b929760954162867d065e14e47c98b9b212a430a197c67d058a129c6f08fa12255071e03283c3065e032c0e382a505720ad46fd806523b2121c1638b9b14aa468224bc2f10786069c29c94be865f01941e182a505620ae415a8dfb019e071c055839d034e067c117954d0ac908be1ee83d7065e3ec4a7241c7854a02ac6fd82b100ca071c06583c323b2047ca2480530822154c6fc85731f89071e15280651ce602ac25d82b9056a37ec15884dd05b2033c0c3814d038e0bdca2482f12416195c197855316fe0e3411742fd85fa330a117d20b0c420ad4798829d092e17d41a4822f096a33b46388a1310ae283c45144b5988a1bf44514497839e463c018822f1426283c6ff438d9ad628d2197d2c91c5647320e3c0650786046409082a500ca0ad415882b91bf6033c0a68e730156129c79883b5073a069c0cf832f071a07dc26a82d9297e13fc94893b31f620f3c1808153038e103437e8429084e08847a9440d921607fc4b2438daa0e1c4420c802d28a90cbe2a98586860332d44f142a580ca0f22117c6c90a7e2582103c0dd196a087410f8cd9084633520e3c5151181037606e81c7084e10a479c41c7999e108c66640dd98f63342032c06506ae50f2056d1f5030901e614586f080cb02b403c80ab00ca0b9c83380dd03da07942e68613212602ac03282e701ba1724a2e80ad015601e40e3859d040715fc2be8fda838f019417680ab01ba17348de80ad06ae01e417381e503da184c2e483512112419c1df82d90aca304c25a84fd14ea1fe206ec0ad06a20194844906705da0b9c1df807906ae02ac26e86070c7a037422f855f0ab614e4609832f21ba13cc27a84151fb6061c10193b313c612b43d5830121be246206ec2b50c0e4af431a80dc82670e3c45a40dda37a1032032c07906ae0d4405580dd00ca0bd40e382070ab614e4099420786ae0ccc1a880ad077e037403291c100f2071c17a82bd059235741038539239215445bf83e10a020a742fa82b50c7a346ca2a8d7f271e08bc1528d570ee222bc45288b1115219bc2d29422854b1ae469f8894845f311444a82a527621a0c3fa87170ee208bc45742a593f627f426989d8840f0d4403282f501ba04cc05541799aae3112099c2cb0bea0a941e790f5283a032c0a294be80cb037403c835706a20ccc055810b05d2081c032855b0a72304c2fa82a510520f84417865d27ea1a0c3f88789098e4b8a032c0ad077e02ac1ab807901ba0ba410384b90a72520c09c83511ed23574085829d06660ed42fa82b5056218f415c8d5f25f6) (ReplayFast.packedGroup 6 0x530c6e28c691b5e089480446458c0217d42d484b5027108fe166839b267a541498581a10662167433e8534845b28d411689e3224208fc11689e3153908fe116833913c60cfc45c422d845a191411f8693167d08fe322822d155a4f5411f9435233e0ad42fa822d28c208444f18716847f08fc322822d137e17d4a3082110d262854378423f937e19142fa822d28c208449ea8139047e346c34986f194be2f344f78aa70de230124dfc9e3045a19149a147178d021c5a3f5c699154519163228513138e1a4c3008b348c8b288c11689c70bea518410893d513c61a0432282b5286a467c32587171365192e08686428c8b288c4e385f50c8a1804321810d139e0f8c4e646438c864c2434146458c961fc434186450cc243fc4ea464b8e661e243f584c11366192c4df4a2393c6271c3498ad0938f278c51189c7045a278c51185f528c208449ea8681154204e411f8d1b0d26296c5134aa193c6288c45c89e327aa288c11694610bea08443408aa1056a50d48cf871695431a0450a869314b72bc45468b11011a07fc1ae8d50847f0ad452d9435149208fc72a80bd1b31288e116860114261a4c33286830fe21ccc40188b48de307fc0e9808d1a8d08b630089e30ab21bc4116477781d609c2116c68113c64f5411694350eb22924a6a82b515421c5e1ae8eba8de31a649cd422d8ab208b438b834506721bc238bc9e314460cfc564446d867e2b0a116c5590d3223842ac8f790ab21a4c34c8bdb15522a9455085590d261a6434090df03a630bc39b87170eee27d42fa846d045a07fc618446d884e10a42364aa98ab256142fa8aa10ab22a9434c8aa90d061fc43998c2f21bd2aa6330866516952a962ac89e325bd2a862ac953894471a645114a9fa2420cfc54ec34511d529d6586833916a12986340928e94b7552c028832494ab005c9ea4a4d8c02520a525c387089e02fc1284a479f960dea096d19b214604b251bd4772172094251ac681287928c69158bfa94271a4c5094a2fa6da18fa50ac0a71dda3c22509ce2712b1282681c894493fb278c9ea90bb29f2005c349891b0d2617ec4fdc9ab11d21dc62d0877093e336e4632821b1b5527b6a318ec093d71a4c348c69111a927a6548896a93c71ae49ea4977980a30044bb8a5e93b31a5c53e49bb9dde3ae410d8cc8931f161c5dc49779c522a9a1a3c8cd068e24f24b0c0830309251e6538cab0b2a3212490c5c91bc1229601280270b71161605e8584888b2644222896891132d649814879a39a3c9430f48579f0a4c2c27f460b8c164702417d4d1105d213e6b7922e90530b1c4149384907b4e1429f8f84905f565c30f48298a7e3d723fccb89173e11145c947ef9f4246223f1d0632ae9099e02782668f9747543d5d1d30ff51dc633781ff292e38a23b7c2c310f11da639f87b9249d1b5e36b89e9094a27aa39ec5fb002d1cbe2518a608deb084495795188de7168ca498f1e8de31a6451746d7894612844f845078a0e1a0c3f886d709462a443f185a116cd1b5e5b986d716d9141e5b78b770a0e2d92377c19505de07846fc46d7894a4e8a364c36518151ae630080168cf31b342ee46239a5e363c0034613805e160407b84fe8c17552c02683248be7013409245e9855618721c2c385163a2c922eed3850ae614fe064824b2acd14568c98bb703460dea148cd6105222eda25cc3792ace0ec225ad1cd2222186a10ac0cd042912a64d183e712f106a60d488b2892f3a4c74c8425192d09668e681cb005a096222ec5530ad5116e4a48f1912a110ae8188c4883f70eac0fd40099bd2380c72680f500110e3606692ee870b2dec5cc838516a109662da8258870f55241354375aaaa2c8c1c3838b163506a64cd81a912850c5e65e82ab06e90bfe32b90f30b9d0bf6730893085ef106ca0e94be85971eac67241cb88323c948e680cd03950a966378c8c84b3502c30d41fb816e07ea117d193215e0dea0fdc5830ad63db20e3d0a9184d061e24784870c45054e65e89b48157114431040798d2a26aa032c6932049005e66f80170956019403c924d2972095474280ab00f219f400b94bb022e0b1412a94b900ca442452584f5065901e600b855d00f104c6835841880f301949268078823f44740f081e7223101e600b84ab054a01e46fd9063002e01940c382f11c86070408f811b24b24a6408582b1015642240e783b50c7a0f0c2b1861d026242bc2ab818108b64a2c0d381532766255491885010a7d054e16c945d24620c046098152830f01e41b28065002e37ec1759063280e013c16580cb028a02ac163906b178a1964158865329e2195c08f9089039e0a7431e85630c3a155c7db8c3b0a0214e42fc818712aa251c4c78e07088a25320c3c22f038e267c0fd933f0926061c48a41fb8d6a24540fd8e0703fe0bf20e3c1c70b8a1efc3b4878f0856124c4af92790d2a2f320e3c6b5038e0962117c995045e249c0a685c50f7e1e3c4cc92791a8a2aa2165cfdb01620f0a117cb71154635145fc419f97ee0f8c5eb411f8ac2005a03cc29d1bf6005c03280ab276a3e9417b82ef223a042c08d86590ca6195c164945505620ae403c838d0822104c1eb85f3078645cc31081a7283e067ca5f85010ac6029408f88d91182255429f81d70c15047e08f822f18520b2c25482ff156a2acc313899e85ff0bfc6bb8d8b0de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c52f81ff063a1fea245c3e90b7a4abc9a788e911aa26ac45a8339811a07fc6a942b3858e09148dd83b72ace00ac0b3415b82b625dc0ad833913860acc0ad85bd039e122c15f8693197e2f9a0fec1fd23a9270e2de89c30c5e46740f849c382b60ce4159815b0b7a073c24582bf19121a4c5f1448b8d262cea159c15b0d262bc20add3d50d26298434985bd1386056c0e7869921be0afc9ae8c890e6e30c43de85fb0b8a0f945e0415b8ab216f40e781f102b62cfc52f82bf2a4632246038c050566122a4e1c6930d322c344e3855925a62be45888a910bf6270a4e3c5bd039e16848ea87b70f8607c415a863f15a23c8451349c395ca144c57c474d85a61d32185c30b28bd26fe3498a08937b0fa426249778d362e2a3b2c53b0b0d16f63b293d488db0afc2de433988da0d1419c8a2c92e74b7c1a29538907b0f94384482d8d021a644fa92e314ea192a3b2c765013e52e4a2547eb92c625cc1f1895088b738cc22d446d88da28723b2c765013e1dd6199924c8ecb027c4fe8a9e8e9b16dc3b24269803e09a23a1c33723a11cb601590bc811f16cc04740ab8b6a02aa395c4a721491c5e7ae8168890b0a1c242464381c63e32291c3cd22c5141e15a8baa8773064468c42098cce08221b7c6932ac50c96289864a833f0d749a2409fa86615742ac8643013e1a4c1b7819f14b226f452f8a7b021a4da42f090c10f81067e0cf89e7179a2f9c08685a322c1067e0ec82d902b6301c2d1956322c1056e16c83e90b8a1f0439d872c813f1a4c1b7819f0c86056c192809f0ac20ee486b85070a450c960ad86930c860dbc0cf82b514924a1411983250aa6148c86b868103b23c1434c92e102a23dba291c69916f50c961dc832521ae141e34081d90e120fa4971415b8aba0dbc349815b0ab2190c2458a5913ce2dac5e681d928fa2094395448b864a122c0ec88d489170b043848c890e0e0fa42fd8c04864b0b6451c89dd16ea07641f4925e82b7067c15a9284813f4a1419292fd0106027c0ad839d1822195c88a815d23750ede0d98c1108a90dbea19855d25b21a4c0cf86430ab2292400b919d052a52e42fd93b104661544a1a82b5076e182c1e283b3070602f40d3844f0b3a0bd42808523057a1a0c4f485070fe227bc5fa81510e9a0dba1dbd43514920ad400b855d0bf646747b49405076d056e1228ead06fa523c245815a876f367c22791c0833f1a4c4b586930c8601640cf94b90e2e15843a18643033e1a4c3ba87eb2b061a6486b89f7011a20b43e087270e764afc83f83b6905b1a643ba91d526b230c42fd8f788fd701640cf94b90c861a4c2ac87168e871a4c0cf94b912051cae8ea85c517c60f9c2fd8ba48e2f50c42ae890312d61dd438b872d0e6e1ef42e2872b07d2297a396d56305c91cae43f870707d217ec4bb4717954e270c1f4810d24bd067ea1990bb0ab2067a321c69300b226920cfc55d033e1cf434980590d020d7409389a5022a190a383c3e907ca2ea2378c3e90b89067e85d869300b226944fd891a829b05340cf4643aac636a2263c1410ea9127e166900106f5024e06c80928617013452542bba28e04e485081cc80b31a4c02c93d2849f131c93c8c5b115108b6066874283ef195460d40d7a3b64cf491580d680b3180402c41df894e0fcc84e81cc80b30164a1941cd87fa0fcc90d40598ab2284c340943d0bea50cc2ac805881af4c2c193405980b20ad44f180591e62035c11681cd03ee1a040ef8539024e173ca64949923362fc20efc22d00b207340fb868128c20ac42e7820f03be52620fbc0d70d02073411685cf0c9e01641df86552282195c198919b1e62278c09381f70a722fc20fbc681039a08b42e7864f00b20efc32a91410cae0cc40efc1df09de14d20efd1490b390736a198fc9277a278c67480d700b20ae41588077041e0f844f18f310aa205ac349944b13c61c5a06bc0590c8a08b48ed93a1277a37d202cc5f500b1023e16781cc80b328d4322822d00b208fc138942b003e5014051405987920f14322822d011e190c06b8059142a1a040ef85371a9a3fe20efc3a306220c4c2a984a71a9e30ea06bc1f70789023e2ac8059946a1914116864300b25184a1540598d0208b402c86430a72278c3229461049e512c32283b5142a278c09385bb1a9a530c0038daf1b82371401e81b704ea035c154872d0e561c1c35f81df011e192c3f5423f8736434202cc681287a0c2c322822d0d02173c32b864f0b5a08fc02c92d704d50166322855106161a0411685cf0cae193c2d6823f049e278c0938059003a02a4039849f1a1633f202cc55106161a0411686450b9e195c327823f13c6049c2e785ab0b5a2854a02807500b220b4017423f87360aec2a883c1146208fa185c681287a4ef4322822d061609ac51b864387360f12185cd1b13c633a41858fc9277a1914116940500ee1544340849f1f9e08fc127449f8d0214d4378430b8c8a1a04a1e94051caa50d42e38681287a15444f193bd07c20c2c3499451285e190c33086830fe21e245378ebb27fe18fa185c6450d0208b4a1e8a150aa2278c674867d277a0f841999451093e0c2c1668b7f0d261c5e32186610d061fc43c48716893f196c24f883d0d26190c33086830fe21ccc3c48a6f09822a9c57c81d31a59190e3558c050c862c4238bca6f02f222d2378c9e31a9a) (ReplayFast.packedGroup 6 0x106216dcfeb10660ac61998ff300220ac405d80c7018a030c0128677066638342fc820f03ee0c9c3689375075d0ac608a85bb002221f405d801b00de031c06280c3004a19dc1998ff31c1a208c2fc820f03ee273c65e85610e89045640380118022154408a424f8d2e23b208ac3330cee004434585290a5a20c42dd85f90236093c08a82db05620ccc9268fb312610ac6996850106660f9c260878d0f0e1ef43c9924d05620cbc17988f50ae223f2179c341075224fa16dc333106216ec33b868b0a5217e408d932d0a5a1404179820105620cbc16d94ec85e74cb41a7831507ce0bcc57143158b7613043c687bd10fe0c541d48aaa869f0b6c47782f391b2254c4ac891f0b4238a433382c120310b6e1f384c10f1a1e1c3de879310fe0b6c2e085a111c90b6e0aa81d905e615c45424115866616ec33b801110621a2c29485f90236093c28084eb12de080492684e305b60454252896c85b72a0c5798af715f238a43ca8570822b25d4491897b05820454834411b858a046c7f681fd03c245fa127c333002220c433b85f90baa1cbc345852d0a02093c15888c1119e0d3c1f385a10772130416d8787143e1e4c2b8424f8cee1a2c92685f90a5214b428088c10aba0f9c127878d0f7a493c51292511421175619986770d1614a446244eb91e60d0449a44e383b254da158c8c911ee0d0449c41e783b219aa008c33303ce0ac400886771fda45fc0f082c509d5079e2fc84e306660ac40088fed22fe07842ea897103ce042c162867703fa160411d81170d163a04280894f1b1626622eac3330022138c1588fed22fe07842cc81e7058a19dc2ea85810bf21a2c11d8501022e3a045c6810b0d2a25646c589ae8bab0ccc33b85310d1516661628677002e13ae43b85fd03f9138e008833305620b147f686ef005a0b1433b8ff30bf207f2158c0110eea0ac21dcc6670cd2298a1a7c8d5065f4fb448142f3a7062a2a102d2f9085a1e3208dc2c5023608141798365063350947fe8ffb065603240a3411b858a45fc7f6811b022e4424a12401180220c645f5893a86331a7400892a085634f04465893b068223e210cc89f06822262102c6cd03fb07f4a108791284907f61958329040a38fa08ac6670cd22fb2008c6770b760ccc00882c52972005c1b294cf10ee5092008cfeb0a0216ec19982f903e229649b3801113f617e430283c9268a516493f863d08f2155c10c8ff303fa045483985631fea0ffc277845b1cce328c7598ed71c7637c406d8281077107f619985bb1fd618142ab82191fe617e49b389fb03e20ed44df82f903fa41cc2b18ff507fe1ad471d84ef069e37c210cc5610a61045608a81d70432076454588ff15022a0c2ea8d490f8907f62dd8a4a802316ec7f5860514b2288c19987450a6217e493f81f126ce18f444a88d720e60ac4a2c867703fa00440fb83270746059427584e30eaa0c641978599146913ae00884dd05f2251c275887306325172193c67720a20c9a275ce6f1d6e3b747718df31a2e036c140847f20a500462758011146e21ce1978595146907f645588f9132e238449381fd13310046008820e8e8b4d9c31e82b10c0a17e4a2c85bb03e222dc4398feb24fe0ccc7f985bb05f21d142a985830ad628dc7378cab1d6e3b747718df3041e036c140847f00520ee40b58e3c8e8b19dc3a288bd8196107245bd367112b225445c88bd116e27a44684a5fa80a01d252dcda704523172439c5bb10e61a5408a4a59840217e43028258949721cc34a904a9473088c1138c60946f37b46554a2386660f224e7c9cf144528d672e82211909289e46183e91189288e6568c9f1935273e1118219044e32c246bc9cf11ad139e273914a91af22dc0ec88d6943b0b44a384a138d2a558a3a2cc4f1faa051a1a7c34f0e8a4112100c2cd0736080499e4a0980f2265a4fec5291fd527ee1d183c293ef0f9c57347e78f72475216dc4a30fce49e416d878d0f7a170240ac3e5102a29ca4f7c55f0806136a4f4c1db1efd279e2da81b88e0f1c1c9b94387a44e0e1a4eec55b0b7926fe4df85bb28960b14a19833313ba1564a1949dd8aba2e6a4e7c1db2389271e9ad80f7284926fe199924d137d270e19982c51f26179c9ad48e98ab21574695482d858a008c06189cb211908ee33e82c505de07847f690311f2608ec3e5cffd065908361d7820c8e3728d40ad46f38d2221ba155c39f197a0e74155953a8d2300b49894665a326051416a837a863b07c404f415b8d261a440ad42a7973a28fc7148a988457091425c415ba7aa1a4c0ad86651235056e0ad822b105a005c34086930f961a6486f855514ee308415a919d0c4a17ec61885a10de61fec30687c50abe0a9c971871b16f50a9e8ce86311046091418e949084571f2c41680170d261a6486f85fb156229dc61881d70b4238a40ff82a70f6e08ac3e1829d26a21fea416c15b0abe23a4349815b0ab615544e186810d324b8c4168f6f186e128c2fd8a77248e44ca4e1c9db223e192c59f49778d02156c58548e9a5be1f2e2ad815a8f571d6c86d448b848a46b4608831da3da0e720adc5bb2866056c349896a82b74f5434986910ab21a4c9ee815b0b7a073c18e8017233a17ec312848b14be1f2c602448b87d217144d587ab11a90c760ad80170b7a418caba869327ba073c2fd89ab0b42475415387b70f86)) (q (ReplayFast.packedGroup 6 0x17e45d948298d2e2e0a40cc007066e2cba403c69317651c3e475870f11711f6e30085f5239907ae2e288d283c707ac0f1802e8f9f001c997479592361e4e34a89128f2326c41c7892c8f0f0d7c00b835c8eef196c7d081051acd1dd606d806c8eaf18043ab85cf232a18fa3abcf910c7d1c8e003888927e102b62f580ac8d5b441c03945c5939e3aea1fac97f041645da18fc05700a2517a126c15f04990976300860504ba269434989a285571ab46b88d72854f335c66e853d18fd097617985bb253209742ac8605063e056c9fa425d855617ec1538605039e16ec179815b0b8a1f0439383f52532012447382f3269e073c119825f04ba0a7431f82950c62482439183c501da0e7c8fe4723a66e023499442a78b764a6417982ab0bf6073c119860504aa4cdc15385c526524f243e0808d23610a9e4f086930d362a6497a82a687eb06f4414944c8557073c119860125320fd4029804f0ab611dc2af8443106a1554302863f03e20a7490586a70c3230ac3ab868d1f0e0aaca5d871b25522abc0a7825d25c63f843914757a71a1c6c18fc2550d190bce2b187572532013c02981850eae0bcc0f8855d0c0a17ec94c8053037a073c11991e10ac20c7ca5d83c5053a30ac38d85c50f821c9c12e8aae8b8b475460185c4863f181434641c7838e0c7c60c47578c020bca3a2d20b0c7d1cbe7a38f0304423382179c2f328791b8e9b694bc8da310642f18fab09e61b8a179c5ff03e24a6401086d101820bca368c01700420a242fc94268d9b11ec23087f28d6b00e4034952d01b639f20e3c31f038d19fe5148a328cd31a7451f41fb802e0d7c2fc81fa852f535425c829725950a46148859c83f707ec1738017041a0d7a0fdc01706be1a2400b81fb06be19fc9eb924283f707ec00b85e8869f270444d41fb8d6a47043348017069e12a436687ad0a621b442aa81fa8da314c43d683ff075602dc16546cd802e0d7c34491e50b391ad600b835f0cff0ba4106467b89720a349654669802e554a056cd8d205601d48e082f5017a155c0564599803a19fa254d02b0eee01d21a7c0170bfe0d7a1a3c53f02ce4e12106c68709c107f620e841b0182365a0f2c01d05a2453a0ead00d11cd004630b863a800f079400380c3002207540fe82c5066619ec41691ef238e13d410641fd858a079406380c5018602ec01183331bde272c60641d583ca008c199800711d2001c0f28333004a075440c888083cb07942fa801083cb001c199801103fa07948bf43419fda19f416284a71bc204847f8859883cb3fb402981e50b321c7a008c1fd000e00441998341068e20c45ca4341a9720c6600b832f062907f60fe85f500220c640fe85f9068d0c6600394bb002e52e40fe82c506660cbc1a041fd800e0b1419981fd22fe3fb408b83190cee50f20fec1fd0c020d3a0fec4a903fa40c420d41fd800e07f42ac80170d19187e2ad93f48c1f52e434645e9883a483c51745e183d245fa0fec34f000e0ccc0fe44a98952001a0fec677058a3fb40fe81e522fd0d3e003834f00220ccc08d8347868e268a08dc2c50cee046c7f68119063245fa1a7c007058a0ccc1a785590666001ca5c85e103c200440ea8c2a8bc3005c162801106662e6c2f08c2a800f001c19985e9249a0d0a2f4c5ff000e0044199924d164d17862958fea8bab348c7188d231a6636422e0d22b28420de22ccc6550b56131a2b8c36f1865131e33e9401098e00ba275c14104322b5c10744e399ee3c5c74d8f430fba388a262c5ad03c6173a260d38b20c10ebe7d08386841b322c10642198cfa2872003d44b0432001c2ff8342843308641d7943c880f5324203820e84330ebc19982190982156c1e482b9047513062ac8218875f17fc003c007002217e44d1400784320ebc00383af0022378c4d143af80222c9a003c011075e268c10c855d043227f40088e15024e130450a9087000d13061008258875f156c10c423b91ce25a40938c33014e3504459421992e608ec10c899a84db1f3c307423b84322c4a0ddc1bb213d086600885ff08d1045651c8a5a802308642dd8115004a006c19989bf002245fc0f988931046218a08ac1150aba08ec08a82190ab2270a11dc4c1066608641d782c50b7609b411d8b9a875f0ebc260c55d02290ebe1d781150982131400889bf021615442ad855917de26b44b485e120f11316260811504320b1419984c522fe07840fe864f0ab615642a89031131d131608a8219058a16ec19985591735130610c84a9858a0ccc17843b993b228f21d7c1150ab215741998219058a16ec1a7d24d17350d0633d89c6865f17ec6bd4315a49a0b1433e832d297209540f981c105b713d4a0b42b1857217a206bc39b01ae19ec80a4219843226fc0088900843304540088343137e0ccc10c81d904da157461982b1200a24b2158c9790b761d5c3ed87390c8e16843c784c5135212a42fd895684db156408a4219937e00444694115802226fc9fa4011802216ec19981150046006c012917f03e60b1406180890106021c33b826d0d1617e410c863d149e187ca0c832d114a139a10cc02503aa19dc41641d58b3252ea08ac011018e009c33b8333022a20c4345852d082d045608a85bb002221f405d801b00de020c0118085056204a416d8961043207541138c4485b70044063802706660b6c43b82f38bf2) (ReplayFast.packedGroup 6 0x3c0477c83d704b602d467383b507763bd476592a30bbe45ea1d9ce77093632cc01982751dfa00341498efb0b2e15b435986b70d761afc380878510ce39042b98ef70766117c23183ec87670a4c77d80d1017a49ac04884951b6e11ec1d94573893632cc13a8efd00660a4c2b686bb0f0a1acc35f8efb0b2e003405e8467227a1b34935887e89bf23246db449b84ea3bf400682931df6034405e80e71aa239dc2cb849b1dee119c26f816f02ee05cc6db8e41119215cc77c853b08f61eac94644df81ce354477d849b1dee119c13a8efd1cee165c14980d1227a1b0c36387010f0a125405a91368937003406083cf08661b4222bc5731c81112672083eda9de3be213ac00d018213a421a8ea523c9003613a800c870b10d427684e51f7d09d677d809d9dfe165473b406b852621aa006cefb1dfe11f400683851df20f5c1f68d5101ce03a46598ef104f609d412d8f011dce1dfc22b9071013a11c441a8ef70b8a01aa1f6ceff001a0e1477c83d707da32cc0758ef104f609d47808ee708ae185c2aa8fb687db3bec23e829301a245ac1498a52870b3bec23e8293070a1dfc3be90710ec21db435f83ed1de203a407588b71aa10fb677d827904f609d477a8f011dce0fb46a888d1251a44f429d853d02de392c72043ed81ce32cc78082931df602e477b803908c201ac1e6863907da0894427438585263bec068849508c611846a88ef701d23bc413d8092801b3bec77f847d001a3544073825b196639dc77d829301a201a602d877f0ef641c4057800300d1096e1498efb01a2126a006cefb1dfe11f414980d1018201ec0068df700ba06643b586d30ef61ecc24a845f08ce118c77b8ef90b0e14ec2ba84dd09be433477e400d801a39da049c0b91e01003603d8efb1dfe11f414980bf070a137431a875b015e016c000800d196603ac77887a11df2118c049844904a6096c12b86091d46383c77347a180b632cc21c8f9e8c6b0a4c77d80d10d621dec24a846708c63bdc77c8f9f0866537c65943859dfe063c03d8efb08fa0a4c06883850ed64efc3bd853b092a117c2318634870b0a4c02d8cb3087221a443684ef0b390a4e77d80c108420a4c77e8429084632cc77b80eb01ce0f3c05c8ef11aa239dc20b8f010b2e137413d88ab1dfe0e140c78fab0f4213d402e8df691573bec1498efd085232cc0758ef108463bdc05c8f0104f611fc21080c1079e105c26e8e770b2e039c6a8807b01a202f48c68df700ba062c8748485224a118c43fcdb70767232477c43859df60a4c77e84231dee10a4659804b079e02eca0093a51cee165c075859d07660f1c1c28ef48f433bec23e807b01a243a49df845f08c614ec31ac5871df10a4e2108efb01820a4c05c83810bbe3bdc27784e9115647346fb8eff01d6039c77c8c511aaa01747788d511cee23a435e875b015e18e413a8609220a3b9a149c4211df6034406080bb1e0211fc47b8eff128e3bdc87a83cf219a30fc2e886350bc613742778df700ba06643d08cb305263bc40748d511cee01ec2ca84851b6e135c02a93ef1e920eccab68ef502de0a1c43f448582ee40d4a4543b3817a02fc05d93a528020eca149c05d1dfe3c0406880bd017e02ec14e82931aa201449d294011cee0ecc1e38ef526321212149cefb1e0209ec77f805d08fe0344060807b1d3e12143d88ef50c521824149922119851e8677d847f01a203ac0738ef11aa239dc13d807b20be1e824a3c8f71dfe3bec23f80d1084a32cc07580e71de2354473b846711d216549e548f79df611fc21080d1018202f4960951f09d23bdc77c8417084a0204230802b196603ac07390ef1cee3bc46a88df711d209ec02e818b20bd1e8602588e908be118c77c83d10f42100426b8db691d3499483b8ea28f431e8483685cd1d45238621388d181723bda464c16f02e6390407c9276916f294c65947a188061e8422f926b1b6d22ae6598efb084a43d477b48258ef649ba1b3c82520fd08d616081db245e08d46a28cbf0f6e0a74199874b06ce0f02004cd9d001122963c792148c8709d4321489986a252e435383c6912b001c48c488185e638aa43bc01706ae21da43fc0db224921ce21085cf0b564a2233dc2c70cf521ae8388a5290c73c744a448298b9a0ffa3d7cbe916d22bbc7f38b888b831534a60457989ae51922a3c01f22e1127e29d85828733057c09ad5310402001c414882d03e204d404f855b0d26511a09ad33d026a08042a4861f0b0d07562ae93f4826b04d4a988829105a07c410080070ac6157404f93f4826b476c12382cd2a0e1704a988829105a07c499e839b04020d8c00382f910c6193c7e981350662127c98584dd0a76154c2aa8547024e027c0ea8c331b5636cc6d883990f5e15e2431c61b07363f5a416c39b0b521f6c7eb861a9053476c00b83510c02551240ccd95000e2422171c10d26ae0b8a34fc69f15c2005c8768b82900f0d4c0fd469f976a201c34f85ff1759127e1668a31093d1a7e34f81d914891a7e40c869f16c220b47098bae8d3f20644168bb5175e168434f8bb10c4e29140ec85bf109e1edc11987c320462cbc8ed88288d3f2ed44148a45176a201c2dd82d9105a2ebc435848b153638a43e0873b17b20804597448b848a0ad4524869f1fa24ae4348804f03820b4c7e287111822122c91c481990322912416cbb50d26))) (q (q (ReplayFast.packedGroup 6 0x137405940af8002108c2148ef71966015403840998b2e39da035c55f08423bec25d8001087210c46598ef70aa6158401c952d0b0e113c3598ef918a61d7c0354095886a3bec057845f012a148404c40b39f3e3be2057cefb09ae3bdc04d84bb0002253ca408cb3007254b435886b30dba1d7c1f58015079a3be47cf951f12b213742778eff0ade04dc6fb409b800210940598cb28133135c77b800108ce35440268759014a32cc92684251fc5025626b8ef71df612ec00080b31f3e32cc77c84250072024ea968461079a4914359406b879a0faa030c87d0de500fe06c9569012100f6000806e801b119c01f40058882000403a400382fe040c2aa844e800300046a880e7196603a477880031dfe39dc77d8293001a3b9c00282650b8a1dd431686ba801b016c03f8642800b00046a880e71966016c0748ef100063bfc73b818f1df6165423e800d0cae194c32c80d1017e07241248d6306e2390477a807d0776538a000c0031dfe39dc77d859508fa0a4c068807b00c212543be877b0f021afc3808005227e0244000803d006602bc7518cb322063bc414f8094800b01ac6db8e77000a02f40b7817308ad018677d846700c23bda035cefb00063bfc73b859508fa0a4c068803b02ee024c77b8061142e0242030c0051df6030422f84631dca3be2002c00500c239040358d5102e639da035c003001a196403085550aa6153c720800502de02ec73b81711b6e03ec026951d02560bac16394070592114c1854061800a05bc77d80031dfe11f400680bd020a13c40b28ef506ee066c77380611aa2039c0748cb31de239dc535859507761c046734061801a00140b784f11dea041405e816506ee3b9c0018eff03363bec23e80d100c23bc40758cb300b601acad74061801a00140b78105017a05941bb8ee700fe13c477a827f00063bfc0cd829d04ae01846598e7702ee026c6db40619df6000c77f847d001a195c329865905260344030805b006657046218fad0b8a3be423387771ded00160028e768127119c50b913c800b000c77f818f1df6165406881ad00063bfc77d82930c5a1c12001c00d05263bec06880031cee065c09d8ef7013232cc35a80390d621acc35b86e90d7e1c040498e41000a44f4a4d81ad1aa2163c07485851de214ec1dd81571dea03d40a5400580064f0c0878d511cee024c72081711b6e013400680fb02763bdc04c829319661ad4358875b000a3bec05d853b251a3be41eb94070245024e09d8ef70526026465986b50d621d6c002800d1df602f40828167259a024a087c13b1dee0a4c04c8cb30d6a1ac43ad80051cee003477d80bd02e6043c7208ef9020a059c29d928c8133001473b800d017a039c6a8809902e605dc7208db72ab6026e0238e74813304ec77b8efb01ce3544002800d000639dc0cb913d0d7a1ba404c8bbd09e24f0c6fb8ddf1c81026677d80e71aa204ec77b913d0d861c040758ef1001a000c73b819701a243e477a400582763bdc00680031cee065c1498efb01a205bc00280eb01ce3bc46a88467227a158c36186c70e021e143eb8f010e163bd41e383bb035e2e042cb84371df900160028e4102de04ec77b800d000639dc0cb82931df6034465986b5007245bc35886b729363544374870101d206b4778858f0776161477a853b177a055c07a8df6800b05bc09d8ef7001a000c73b81970cae194c32c82931df6034405f80051966016c35a916f20e23544074809901363bc46b18e5f1dce3be423d8d12800b05bc09d8ef71cee0a4c77d80d101d6039c7788d5108ce44f400286c50d8e1aa43c287d71e021c2c77a83bb221d065e0c6818b1dea052e5de8df68277000c0a5410f82ee137a049c53b04b5001600686570ca6196405f825304ae04ea001c00d1df613740018ef7012632cca9686b10d6e1aec36e87010f0a13a427c8efd1bee00144208ef51c82065c082810f1ced096e9468ef8821f165c96786cd02de4b3477c409380063bdc26e800d05263bec06880bd01d6039c7788d511cee01ec23384e909f23bf46fb859700ba062c242810f1b6e3c0402380930d821b0c370879d0e02210428b870d1c8212ec0b7919725d1024e00686531df644f48c5816f02e6094c12b8e411dce459494b40039df6000c23f80928277358c7734003800613a477e4003800604ec00680bb00960f3c9d29401200d04ee001800d1966096c09d8df684b73bec73b80050dce1e1493740059cee062c26e800d05263bec0688a870fbe210417c80051c8247e41da80b482770c6c0809166800739dc77a813b196603ac1e38003087a3bf2001c13b196603ac77883bb04f206340018d511df6165c03d880d177504ee0c680031aa201ec26e800d05263bec068805b006613a477e8597016a15b435886b70dba1dac380827f0712219c967813b1c8205bc6fb83772335000e1498efb01a2039c0748cb31de239dc1dd818d09d23bf405a800307d902d62cb90e50ad9003677d800d0766354405a8ef704b609d423f847b1e023be427984f708e238e213ac2751dfa126c6598e771df6165c8b685731e0202d44684573800a000c12d84dd0766354473b80e91de2003413d927509f237da1f6c05b22aa209212dc0b51dee052e060814a816b09d477e849b19660ecc6a88e771df6165c0748ef1001a0a4c35a86b70d761c043c28d150d9a) (ReplayFast.packedGroup 6 0xce01e8db7006600fc6a84033802a10ec028800108e2028c1e88561080100560368d510066011403b8ef708e210cc00a4077811201b46a88033008a024477f80771c823bf401e8db70002028c238855f1df63bdc2118591097e027428b851b09ba1a0403580952b11027601e8db701e61e6c80f9123012b05c473b4033812200cc77f4091812201b42398d50812300f46db846f1dee122403b8e4100da354477e80910042011422a8cb30a76109c5ad8e76812311bc77b806d1aa20004051808982de39dc01e8db71dfa01dc72080f3031217c477d407780da3544044803d000201dc77f84890a9a0684067809102de4b340b48029003a00ac0829449014220dc8d6823d22b20a346908fd081233bec77e806d1aa201dc77f84890a9a3bac77b803d1b6e12fc02080911bee39dc2cb9178812301dc77f81a10a9a1224044800101fe05b48b382cd2082303203bcefb1dfa16440488e77031e038c0d687050f0a025477b80770e2502560718591031e06b4382878508461c4a048c06d1aa23bec01980451dfa164423e8089007a36dc000816f233e117c2388ef7008212fc2118091092a1dfc37087610f3a52bc1f583ef0a3637dc1e5815b090e466c20f9401207d024677d80e31ced01b601e8db7007f003473b403b807a36dc006c177001900ce77e803d1b6e32cc01a8a071df500561e892710b0d003677d80d9007a36dc01d806d1dfa00cc77b8423097e44f400686c1002a070a019c06d1dfa3bec06c803d1b6e00ec00083cf00663be4231847b012200fc363842108521e14659849900961b3c2c8941d1dfd00ce03b806d1dfa3bec0008e770b2e00cc7c78cb280db3bec036809501b200f46db803b086e13a42778eff1bee03d407886df0d7e407c89e809102223bdc22f84bb009644ba04ac06d1df6036401e8db70076022c21b8f9f1df2118c23d80910d7a1b1c3ad878509320254960809c812b163c21b8f9f1df23bec77b8477251a14ec2c18eff0ad22572036cefb007a36dc01d8cb322de3bdc07d806d08c63be404a842f1f3d03ee77d8cb322de3bdc06c842100ee0f3c9608ef914823bfc8ff84630d821b1c37087850932163c07a844d27ad03d601e8db709ba13bc5848df6812b10ec26e803d1b6e01dca8f84ef1dfe37dc0cc94371f5e1adc529843d196501de210800100ee040c09b40778842000477f809500ee03ea04ac0950a92161a04ac4211f3e1374000845f08e2354407a8df700ee025207ac03d1b6e0664a1b86df0d7e03d207dccb308423e7c26e803d1b6e00d4720810f08be11c477d80951aa203646fb817501f60242087d1cd0b0e154c2fa83fe82071084a8f81291df9038607090f880d700040358f8f1df601ac1e784311f3e3be407393d71966037c2c78f950efa1afc0818d5100a249ea081c03d1b6e03d69358e7681cf117c231840100a23542059c03d1b6e06940d08df71cee39040b8870c80d701ac77b858f1df60014659809b1df210d47cf409baa5a4364366406b807a36dc77b8efb1dfa108c25f858f00d632cca9680b30d761e143668ef90bf65342035cef71df63bf4211803d1b6e12fc21c8948807b01ac073813b1dee00f46fb80f71df6026c2ac929d196604ac2f98d50807b3bec01e8cb301ea03e4720813b1dee040ca96847f0d623c0436e85ef09ba210207ac13b1dee043c77e800101ea10842139481196503d60ac8e4101ea39dc09d8ef701ce01ac2c7800102961adc38088671aa20134227855f024905660ac810f0b3a01aa0acc0e700d64a5c2ac8157824e04940298fa4829700e42b6413b80d6156c26c83cf086251ea095c10f1dfa10a452986bb0f0a1adc38080d301ce01ac2c7849508fa11ec77f8ef9259a04ac720413780ee32ca095c8671ced04a62148efa821f01ac21a810f1dee135c1e7855b28f5043e77d84350002415c659810308fa11ec77f951f1df1040e073806b0b1e026ca9690d90fe5039e2ae806a8067034c52980330d6e3bfc3808da2812b3bec659842909de3bf2036ca5301a642aa019c0e30066294c35986b70d7e1c0404891ff10ce117c224406b812a3bdc218806a80d3063c071877f0f0201a4838870114a601b4a808ce71aa20a8475190671de1025604a8efd1df600040738eff0b2211f473b9057196654b431586bb02de1e1404d87f281cf039c73b40fba34e2102073c0e71bee069424684f90b15039e07380f5996600f6023803c81cf3bec04a8efd0b2e038c03584212a5a1adc35d87010f0a1c340b7849d0137000422f8467089e354204ac43500d739dc07380951dee01ac04d8efa80d703d4035801705fa2282035c0f500d6049a07ac001290232cc04a8ef702de3bec0c1916f1aa103be175922c81cf3bf40358c1324623bf403587ac813344dc77d409580aa01ac86483cf0802117c04c8e41012a43c401480ef01f603dc6fb80e70b4e3ac49f78673174e14ba073c191079e473420d8419283a44445fe8ef909ba033423c8eff108214f436f86eb0eda0564225836304a2330a04ac06b00aa0f3c8648095004a008c057c5f52065025604a806b00aa43242e383cf27de178c20d867528790256035805521920f3c04a409980d60154864808501f20f3c8788095a26a04a2035cefb012a3bf403580af129e3bec04a80991df902cea9686bb0f0a1adc3cf85170d9a)) (q (ReplayFast.packedGroup 6 0x15642bf859b176e541485980911f920ec404680fb0d261a6c5c38b910a262baa046c55d0c02005c2d491470e3e0b1c2bf8bb7012246e431e85510bea06ec2e682b31d5615642ff89a901e603fc34b8abd181227fc53e8bc707c602341518d6481ff2a5c5948b85171e277c51e83e3067103ce16385a9216612e42ff93cd01e503ee965869301e503d67f7913b289103ce2ff8be90aba16a42a882b300b2097400b87c681cf013402791c081cb00a40b140e3a08202ca070c5f9230503560aa8a79156a074c587401391ae004a059c3610651027634a891a81373e94a248fc301f2055a04cc00713d500f6003803c812b001c54f93db1201024642685c08113013407c817f024501de34a88f880df1814477406d8d2a240a034c5ff1c2901066d88dbf043631aa01fc333008201a401f806d022e1c8c45d8091134101b6034803f066601b4020867f00ee3394845806e80ef01a4020807725ca22fa03bc88900820ccc036867f00d20b6401f8f071d1e02246ba8c810d6e1d2403b89a1069901de199867f00d235d48cd8e5300ee40449188253205a454a044d067270e3b3412981dd18d9010601f80690082022403680b6812348c40a44041808e3ef4048833300d200fc84589a110962cac424806d162e0b6404a8391072602647798f1501ca407423d847f00823c4a04cc84b10920b6410e8e831e82038c80e847b08fe3cfc020c0410872568204acf07043a3cd2048c06906663a34840806d00d200fc05b80899e0e0884672407780d20cf45908e5280db01a419992cb1f4a512495491c7037a014c07c802f00da0a243538261017a4e7c17981670c7a5052036c06900da3cd401f8ef305060bec1b182d925ca3a0c595818d01120e52036c33328920d8c16c8069007e4b9403b806d163208748458e7f1342468c59580898ea61d1c1a54077866600fc03492e528920b1c7839037045e3842037c9a1117501b6199944900d24aa401f8a3f145626840ce91530d2648c451e406b96ae0cec5d1406986663b2c1d5803d1f4a0114a248053007e01bc5478d92808b0a2433d40419e3608747a2403f8666010401f803c80830ccc39180410e520104199872300d20114a6a806b1e4e09ac036406b808a19fc03594d5038a0de2036ca0114060cd4502406b86661c8c6c1821080831c8c1998040808b1c8c1998069008a08a411380411d7d01a66c192ba808b0ccc0228d830422084c00f80bf0c0a01c2022c33319a2088c65480419b064aba01fc3ab20063e9201ed32f0e1d00ee2f584a88067181400b401588624f5a009c8e311f6074c466400d822a36a46e1822518c5002e6298a5703fe2ce2000c0011ced0016248941e80033bec01d8d5100263bdc000800b08be395400680051df20f3c2b080e6801700ec6a8800d0016016c00a400b80163bec2ca80e3000a3be4240818f010243a401d8d5100263bdc0058efb0b2a038c0028ef90902063c05c8f0104f60a047788ee7250205bc24c8ecf0359004e006803b1aa2002c77d8595000a3be404d8014801b002c77d859501c6001477c8481007a36dc21084311dee01041e6846101361254659877f086e1d84a548efc8017001477c800b08f63bea005c00d1dfa004c780800b11c232cc01d803f1aa1002e0098f0100663bd40c6800d1dfa3bfc0028ef9010200f46db8001001632cc01a80db0ada022435b827f0e02179405985971df5002e01e8db71dfe004c780800100663bd4035800b008a09fc2f281a11c8205c4079818d001a3bf477d803b0be201b46a8400b801a3bf40028ef9007a36dc02e800b1bee3bec01d8d5100d23bdc25f846100ed011677f80131e0212440198ef5031a003477e80051df2020401e8db700024214354803b1aa2020c022809102de05c40508e4104a60684067828f1de20eec1544091831a001477c80810ed61bec04c4013802600ec6a8408980b60222009c00d1dfa004c094803f1965004e0198ef5050e06340028ef9010200f46db80131966016c01a80db0113402c2b64013802601b677b806988661d62009c0331dea0a1c0c6800d1dfa001477c8081007a36dc25f80691966004c02e800b1bee01b46a8803f00ee118477d4077800a3be41e6803d1b6e01041f5875d0ec61d6c36d8447022214ec0b7817126163902036c4652289004e0028ef90102003477e80331dea06341438069196600f46db8013007e354406a84652a5e1b2a009c00d1dfa00cc77a801300d7038c77d4013800a3be4040818d050e01a465983cd007a36dc25f804120ba1b2c8d586d90ec2419437d83eb08be11946a88045233e51b40b7825301c2448c7788013242e08e4773406980b6109c06d900b029500ce0068efd007a36dc77d8597006632cc01a916c806700ec6a8800d1dfa3bec2cb80e31dfe00fc000808322b23c040d380051df2123401980cf23fa09cc1468ee71de234543c185230f623bdc31483cf0866454201fc4210eb100360068efe806700140008f99034e47f466140158eb232ca006c43509d200342ac806a801b479c2fc84e90a6d001601e8db71cee00140068d50800b11cc00a800509d2001473b8015007a36dc19185871f3e397c29d84371c822d6c65940059cee3bec07180331dee3bfc0c78595000a06b40b7919f196610940348712800b00cc77b86ff20e254b465980050029) (q (ReplayFast.packedGroup 6 0x38e6e686891bb502ce1f281d924ba1d0a057c1d90fcd02561fd8058811b001c38d406f920601bc2ad807680df0234479890311e24b6c05988fb015e23f404a88f500de033e97c931114e502ce0028076811b240c036c55f11e202cc477890300da23e400288fb015e4b6447e89010cce168453987b7011a1f0c4fe85d711d607fc45c40b38c0a4dc2057d2d90bf2240204ac07711f64b64480860511de29cc3db87c30cce168429288b90d2e23b47f5880b11d502361278902810b04d438d406b8ff6474c92740058aa20012005d2790a021672002c5590bea17fc300855b011a043c2ae8005024e40c400b841926da03040f489e3089e09bc4d48233136226b4333862702050016002810f0b3a18042ff80b309de13b406780950a0215742ad85590bea04dc8e6806b010a00740158fc92a8e106406080e30016467407f80af0cae42c43c3400b812a0d8410c800a81c7005c3dd936c810b0014300810f0bfe02cc04a85f5239a156c2ac81370aba16740468085002e1eec9fd8a1526da516c2e683851f120b9c00540858c0217fc04a810f0aba033c2ac806b0ab6021413395471e620164028919d18660d849088956810b15642ff8005021e167430080b309da033c2fa91cd0ab604dc2ae8085233a0ae42b8823b00b217343498a0f12d502be11d8059015e17341b79210810b02548e68361266e2024042950502d602f406580e321ea002a087c63f019f18042fa91cd0ab217fc03580050ab602342c7863d22220e0408892890b3a157426e84ed09de00841ed84b10cb6430c2e78095022a04a41e480010276033c087812a819f4f54067413b99ae332c6318c8d18ea0204a888277269904a63c382e7061242fa087c13b14ba05240a58129021e3c2a0a5c10f1e6d05260878e1682530664094413b9d2e3cf46778f111c3a062c094c21f100a498a08ac0950252387c095847d1d2e3cf46778f111eb204543ee412b99e63dec7b88dd91eb6109417388628253025423d848109c63d8408ac2f90f0d04462fa910d28c24ffa087d52d084a45aa07dc0172a8102563918017012903be49a869712f5033e22289ac815f22844a4864b11dd002e9ea89a900160002035c601011a17d42a28a5e80470b3452340058252008c2fa806b040602341e280050c7d01ae077806b011a156c01180af0bea033c8af857f0afa17fca1e8a150222180407d810f0b9e195432b85ab1f55043e2be85f521e903ee22c85cd0b921a9c08a93d10cf62c8499482ab1ecd03be035857f0afa008c05785f50bfe50f4067811101de1564300834315ba479c07d808d0ab617fc4d4915f026e51849d0812b021e0a349e8872d22b904ae1dc89bb18822e8434b93c90b4a38dc5af40ef8c021512067c08d0bea1804a0280750bfe156c2fa80cf00b218049e3863f0c02444443940cf8afa023401180af0bea18fc2ff86010afe03ec2e485cd0c760a64a0f9105022a4b2c9ea8b21278e0ee494484e9240e0b2c1738206815f15f42bf808d21d602bc2fa9404815f17fc2be857f21d650f42ad80cf25aa4402011c0250036008c0138601015d01ae03586250c7e17d42ff8601003600942ad808d01de01649ea8017247903be44588930c4e223a035c55b011a4d44088812b0bfe17d44d4813b025205240a5806b01dd052e2fa918305160d0420340efa6a2156c094857d0afe43ac31281110bfe1804a1e8f31027617d4046845909d213e4a0e90f5212a00ac903855918a61d5c2e7816701de295c26989e482934d4430081290afa15fc87585f509d213e4a0e90f5212a3fdc2e7413b825617fc2fa8601027647942ac857d0aba17d4300835f0b361cb47c493fb2062106209dc12b22d104de145840682574d4410181298c0217d48f241118c0204442fa81290afe4792094c48d21d5044608893d4822b1c7c2c641118bea156c02c80171fee5072035c06b1129038e16680e2821f0de41be82d52a09041633181be80d70ee4003806b067607fc5cf87f90411040e2d2826d0ba502362ad808c816738b42ce408d816618042fa808d0b5252f420e40f592d2537445940b38fb603d2046c08d016603d631e91b8816715442c3408d8fb60232048c39f0789023607a80910b5206cc2fa80b30c423e04a5e8601011a17fc1ae8075020601640f541038c0203ee7fb841881eb02f4048855d0b5206cc7558551297a02cc04685ff228e156407680f501f60d0c1ad8ecb01fe1d9ca82837b1012194c9c88059265503fe00e802b23524cea07dd1470b5217fc04680b3297a02f40cf40f5817a19640cf8d68816702442ae808d0bfe16a48a38135059a19f432d91cf1b360edc2fa8eab0dc60f7431091b9048e48ac31e815301664104076804b0092173a048c5a90122173c07a8745294d03d630085ff287a17d407a8551214205ac04885590b5202343b380070b9e073c31e8bfd04b2161c8e78621046642d407d836118a61ebc40484b681f70f14184924c81eb180404687db237218c42fa8bfd05ae0e14903859c812316a42fa8090811b1804046864503d217d412c40f3a302334a048c601096902362ae85a90ab21ae404691c1149a173a046c2c7228e16a438f8601011a03cc04892a881e7180404685a9228e1c7c0f685590aba03d42ce4091871a0e142ce408da28e0b1c2d4871f002e15742a882b31d56) (ReplayFast.packedGroup 6 0x3b420c2d1932052051482c8184838b03dc0068feb038a4f649448419239a18fc065861b077e19940dc41c581ee0526944919c81ef19d42ff800d06ae3fac258869107b6461c16b80f727b20ad45248371078903de8e6861b2abe3f5a052c00d01ee00840398feb0ba200b4108869f0ac60d5c20e920f27ae15740608561233a0c042ff87ad014a07c40ff81671af22cda07bc5d1083502c6006835700dd029e07b81b927dd01b63028feb205600ec0a580751b1a01cc05880c1030a155c00f801d0042464c8f08d3108aa05cc310400d8c0a005c03780a705b21a2c3288d8324621814006806d0f5a136c2b080cfa716106a036c00d029205dc0ec85ff0c0a029c16c806d0aba156492681dd024e07c46d48dad18ba109c40c400d829205dc0ec85ff05b200340368d831fd6033c2ae8559249a049c0f88dae819f033c3ca414982ee17fc7f58915029200320bfc1ff066e0002053d2310c0a360c9eb4079883610740168214801b00346c189971b0601e2006c559249a156c0ee81c505b2157409385ff03e218140368d831fd60ffc0bf800d014e16742a88459141e2592006c68b18960774036864f001a18f42ce861b0786069c2449344801b00340bb417f817e0ae4109817e83bb18142a283c8838b00cc037406d80da0714345865302160bc46c186ab0aba2822036c1c500da1a2c329810b05e2360c2af86050bfe01bc4b288cf12a602cc4cf41499b063fac0a441c58d16194c08582f100de01b46c18feb02ee05260ff83370002206c95d83c0819f07fc19b81d900024abc764406d83ba1a2c329810b05e219746c192311fd618142ff80cf158e2b3450c8ac1159601b40ef8ac480db1a2c32982f100d9033e2ff86051b0648c47f580cf0ab2157c4898917121e245409b88151215033e7f5890d0bfe1814345865302160bc432e8d8324623fac0e283ff121e04342ff860503ba1a2c32e8d831fd6033c4ea855d0f25033e08680cf139a0524596855d0b42140c59840cf821a033c4e9855d0d2a2d22067c5050942168406783e7145a10b47aa82dd0fc107160868563136627544e881c5139a077e28283e704090776345865302160bc46c192311fd62d0c5aa8ad10c0a17fc59a8b5303ba2cfc08680cf13b6158c59d41dd8ab2157c48988151675072634a8970838b2b2c08689d2809340ac024871483873fac2fc82b5286a04548158d3a837f137420d406580ca15646c341bb9b6a1b54112821f1b4906be90595450d4d06b60d6821d270106b638e8000834b07a417740df892e32542138e9081b30b1c33c91c081a7034c06f80d9188d034e64a80d31a85067e4db84931371066e15f905a807b066c01e891d0d2e24ba01ec1770c0a067c49485f9125624bc34a8927026e005c037803d03b2248c8ea866b0f82249439d88310e860d54482403d807a24a40cfc19f0bfe24b20cfc699000a249a01ec03d033724b4349892e807b01bc49786950d2e249c48e89fd0bf2241449581770b421d0c0ec8826801704dc00582d90ab615742ac85511c66236ca6188dd11be519c3c687bd14e617e4472400b85b2002c199924d0079002e2ac800a832350a4198400b8aba05dc09b81d90b76156c1ff8e3305b2049c0058dcb1b5a1a242f58dd518ce10a46e9400b80160b648cc86972ac5002e2ad8137033605dc0ec85511c66067c0c888b1114622a491786af0f7e159c3c7800a833f38cc0ec895b0e1202cc49182011219066e0bb81d9104616ec16c855b091638cc0c681910e12248a0c8c10d02e90636384889c82eb07641728237114a1ce209bc80f032225540c6895112b21a5c34a8931129e005c2ae806f026e23642ac855b0aa2122c40c894910c6116c4a687d1123d04de0c689590d2e24c400b806f0d2a253c4a8953512ae076c09b8909033620c42fc833302ea254a0cdc9590d2a253c2ac953512ae06344ac85f912a61a7c34b8931002e01bc09b8909057e1a544a7855d12a2252443184a10c9904de4ac8697126254d44ab8695129e1574450801700de08041aa8feb13fa247c418850112920b0409b419783d21d420c8c95929da06344a881772766005c03781d91a22253c0c8891f040215742ac89091142252415f82e2832306344a88177002e01bc0ec881917a106362ff93b282ff17140bbc397033e05dc28081910d160ccc0cd818d119a05fc51388c51186063c03785a10e421edc3df87c10f1e1cec6e784bd26be22ec7f58d928323066c0c688cd02fe289c462818f00de197433986750cee233c46388bb0b421284236417791aa05dc46a8191031e065cab5419183360644461818d119a233c2d08d0f02fe23120cfc5f9119d065e34a81968337066c46a419d8c0a23020cdc6950ab6232a0cbc55d119506462fc8396831f063c00b8d92831f18141cb418d800a17fc1a4418390ee01ba0bfc8d502ef1564a1f4175a6c22f620b9c5af13cd05c632781f682db001c3724169804a09a2007c637001d059e0fc8d2482c70fdc0ef41598ab21caa0aac2eb05fd054e02b8bc2829715141e24149966a254400290d482770b1c1158633055d04de261869e82570d547f94129864a25c208ad2af1f022922088c2c103b641fc39b87310fa61d2c410868f28a5043ea5c83511fda095417989fb0792045c88a82b082070e6c011405b80b6310a07fc23120fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1e402784dd1fd60eb405288f903b218149eb85f71329029628485930b2e01bc09b81d90bfa180c4cf891503fe3c5a051c079009e13742a9858280f315642ae85f9001a0d5c0938605008205dc02784dd06663fac93e8f9f083a01e49eb841b0182008405180a500de04dc18081ff2a7a0612052c6ab00de04dc4b2891712ea0afc1f185052469024610980cd177d0106006835700de156c020408b9b5e3b84ab140418c0a01042b1808b0abe05dc02784dd001a0d5c7f587ad014a02442fc80a71b5e54fc35581ff00f23aa2053c1d329863714112821718d246446de40918bf2010402784dd0abe1eb40528feb2576151402784dd0aaa160c04840a5801a0d5c89840418bfe010430285f9001a013c1ab8691037d01060208439007501062aa85630116157c02784dd0b06013c26e8feb008217dc30187ad0122535495d826a812305dc02784dd0ad63822020c09102ee013c26e800d06ae3fac05380a503b2071c6ee80410f5a2d742fe86a50421029e26e8e152a7e076405392470d5617f43d6856b1dbd029e26e84a518b61b5a048c177009e1374006835706663fac04880a503b2071c6ee8c6b00821eb411285fd2576371a052c04f09ba15ac6d840919c2a54fc84b81d92a41022e2af800d06ae158c093408782fa535c89680d080db4d8c32389bc809f05dc2fc804e809301240f8403789761a0401b806f03b2258a01bc6fd043600dc03680870a3215b2043ce791a72119473d406d9e1e35f478a40699f024ac43b9404f8c0a01b400683571fd602c4045810b029601a42f5804f010e173402b871503e1013e034800d06ae013c04885cd0d224ad2048c00d06ae01a42f5814b02163fac043d1bd0d56218ca9f81ff060101a604882b5010e042c33a8feb00d2029c8de8c2d017a051408080a4814f01a400683571fd61aaca9f812f0cea003419981ff0cde0f141c19013060612cc08087410cb61f242cf85d680d300341ab8675021605f43558feb00de54f433782bf03fe0ccc1e28383060a1cfc057806881230034043810b06ae3fac04891bd0abe346a043c10b0cea00341ab8feb286a0424a1a800d010e0efc7f59193014e0df41bd865705a6473431e920c814f0034043810b0a8a052c7f5919302f250d433a8357066606c42ff8111256e0f540534111821646f435594c31c2a558c3b882591392271408889d681a303449d44087a86a042c33a800d06ae3fac043810982fa0246a61806f02f61cdc617953c810f00340898feb0cea02440999193010e042c014801d00560404084938518fa4c1414d863e82670624014802b026609220c4c145019213d4a784091801a0d5c1998feb0122464c0c481b1007a044c0858675014a530c0d0806e814b12cc015801d014a46f20d8c10105ae029a0c4c37f1d7a0df2048c10b0cea00341ab833302fa530c03781a1007a024415e8189272d024633a809106fe461c0dc865b095e3e120d0d41303131cdc0bdc7bd02f505f625391bd1a0a13fa0bdc6ab1c5201a20a5cfeb0295022e7f5808b02970844109802d0267033420c4113a0260f1207bc5cd2405022e058867500da00341ab8feb01ee03fc04540f7a716049c20c941d094e13f2045c0b10cea022c27a8feb001a03dc089802b0291044e006901321a103de0689193239a0d5c07b814520260324065841907b61e5c1e28b7d0c7a186a07bc357005200ac8d481010376196c1df85ff18fa072c2dc40d1803a0084053d4030289022e006835700de3fac03680a7069e04dc05880f7239a19d419983b50266044c0138021096210441ed918709fe0af417087390dee068404590fb036605ec0be818902960f140e2839d0b1e03440d880dd0dfe087c370884118ad052e1df814a838b16241e241b38aaa028c05481b3285906867f5834f026e066c1b981a11fb9066e31184fb1a69044e7f5800d06660d5c33a80f7069e04cc09b8419283a0bdc06584ff02263e141bf837b077e06ec06e90b5043e3112099d1cd0266022c0c2ca0f08ee10320a5c0e906f60df417b8263221504ce037803d21061ce437b8797283a044c0bd8151131a07fc48840f78cea00341ab8feb21ea0f3c06380c10196123407b814b028a13fca5f8113094e3e140d581bb077e0dec4f8803d026630b40bc41338266226a0a5c4b309fe040474a92b681ef151c02a8612814f02c433a806d001a0d5c07b83cf0296029c75a414ba8a2317c6de8dbb026310a409b40f781ee03fe03a80730182441a07bc301026d02c6006835706663fac34f898300de243c33781ff01ee066c05881fd27ae0c02058c383121e3e04958898706f202c207bc00d00da229c1ab806f021604344b680e188364f5c83040b1871e00f2052c65b0b8e27ba036c00d06ae3fac03685f9014a2bf45a08563179e181434f85ff0166305a052c06d0ac603843028feb001a15740a580b10bfe15842fc80f706ae47340a4841904b207c406680c10196155c126821301fe029469d40ff801a052c2fc835706663fac14e818501fe2b345768b0315aa23fc7008a8a81ff0ffc07f40e1816217e430280f71fd604c2058c6050bf20712052c50f007a267c4d3823511c901b630280b10ac602942e881c50aba01b407b85ff0ac20ffc006835706663fac944814901c218fc14e80ff83e204dc009803d060203fc0b384270852) (ReplayFast.packedGroup 6 0x11e7ef826a807700ec24b842301bd00ee0538c90804700b42db82430095006e01d8031008e006c011867d094e103c20587ee8077158401180510abe006c02380310cfa129c2a98de10076478c20783db0b71014621885108047008c02384a71f51008e00d80230c0d00ee028830a8037011c6f0803b1a52016c0a085ab2436065400d9013004601e202dc047094e1e646f0803b00b6470c00d85ad004600c433e85610aa60d848568a490206064202dc0471bc2180426a90948077011c490401b8c0217840238de10b5616b42538799004600c433e80070eaa05042ac855f0ac2154c190801b098e07340f190ad0076016c026924d0125016e0238de1094e1e6433e87550282006c0e684ef2379006e00d8a208047016c0118521008e129c6f087990b9634a40b1405b8046011c018867d094e157c2b08de107aa3ea42dc87ef00a3007c1c340238a42011c01884a70ac2157c8de855323be3fcc6f085470fda130418580230bb619b2011c67d0f32180c85681b9216e008a023c657058a0b44028804725ee016c2b08521024646f202dc5590d1a493418490d0808f157c02882d1059e0b34162803100be016c28f85110ac2011c091405f8abe014416882cf059a0b140188521008e45348de405b8abe158416782cd058a00c402d81f5008e353c02d82c50bd601442ac8007026e017c1848079a1a20d8202dc007058a0b3401880510ab216f409b82cf28be1d6402d826301d2017c283836080bf0a9492681a880b70b3c16682c500624b5c7e8405180a20b3c168805b010638ba02dc031059a0b3ca2f85cd059e00c4166945f058a07d4028c2cf059a00c418f40478ac20c7c8de8fb9061500c6028803105a201e488d804680a3157c02380530062195c026855304e218f42c3861a808f154c01886570abe161c30d80b90062195c023855f0b0e186c01087fd2379012e30e8d010c41011e01882cf05a2011c694802f079e00c416782d1008e34a4017804b0576413c29084130c0d011e0188657197a011a025c3f10a21011e01882cf008e012c274904e809700c416782d100f207340fa40478ac200c4023830d1fe60c6c2ac83c30d19011e0238031059e0b440178657094e55ec1eb894b0c420984132907701d9011e2a98031059e0b4401781cf0ab20b3432b8079094e55f429083d70c4208cc9fa80070d264b845858699124e43dc610403785be23e2018c0310a42147c0234031811200dc2ac8de10b6a16a42db851d00f2001c17c82530ac246f42a9855f07c2022c0a08143261646ec89c8d29005e00c41fc8051009609c413786150c3243ac8568479214e016caae917500de05e40ec818c80b7034c02d8091014605e40528c47190e31e46478c9300be064c14184631f59029610d8e7f1a7210a43f440a3918202942148d35033d024673e8c950baa4fa46a1408b806e46f46f0843102e5022601b808b237a10c4044408b8a3e022609580478a3a34346f040379bc2147401b851f0a42343201bc0910cfa01e46f085b70b6a022c044810b0b52167c28e8007094e094c03090ad1a523a040188055008e01342ac811d0abe09bc09686150c32024c7f980a3216e02bc01b917507be01ba01bc05b006e325410d8e7c806f157c26e80b1060200da058c05f0436311c64c8c790dfa323c14281932529016e7128e651a6e32147348e5d1cd6064c141805a815f001c2af80931a3e55740578e251cca39b46428e691cba399c7388e6b03260a0c21384832b8102be06982f9014a0674053c4970852037a052cc871932324c63c8c8f036a120c80b40a3800e157c049860502e5024e2de8361035200047438e63191a3a2469e821b08ca295a048c08b0cfa01e46f085a9094e01846948e81009a50d2045cde10b5216dc28e867d028213540b9808b0cfa0562045d1bf0662542c8564089894e356c8dd824501f20224437826e80f301e425394170b6a16dc162851d032a04648078fa30176030c0628d291046272c6f782ed0fb246fa03cc5590a9652ec3464041a9961a4c0d44039a0fe249a01ad3f7237d00362fc8605009e137493e85ff0c0a00341ab803503e21a440a44035801a1a1c02784dd00f200d43d6817706ae3fac0e1820d0cae4ac48f2841b0702534420e8d3b005a00ac01093150f2e030406583bf241a0c5c9ec8013011500d62b08035001a0d5c020803900ae17343488605080500e6302800d06ae013c26e80350bfe1f9426d86590bf2083201ac00d06ae028c2a98079008205dc02784dd1fd60ed4048856b006a531c05280390bfe024a01ccdf31dbe3b547378cab01b6062c01c8427016a3b7201ac55309ba15ac25d84db0caa173c04980a70069024e03781d908d100d66d88cab1dbe3b5401a84270b0e3b640498edc814f10e493e40a58c0a3632048c4d9087e3fac0068041012202940bb80a707f2551c02783570aa617e4301807900de02bc0bc814f09ba15ac1f080d10f46040405887370f7a3f644c583a91319040603c804f1fd6150448940d180de1cd43da80b1122a0ea448b40b180de30bc3a182b511c502be45688a9115e3e7444d40a78bf2013c26e93d6814b4aec84785f70bfa44b2048c0a51fd6003402784dd0bce0242052c43f0146154c03c8177009e137469d80a5086215ac09b8cab08523b72052c00d087e05dc69d83570146)) (q (ReplayFast.packedGroup 6 0x1a32068d2a5058a034420b841b0196179c2ed8f7281a34a9416280d309de139419880d1083203341de40d3814e0d4c00b80d301861054303943d000a00ec4f181a881a701d406080c381861062068c2c509de51742f6952a81870b147d484f50bce54aa05dc353002e066c99b40a7a54a0b1405380af815e4a2416280170c0e10640d28a2e815f4a9416285f923be106c27784e50ea9029e7d485db0bce290c58a935b034613d40a3409d84c60f2201fc09d007e005c30280a7067e01a201fc0a7067e01a4053833b015e24f419985f9128a181409b80bb007e1a2c2928c0e817724fc49b86710f8a1ee43c48a7325f224cc2af8934807f029c19d83330c0a027400381370ca619d434282f1126e00fc9f385090ab224ea05cc3ab1d96011205ac3e513ed02c6002868c815f029c19f85ff00d1029e0538895015e001c00290de815f001c05388950e362452053c605013a029c00b816c81533e940d792ca814f02d4057858f014e02a403740a7816a02c400380a70d262b3a05ac4210162005c0038306813b512c04e806e815f02bc058c007123502be34a80ae814f0d1405340af800e244a04ec0a701520cdc003809c81531f3c19b80071226003419b8007066620c4294852d121e243448485ff03ce2452053c3371129029634a89928147264c29680938d2a2622048c0892499022e294800c81131a2400640839fe614840068358810306547c1407f83b20d9c993407d94da001c5a38337160901a69fa8559010225e42ae80690ab625a4459807d135a01bc03f9204810300144d1407da7ea156c03e407f83b2234a03ec005134625a49aa894300d201bc03e8007026a05dc01e81d920fe1cdc3de9327135217ec41e813680fb01a4037891900fa26a48c1817706ba05fa03ec91912d200144d1806900de17ec0bb80b3026d01a64d8953300d21cf44d440698102268c034803d031e17442d0807d297224643c8807f286a0ad408a902b139e15ec312919c80ff02044d1806900fa52e448c89b1031e00f4161866711ce01fc0eb897920d2128c34a89910aa2266a03ec0811346187c4b48069007a26c440e81cf23aa1edc3df87c10f9a1de4393807f12f20fa403e88e703aa418c1b2917d116603d49a795750d2a26b49a4825f1336110c11985510e2205ac029862280fb02044d1861f12d2063c0e791d500fe25e41f487bf0f1e16844d8866700d200f434a899b0aa226448ce84a328ce18943b7810b29762462035c017058a0d4433e832f207501a64d880690ab650ea034c0811346063c03588e703ae01fc4bc896907d20b1c4d886971286005c0ea807d01ea2e6c1a889190bf626a403481ff1a8e1f8c6a9406b80fe25e44b4808113460fa44d8818f01f61a5c4a182b50c7e17ec31289a900f201ac48c408193620014a1d407f8ab24fd203ec0e7015101ee03d869b00f6024c045807b00fa02440418693112101f604880810126029403d807d00fe02bc38d8085000e1a4c42a8f05108e52e412a8351297602240514091812601ec04881cf010201ec34994b9015e029c42340af80f61a4c0498886814f076403d86931075028e051807a814b01ec349807b0aa2028e34c888281231c6c045c693110d022603e807f0aba406c92692991c91020e91784090c21020603d869310c901ee40f809100f6020c34b885e80f7001404480830146029c34b808300fa020403d886101160292053c0830d2e156c42c40a58106156442d40a38d2e2172048c0832635022604880830aa20222048c6970106154498d885e8117150c1f487a481134c6c4414083810615740418089001a14b400b808b00de0034280855110021e2c409408b8106022400685291021022604180890116223404186110faa02442ac88748117022c41f8083107201ec03f855910ea0244392825f03ae0222045c08b0106156443a80910e9e028c429855b0aa221c4415807d010201ec43d85430f521be48d988450566182c2cf85a9039e22141f4846a8147022c041807d00f601fc1b192c706d60db44228383058621442a8835122fe52ec80d83c120ce09846934091810601f404087a70121024e00280828123150c2a8887a811715740414089800a2212041c8170d2a207a01ac559006a41544d44035823619dc8ef917f01060b1401a84e70f95020e8ef84ef02e101e609a91db0736226202fc2c7052d016e02d868113ea1584340868d0d261c6c02d82530d02017c1cc89f480bf017c28580790e36001c34086991616249c60a81db020901e638d800700be016c12985bb0d0252e41a8825503e64a6401291db0d26142c34c92e1021e249c61a85331e45017e12985bb0e362e5c02f805b0d0227d4349871b04a62e5c1cc80070d024b7c0ed87190d321fc44938051058230dc64485fb1861016e34c869302de056c00382530b761a0453b868d00b630d46c487bd0fea01e402f8065290a305203cc6990d2629dc02d8c350b461a0412985bb11f207c48b085bd021a157c971405fa9720d44a67831480b71a643498a7703ae1a04346816f02b6001c12985bb010a249c02d8c310cc238a43e087bd0e761fd483f868311f252e41a894cf062a409202dc6990d021a3404289270d2629dc0eb816f02b6001c12985bb1c5617ec119801711f207c478285bd02a215547b74051800e1a0c8e58641104d) (ReplayFast.packedGroup 6 0x8040518025000e04dc2fc8c2316062de45348bd303b220f2051c60501750286a5c83510631026e01281fa80db01b4032409387ce04da03ec1d902ed01b605d809300da378c09b800d0a5214041008007015e17fc037898b007a25bc0f788a880db028406180a301a2026c612938d01462fcc05189f3021a2d1c057807d10061cdc39c87bd0f1e01b42ad8bd481a3026c05185592719028604d80a30141030e05780a301362c12051c0af00de0034049852512fa003404980a30a02030c4548911057e17fc261898b03b6002a061c00d012614a44b740a381460032049c093132502be05d8605015d02ee04d8068815f005c032c0651325029e04d85ff014300149c6409b8d26264a001c2c706fe559c8e0826b04de0adc001409792e24bcc47c408f884604da040c3810c7d01ee10d8000806f1ccc34c8036807300e447c406b807e05da032c697127101460288a1a80af0104002932080230a5497f80108083493435c805706aa01bc020806880af1ae42ff835c808308fc0028057039e001c01187f10e6641fc0204057856a29242de943508ea131409c92d680ab1814012405195b62afa024c69301a9008e9ea80552866014492683510ab60014003809f056a0124411919d21a20e8c1d080571fa215748ce82b50aa2440406080232189015e81e82651d39014602894330ab615742de8005000e1564035831c80a31a64349899d00ca001c02b86930d06198c32f873d15fe01440ec8a6480af0014a7c4055a7aa50cc8028351000a0e6c00390d10ab60c72020c699124d006603d8018807701ec3514025826e003e020802500760f3c95282c5002e015c00789cb23e600bc02a82f4801f00ec1e78017058a4a9400780250082023c04080c2811f0f3c00792a5058a005c0474057879e003c95282c5002e015c047d0cb019a08b4848833080af003c1e792a5058a005c02b8081819a08b420a955680af30fc9d7404180760f3c95282c50082503c16d8056808300ec02085db27ad0106277803b004a05040a18c3f001e0f3c95282c5002e031c066822d082a3e8c8f9820f00aa477ca898c0c804b00ec1e792a5058a007c0128029008246d48a7855f2259010601483cf254a0b14020805709ea196a02bd0cb0196051a020c041003e003c1e792a5058a005c11683310656082c1a9841b00d237844f18404808300a4012801f079e4a941628419082e082c6b6832d080a0d4c4f18068801f015c00785b70102091c0c3400f80ae471c1e792a5002e010400e808f096a4ebc82390cb001e44ba047c01d079e16bc2d488790b324e7c68e4057879e4a94162801700ae023c020853f270a039408380f902ba196c2a582f12a26172c38b408f80ae0f3c95282c5012e196c047841b015e4dfc6cd835302a650f406c40978052007c8e385b3236a07043a88606811f007c2fa84cd229d020600f83cf0832105c4bf84a724f5015e1e792a500ae030420c8417010207841fa408180360b1400b804101021e640f24057879e4a9400b805701960e9c98f813f0482010202bc3cf0136471c95282c5002e025c05082f12a261eec0b48057011e0ab2050c2c506fe0f3c8e3805501f200bc0f0800304dd026e8e382c506a6152c0cb811f0dde10aa04bc3cf238e4a9416280170482010400e80810cb6025c1a9854b22321bbc7c985d902e1025e1e792a5058a471c12080170082020432d8097201e390c2e3842a812f00741e780170f76023e95985988103471c1628017010203f40f2854b0f7501068e382c5005e47cc6b580550ea2544a01dc2c5007600b4013802b00420f5c1ec83db0082461c4da85b10cee107406680c10196023c965894b049615dc303408f80760f6c01082c5004e00b41eb89b500560f642d8841d01960304066808f12960942047c07b007600ac1ed8021058a009c0168041136a0f642d8841d0196051c066820f181a030403a8479241e461c33b801705f2181c002943d0b9e07a429b89851f3605949b680a10602037438184ad0d42486413e9578808300ec1ed83d907ae00840158027005a0b1400b8041230e26d42d88677241e107411694490c0e06948dc943d0bba154c04d4041858a0c4c8c3403b80760b1404780c10081023e01d80a701a2005c4e58353254a0b140479041012e431c29a4097882a1394a2e86070b924e6400291c1201e14e2047c03b002e034411682c500830e1420b403b814e4a240688311061e0d4c162801705f2023c05e80cb034e0e9c03a84171f5600ec2ce8f970602137425384b31826025c1768c13002e272c2e780411ed2158c05d816702ed02ee67a8ceb19f216540a640419c86010204bc9cb017603748c281691fd2544a047c0a701a20c4495282c501a6023c91484fe811f034c04784b3014e034400b89cb06a6544c7c480a706a6181c20a80d1011e12bc2799289254a025a05dc07b04ee12b401d95110fba414c67a847f19f5025e00b83532a2617ac4e5863f19fe0a3487590990b3a025c440815e812f215c05d408f89e616740538353094e304c1768d8d0caa034418780171396173c3038097214e46dc69d808f0076390caae409781a20e9405382ed1b1a12cc25784a7061e005c4e58353058a181c20a9041012e1d3472180410075025e04b920102bd025e0928679012e43ac13840d3814e005c1a991430b3a))) (q (q (ReplayFast.packedGroup 6 0x15e16382ef002e009405c80a8809f36342f591c08013003c302800f0bfe003c027868b003619cc004800d0bd1013e007856100ae006c40384c1009d020e2fc800e80af003c00d85f90029002602b800f0036002426785f901c1015e2af94d71a06020c8968e2e8013003c2ac855f09b61584041808700ae1814007868b0cee19cc00d8049093e00340448119298e063c3b28381083a00fc31f80c101960e34aa3804529ce02dc0044089801e1a2c339801b019d015e007808709b61a1c02b94f2810f003c00d8085010e026c3944087801e021426d85610036021c33980ce810f021400d80871f521382043c4db0106158432b94f4810b18140074083801e181400780210036013e2fc841a805f1da402d4027810a029403c82a680471a2493f83c88037003c00d80830c0a14840278675010e04640908561004e129c2af8ff329fe0ba48c38fab005e4db40114087811217e404340898a4210c48de40878a42157c8de80270cea006c04340278a4217dc0448027237a43d41fe83f30b9a031c9fc4027811217dc3018675094e048408c8a210cb60b240aa802720650226290804f0036341a017cd29075e00ba00dc01b003f17fc007401b8036009428f91df001d006e00f84a7003601242af800f0a42023428e867d0ac202240278605012310649448a2e811b19f432b82cd0eca2a2200fc00f0a4215847f9801f061a52fc24685f921ea18142608418803f007c00785210ac219f4253865b011217e42dc408987aa130200fc00f0a421584253801f005a151c30289ee810b02147ac40618122005a01bc0370fd500160488061000a1574046855b002e01ac2b88e15002607c41ff8089006e3b0a048c0b3001d0236045800e810b3d8429e8e5080ff1a5c4d54079884a04da031c063026d01b6213813680d314ec2b24065895e0192030c091001d016e01f87fe80b30f4c053404f89ba013a00cc05d0031012e95c8060808300fc2bd4039807e03ca01bc5bb08b500d601f89ec80631a748cc4023891e18fa007c0690d0250f40074011a9aa084440d948c801f003c02b8034801f004401b8099001e1a4c50689f90ab230048fb864a802301b402d8035006e004404c800f004600c43f88733007216f40e78e1505c900e600880350062016c0078e1500461fc43c48031001e15542ad806526de41bc7f281c8806f016c00793470d26016c01a869b00822b7a01ac05b006e00d40079346806f016c01a8681000a2c2a01ac05b217600d40f880370072074c02d8099001e1a040938e1505ca36a439d835d0fee008a01cc035001e238a01bc05b006a07c42af85bc806b001401c90bb006a074c02d809900fe00dc01140398d0202c4008882d00fd00d600280390b7a073c01a805b0022026403f8023026a00de3f88733006d00e62af805b0c0204dc0028099014500d60028a94802300e42b080110aa600e2008c04b00b600d403f80230fe21ccc008809900f201640e7803680f3157c01c404ba7aa0044020804a80b7278c008404b80fe00e49ea801100f20b348ed933d0736035c60f930b0662193c04a91a9037a0d1a014c029003a00ac27540398022278c0088035013212ac30080ba806f1a6401c4035800a0046a7c800f811a1c6c00780110ab22e5a008c0230fe21ee4008809f001e00d4008800f013e008c3f887b9039e15642df8649006d01262a98064806b073c2dd83510e7a475401a400f8e36003c340907900461fc43dc8049039e003c378869b00222e2a024c0110b79003e008809f00461fc439987b9039e48bc00780490d26301c0428d2c8093012415a804a801f073c02482b5001e012ea8194ba801f004401187f128fe0fa43dc922f12ce004401187f1001e04dca3f83e90e661ee404285fb23aa2d9c83f8aec801f008c3f8873300221084007809f039e012c042947f016a41fc5b1404b80461fc4008947f07ce1ee49178f4f28fd00462b1855f00221c6c01187f1009649540ec90ba80970b641b7401192ee1c6c01187f10f72004491781cf29721a042ad868c8023156c340860d00b6012c4bb8a550092028405580108143156c340860f0e3500462fd80a1105e099423b80110c7d02861308e2b105d016e4bb855b0e3616ec34080a10d19012e4bb843114a90126349804927aa1c6c01187f10e66001c2dd804b15760214549805b01aa41fc546405b80924f540258abb0e36008c3f887b90b7652e412a81cf0d9218bc8ea8ab8809701249ea871b00461fc43dc85bb00b6030c52a94b904aa073c83181f3253247540e0804b0bf630f2025c55b0aa2012a061c05b0b7607c44ee4049a7aa1c6c01187f10f7216ec91781cf2972012205dc0a3026d02ce296800c815f149c00640ab88a247ac05540a789a23122052cf571ea214f472740a38d021a64585812925c102762aa806480ff01b4002943280ef1c1c09b406d8d261c6c4d2406580ca028c0368017132601dc03f80a300da027409b80a5168a029c60e80b314cd01b62ae806c813b257c2b1806c80ff02ec2ff80af00da02ec0518065004a04dc2b1807f16022ba41f28a730f7e1e3c04e8af51f9a060c57d409d8ac201b203fc07f01760194100803c80ff262c05d806d014601942b18355000e04dc03f8a5107ca1c240e78a0b14920274a1a407f815e001c03f40af80da158c05d8065014e) (ReplayFast.packedGroup 6 0x1ab2014c0250d22003c20c401980560044014801f00260054046801b000e009421e857907fe29c46318ca1005a158c70a4013802a00ac046817700c6004c03c801f004a0054037808d09ba004400384ef09ca13a40b8809b001e43f401f84191c0a3d5c6e583cb0d2206640788ec303a20062007c011019a003c055402b810a00aa016c07d00dd00ae01c802b005a106a01cc0cd083900ae0088089041e00ac19680ab059a003c20e402b807200ac20d4039917a051a01bc69700a500c634b80308023020c01b804b002200e434a805e807300dc025869d002300440328177122601ac01c8996802305dc489802500de26ac0bf881b25764abc00880a3008900e60ff838b00720002025c0151f76008404292370182106201cc81b25764abc0224037810601ac00a8037004a157401c956300de1a5c0534039804a005401b855d024e00e46e48099012202a420e4039804a005401b855d024e0264048804b00d600e2025d5632a7e0e2c053806e802b01ac04b8015010e012a00ac08501020214009801501d614340384015802a01b4047813119a901b67aa807919b501460068003002e01440518f6280a30034001807500a23dac0368ce280a3028404980a4800b0014028400f800a08b2005c00b001d02b600293d081570c9c00740a9800a0e32053c005233102960028b1e8147001405b40a1800a0dd204fc00526d9026e9ba800e813320c40074097a462003a04ac00510850246296800e811b149c007408b8d0e003a044c677001d021e339800e80f7001449a4075800a0eaa034c0051279019e002889e80cb001449d4061800a250202fc005128901660028a1a80af001456c4055800a24fa029c005120d013e0028358809b1a24007404b8d16003a024c00514fd00de294800e806b00145694027800a009a009c06b001e18140094031800a303a009c00f0062004c01a8cd9246207f201ac00f0062004c7af806d1ea648c49eb4031801e360c009c00f0026020c418803127ae3d4a018c00f002601242ff855b006d004e0098005006a37340128049012e00c40374013809610f4025800f0092015c76380130ac60ffc9de85f702ee42b49124013801e17fc0128012809701247a9800f0ac617fc01b40498106013201ac00f004a00d47a9804b0bfe0122025c00f02ee00946c68685099601342fb85e700964892026c00f003614a48f3845d1ec101260938563006d00fe20e841900364c5201ac5790dda003c34285c727dd00ce04d8024804f1a5c8ad4023800a03ba006c055001d0016007800d0d12003c011800d004e13740198005106500ce01384dd006601ac0118035024e020c042803981fe318c00a8dcb00f23732013c023004e25b400780af007d009e0078605001e05dc0118027001a01242988005007217fc4c04049801e00fe0bb8033004600d40068525007e284c04b403f801e0034019806b006a008c093850101c6003c01a80330046049c035800d010603fc631867500f2372c27290f5035603346d483bd00f500e601f809302e900d62b1800f0bfe008c04283ff006600dc0bb806b006a3b0c9268012806b003c019806b0bf217fc2f581f11af6335415a9222804f00cc0374023801e0034011852b0036020c9eb4023801e0034011800f009217e400686890ac214ac045801b00d6127c7cf841d0836032c01594e7004d00960078055004a00d40198695007e19a2012c035007e00cc0128a3b004a5562019c033001d00d60078605001e17e400b804f003a334c01c804f002e00746698053003600d410981ab0099014e9eb803980be3d1a01ac00f006a181400bc01700060eaa01ac00f009e021400e8177006a000414580450bf24aba01ac177003a013c0fc8039006a003c06680c9018a17fc2fc90eb20c61062027c00f0066003c02a80b700a6003a012c00f0c0a013c0308025000602da027c061001e009402783ab00a71814001404f801e0094027883100a64224881808500b214a40358cd302ee0194175806700f206ac7a34065801e1a1466980f70e5e017e03c8f4a80b3003c345867300d6334c7a6806d27ae3d1a012c00f23be14b40124053809e05dc007803f0bf24abc00080390c0a17aa027c00f0c0a003c2fc8025002e3e9405b8017003a00947d283ab0dea013601a8176808b00fc6698ec1044a3cb200ed24b001e1d64012801700060eac04d85eb015a363403980750a8a19d400e80bf017a059417a865904e253c405b8d3f1a96225a001c00f0bf2003c001868928920b1c17791c7008a15840268053030215747e285810a61013600780030d1251240228117058e0bbc34291c7230e21ba022c00f058e000c34482ef2892014c3428017004a0134022865b224e04ec7ea84d502ad011632a8044809b003c163868905de512402986850b92196c022c4c92185000e1638017004a14540078003009e1a1c1639187001e17e400b802508324a2406080450c7d000e007804f0d0e026c00d85ff058e461c2fc947300b2019425991c7002e00948e0804d00be000c1208e43052201a202fc00f009e1a1c16391870bf2005c048404d8036158c092804d21250166163805901ee4702027c2c705de512400f804f001210ac02bc5631051013e00f8057002e009402f806b0002013c0bb8b19010e087c66a808f0359021e665806d1e5d)) (q (ReplayFast.packedGroup 4 0x3400d8697002a005c0098021005d00160058003001a028c00f80190016004400e85c3012633840038f6502620012005c083001e002c03f4005800a0142010c00500ed006e00280a0803300141ff4017800a2cfa00ac0051801004e0028b74801f020c02a800b8016003c00f89a4801f1a5c00f80690017002c009806f001e4c1c02f869d0aba2672009c0130aba00c2009c06f001e043434b8066801f01bc0bb932700de05dc0ec87c10e76004a005c005004500262d08040800b001c0044001800a00dc042800b001e17443128259059a00048c3863f013e1062005c08504a60034037801f0d2e1a54034800b00c9003e313869700c1001634b8005010a007c019800302ee0be4051801b00f601a401e8093005d001634b800f0c4e23fc312801f00ae025417c86670ba20164002877100920054013803500b61d043e49586801f0b6417c800e802b523c8d78245002a02a432a86570c9e05840234015a50a523c8d78245015a195cab3400181160002009c06b05c900460068016801f013c0004007809a00060418013002a00ac04684dd0022007c00c84ef09ca13a40b8809b005200b40078011000e0be4012803f083200841e5807319aa31d466e8c63008601740cc80f1027a1b7c01d81b5036e00049158cc0805b00440038ca1001e) (q (ReplayFast.packedGroup 1 0x14a003c00b0006003405140058106001403f81770d2e002c001800d0ac600f445a891b06d2054404e400180020022002c07f000a007c0bb800b0006) (ReplayFast.packedGroup 0 0x85000a002c001800d003e020c003817700d2015401e805f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31860 : (runProg 6 (evenMask 217) (s31860,get4 s31860 0) p31860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3975 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R Z5057 u84 84),Z935,Z935⟩,⟨Z1760,(R Z5778 u127 127),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7232,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4668,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5196,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R (R Z7439 u80 80) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4797 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨Z2242,(R Z6886 u80 80),Z2242,Z2242⟩,⟨Z3472,Z7596,Z3472,Z3472⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4870 u12 12) u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R Z1499 u125 125),Z5587,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2440,Z7037,Z2440,Z2440⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z5080 u84 84),Z978,Z978⟩,⟨Z1818,(R Z5822 u127 127),Z1818,Z1818⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7283 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4739 u12 12) u76 76),Z294,Z294⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨(R u57 Z2086 57),Z6796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z486,(R (R Z4815 u12 12) u76 76),Z486,Z486⟩,⟨Z1385,Z5429,Z1385,Z1385⟩,⟨Z2271,(R Z6912 u104 104),Z2271,Z2271⟩,⟨Z3525,(R Z7647 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4890 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,(R Z5649 u127 127),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R (R Z7077 u80 80) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R Z5127 u84 84),Z1054,Z1054⟩,⟨(R u116 Z1864 116),(R Z5871 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2939 57),Z7322,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z5315,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6819,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,Z7522,Z3375,Z3375⟩⟩,⟨⟨Z535,(R (R Z4834 u12 12) u76 76),Z535,Z535⟩,⟨Z1405,Z5476,Z1405,Z1405⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6938 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3577,(R Z7723 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5692 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7114,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨Z141,Z4447,Z141,Z141⟩,⟨Z1103,(R Z5157 u84 84),Z1103,Z1103⟩,⟨Z1925,Z6737,Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z7400 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4777 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5354,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2210 u35 35),Z6848,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3425,Z7563,Z3425,Z3425⟩⟩,⟨⟨Z637,(R (R Z4852 u12 12) u76 76),Z637,Z637⟩,⟨(R (R Z1446 u76 76) u84 84),Z5523,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6978,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3635,(R Z7760 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z895,(R Z4990 u127 127),Z895,Z895⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z7174,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3992 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5063 u84 84),Z943,Z943⟩,⟨Z1764,(R Z5788 u127 127),Z1764,Z1764⟩,⟨Z2719,(R Z7252 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4692 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5201,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z6781 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3117 116),(R Z7447 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z436,(R (R Z4801 u12 12) u76 76),Z436,Z436⟩,⟨Z1368,Z5397,Z1368,Z1368⟩,⟨Z2247,Z6890,Z2247,Z2247⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4876 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5606,Z1558,Z1558⟩,⟨(R Z2451 u127 127),Z7056,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,(R Z5088 u84 84),Z987,Z987⟩,⟨Z1836,(R Z5837 u127 127),Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z7295 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z298,(R (R Z4743 u12 12) u76 76),Z298,Z298⟩,⟨(R Z1206 u56 56),Z5285,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),Z6802,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4820 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2280,Z6921,Z2280,Z2280⟩,⟨Z3545,Z7659,Z3545,Z3545⟩⟩,⟨⟨Z774,(R (R Z4896 u12 12) u76 76),Z774,Z774⟩,⟨Z1600,(R Z5671 u127 127),Z1600,Z1600⟩,⟨(R u121 Z2538 121),Z7085,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4317,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5132 u84 84),Z1070,Z1070⟩,⟨Z1894,Z6718,Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z7333,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2163 110),Z6828,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3382,Z7527,Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4839 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1415 u12 12),Z5488,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u110 Z2330 110),Z6947,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3585,Z7735,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z854 65),Z4952,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5710,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2590 116),Z7128,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4477,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5167 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6744,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R Z7405 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,Z5365,Z1317,Z1317⟩,⟨(R u99 Z2220 99),(R Z6858 u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3441,Z7569,Z3441,Z3441⟩⟩,⟨⟨Z649,(R (R Z4857 u12 12) u76 76),Z649,Z649⟩,⟨(R (R Z1470 u30 30) u61 61),Z5540,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6992,Z2402,Z2402⟩,⟨Z3658,(R Z7782 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z908,Z5012,Z908,Z908⟩,⟨Z1729,(R Z5752 u127 127),Z1729,Z1729⟩,⟨(R u99 Z2651 99),Z7185,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4011 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5068 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1802 99),Z5796,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7261,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4719 u127 127),Z269,Z269⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z6785 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R (R Z7463 u80 80) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4805 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,(R Z5411 u127 127),Z1373,Z1373⟩,⟨Z2254,Z6895,Z2254,Z2254⟩,⟨Z3503,(R Z7618 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4881 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1568,(R Z5616 u127 127),Z1568,Z1568⟩,⟨Z2459,(R Z7063 u104 104),Z2459,Z2459⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R Z4148 u84 84),Z35,Z35⟩,⟨(R Z996 u52 52),(R Z5100 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5846 u127 127),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u120 Z2854 120),(R (R Z7302 u80 80) u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4747 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),(R Z5297 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2123 121),Z6807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩,⟨⟨Z505,(R (R Z4826 u12 12) u76 76),Z505,Z505⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R Z2290 u76 76),Z6926,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3563,(R Z7692 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1604 u127 127),Z5676,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z7092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4363,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5140 u84 84),Z1075,Z1075⟩,⟨Z1903,Z6725,Z1903,Z1903⟩,⟨(R u121 Z2956 121),(R Z7357 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R (R (R Z4764 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6835,Z2171,Z2171⟩,⟨Z3388,(R Z7541 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R Z4843 u12 12) u76 76),Z609,Z609⟩,⟨Z1421,(R Z5493 u127 127),Z1421,Z1421⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6961,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3606,Z7742,Z3606,Z3606⟩⟩,⟨⟨Z866,Z4957,Z866,Z866⟩,⟨(R u65 Z1692 65),(R Z5724 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4547,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5172 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1957,Z6751,Z1957,Z1957⟩,⟨(R u57 Z3034 57),(R Z7410 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4788 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5372 u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2225,Z6870,Z2225,Z2225⟩,⟨Z3447,Z7578,Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4861 u12 12) u76 76),Z653,Z653⟩,⟨Z1484,Z5544,Z1484,Z1484⟩,⟨Z2413,Z7003,Z2413,Z2413⟩,⟨Z3666,Z7805,Z3666,Z3666⟩⟩,⟨⟨(R Z912 u84 84),Z5021,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1740,(R Z5760 u127 127),Z1740,Z1740⟩,⟨(R u99 Z2658 99),Z7207,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4024 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z5073 u84 84),Z972,Z972⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5806 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2764,(R Z7267 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z287,(R (R Z4735 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5246 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z6792 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7479 u80 80) u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z476,(R (R Z4811 u12 12) u76 76),Z476,Z476⟩,⟨Z1378,Z5419,Z1378,Z1378⟩,⟨(R Z2266 u12 12),Z6900,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3517,Z7627,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4885 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R Z5637 u127 127),Z1579,Z1579⟩,⟨(R u64 Z2474 64),(R Z7070 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4183 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z5114 u84 84) u127 127),Z1046,Z1046⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5859 u127 127),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2864,Z7309,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R Z5306 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2131,(R Z6813 u104 104),Z2131,Z2131⟩,⟨Z3357,Z7511,Z3357,Z3357⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4830 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨(R Z2294 u76 76),(R Z6933 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3569,(R Z7707 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R Z4914 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1612,Z5683,Z1612,Z1612⟩,⟨Z2556,Z7098,Z2556,Z2556⟩,Z3776⟩⟩,⟨⟨⟨Z87,Z4427,Z87,Z87⟩,⟨Z1082,(R (R Z5147 u84 84) u127 127),Z1082,Z1082⟩,⟨Z1921,Z6732,Z1921,Z1921⟩,⟨(R u121 Z2963 121),(R Z7388 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4772 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z5346,Z1288,Z1288⟩,⟨(R u110 Z2180 110),(R Z6843 u104 104),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3415,Z7554,Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R (R Z4848 u12 12) u76 76) u127 127),Z625,Z625⟩,⟨(R (R Z1441 u76 76) u84 84),Z5511,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6967,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3613,(R Z7754 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z879,Z4964,Z879,Z879⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5736,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2640 116),Z7160,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z6764 u80 80),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R Z7415 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4792 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨(R u99 Z2233 99),Z6878,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3458,Z7591,Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4866 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5561,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2427,Z7012,Z2427,Z2427⟩,⟨Z3677,Z7816,Z3677,Z3677⟩⟩,⟨⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨Z1753,Z5770,Z1753,Z1753⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7221,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3976 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5058 u84 84),Z938,Z938⟩,⟨Z1761,Z5781,Z1761,Z1761⟩,⟨(R u116 Z2706 116),Z7248,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5198,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7440 u80 80),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1362,Z5392,Z1362,Z1362⟩,⟨Z2243,Z6887,Z2243,Z2243⟩,⟨Z3473,Z7597,Z3473,Z3473⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4871 u12 12) u76 76),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R Z2448 u127 127),Z7049,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R Z5081 u84 84),Z981,Z981⟩,⟨Z1829,Z5823,Z1829,Z1829⟩,⟨(R Z2771 u125 125),(R Z7284 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,(R (R Z4740 u12 12) u76 76),Z295,Z295⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4816 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨Z2273,Z6918,Z2273,Z2273⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4892 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R Z5652 u127 127),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z7078 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4264,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R Z5128 u84 84),Z1056,Z1056⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7324,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z5316,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6820,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,Z7523,Z3376,Z3376⟩⟩,⟨⟨Z538,(R (R Z4836 u12 12) u76 76),Z538,Z538⟩,⟨Z1407,(R Z5480 u127 127),Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6941 u80 80) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z7724 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z4936 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5697 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7118,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨Z157,Z4464,Z157,Z157⟩,⟨Z1105,(R Z5160 u84 84),Z1105,Z1105⟩,⟨Z1928,Z6738,Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R Z7401 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4778 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5355,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2216,(R Z6851 u104 104),Z2216,Z2216⟩,⟨Z3427,Z7565,Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z4853 u12 12) u76 76),Z644,Z644⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6983,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3637,(R Z7771 u104 104),Z3637,Z3637⟩⟩,⟨⟨Z897,Z5008,Z897,Z897⟩,⟨Z1723,(R Z5746 u127 127),Z1723,Z1723⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7175,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5065 u84 84),Z958,Z958⟩,⟨(R u99 Z1793 99),Z5790,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2735,Z7253,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u71 Z1161 71),Z5203,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z6782 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7448 u80 80) u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4802 u12 12) u76 76),Z440,Z440⟩,⟨Z1369,Z5401,Z1369,Z1369⟩,⟨Z2248,Z6891,Z2248,Z2248⟩,⟨Z3498,Z7606,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4877 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5607 u127 127),Z1560,Z1560⟩,⟨(R Z2452 u127 127),Z7058,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u52 52),(R Z5089 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5841,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R Z2849 u56 56),(R Z7297 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4744 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u56 56),Z5287,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),Z6803,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨Z491,(R (R Z4821 u12 12) u76 76),Z491,Z491⟩,⟨Z1390,(R Z5442 u127 127),Z1390,Z1390⟩,⟨Z2282,Z6922,Z2282,Z2282⟩,⟨Z3546,Z7663,Z3546,Z3546⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1601 u127 127),Z5673,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2541 121),Z7086,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z5136 u84 84),Z1072,Z1072⟩,⟨Z1895,Z6719,Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z7340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6829,Z2166,Z2166⟩,⟨Z3384,Z7530,Z3384,Z3384⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4840 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1417 u12 12),Z5489,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2334,Z6950,Z2334,Z2334⟩,⟨Z3589,(R Z7736 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),Z4953,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨Z2596,Z7129,Z2596,Z2596⟩,Z3792⟩⟩,⟨⟨⟨Z164,Z4480,Z164,Z164⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5168 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6745,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R (R Z7406 u80 80) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4784 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨Z2222,Z6859,Z2222,Z2222⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩,⟨⟨Z650,(R (R (R Z4858 u12 12) u76 76) u127 127),Z650,Z650⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5541 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z6993,Z2404,Z2404⟩,⟨Z3661,(R Z7787 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z909,Z5013,Z909,Z909⟩,⟨Z1734,Z5754,Z1734,Z1734⟩,⟨Z2652,(R Z7189 u80 80),Z2652,Z2652⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4019 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5069 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1805 99),Z5800,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2757,Z7262,Z2757,Z2757⟩⟩,⟨⟨Z270,(R Z4732 u127 127),Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z5234 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z6787 u80 80),Z2041,Z2041⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7464 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4806 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1374,(R Z5414 u127 127),Z1374,Z1374⟩,⟨Z2256,(R Z6896 u104 104),Z2256,Z2256⟩,⟨Z3505,Z7619,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,Z5630,Z1569,Z1569⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5101 u84 84) u127 127),Z1023,Z1023⟩,⟨(R u99 Z1848 99),Z5848,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2855 120),(R Z7303 u80 80),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4749 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,Z5299,Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z6808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z7504,Z3352,Z3352⟩⟩,⟨⟨Z512,(R (R Z4827 u12 12) u76 76),Z512,Z512⟩,⟨Z1394,Z5448,Z1394,Z1394⟩,⟨(R Z2291 u76 76),(R Z6927 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3564,Z7693,Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z4906 u84 84),Z811,Z811⟩,⟨(R Z1605 u127 127),Z5678,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),Z7094,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨Z1914,(R Z6726 u104 104),Z1914,Z1914⟩,⟨(R u121 Z2957 121),Z7366,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5327,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2173 110),Z6839,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3390,Z7542,Z3390,Z3390⟩⟩,⟨⟨Z615,(R (R Z4844 u12 12) u76 76),Z615,Z615⟩,⟨Z1424,(R Z5498 u127 127),Z1424,Z1424⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6963,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3609,(R Z7743 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z875,Z4960,Z875,Z875⟩,⟨(R u65 Z1694 65),Z5727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7147 u104 104),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3806⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4552 u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1129,(R Z5173 u84 84),Z1129,Z1129⟩,⟨(R u110 Z1959 110),Z6752,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z3046 121),(R Z7411 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4789 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),Z5373,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u99 Z2226 99),Z6871,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3449,Z7584,Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4862 u12 12) u76 76),Z654,Z654⟩,⟨Z1485,Z5546,Z1485,Z1485⟩,⟨Z2417,(R Z7004 u104 104),Z2417,Z2417⟩,⟨Z3670,(R Z7808 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z913 u84 84),Z5034,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨(R u99 Z2659 99),Z7212,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4031 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5075 u84 84),Z973,Z973⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5810 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7268,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4736 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1175 71),Z5249,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6793,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7480 u80 80) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z483,(R (R (R Z4812 u12 12) u76 76) u127 127),Z483,Z483⟩,⟨Z1379,Z5421,Z1379,Z1379⟩,⟨(R Z2268 u12 12),Z6901,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3519,Z7629,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z5642 u127 127),Z1580,Z1580⟩,⟨(R u110 Z2481 110),(R Z7072 u80 80),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4187 u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5120 u84 84),Z1049,Z1049⟩,⟨(R u116 Z1858 116),(R Z5862 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2877 u127 127),Z7312,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5309 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6814,Z2136,Z2136⟩,⟨Z3359,Z7512,Z3359,Z3359⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4831 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1399,(R Z5463 u127 127),Z1399,Z1399⟩,⟨Z2295,(R Z6934 u80 80),Z2295,Z2295⟩,⟨Z3570,Z7708,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5687,Z1614,Z1614⟩,⟨Z2560,(R Z7102 u104 104),Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4431,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5150 u84 84),Z1088,Z1088⟩,⟨Z1922,(R Z6733 u80 80),Z1922,Z1922⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7392,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4773 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1290,Z5347,Z1290,Z1290⟩,⟨(R Z2186 u122 122),Z6844,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3417,(R Z7557 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z628,(R (R Z4849 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1442 u84 84),Z5514,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6973,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3620,Z7756,Z3620,Z3620⟩⟩,⟨⟨Z882,(R Z4965 u127 127),Z882,Z882⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5737 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7163 u104 104),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5189 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7417 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4793 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,Z5382,Z1346,Z1346⟩,⟨Z2234,Z6880,Z2234,Z2234⟩,⟨Z3469,(R Z7592 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5571 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2428,Z7015,Z2428,Z2428⟩,⟨Z3689,(R Z7834 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z922,Z5049,Z922,Z922⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7222 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨Z1762,(R Z5782 u127 127),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7249,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4687,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5199,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6779 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3105 116),(R Z7444 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4799 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z5395,Z1363,Z1363⟩,⟨Z2244,Z6888,Z2244,Z2244⟩,⟨Z3475,Z7599,Z3475,Z3475⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4874 u12 12) u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1554,Z5596,Z1554,Z1554⟩,⟨Z2449,Z7054,Z2449,Z2449⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5083 u84 84),Z982,Z982⟩,⟨Z1831,Z5826,Z1831,Z1831⟩,⟨Z2825,(R Z7293 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z296,(R (R Z4741 u12 12) u76 76),Z296,Z296⟩,⟨Z1203,Z5273,Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z6800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7493,Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4817 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1387,Z5436,Z1387,Z1387⟩,⟨Z2274,Z6919,Z2274,Z2274⟩,⟨Z3533,Z7654,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,(R Z5662 u127 127),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z7082,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R Z5129 u84 84),Z1058,Z1058⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z7326,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,Z7525,Z3378,Z3378⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1409,Z5481,Z1409,Z1409⟩,⟨(R u110 Z2323 110),(R Z6942 u80 80),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3581,Z7729,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z851 65),Z4937,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5704 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7124,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨Z160,(R Z4467 u127 127),Z160,Z160⟩,⟨Z1108,(R (R Z5164 u84 84) u127 127),Z1108,Z1108⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7402 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4779 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5362 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u99 Z2217 99),Z6852,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R Z4854 u12 12) u76 76),Z646,Z646⟩,⟨Z1461,Z5534,Z1461,Z1461⟩,⟨(R u110 Z2396 110),Z6984,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3641,Z7772,Z3641,Z3641⟩⟩,⟨⟨Z899,Z5010,Z899,Z899⟩,⟨Z1724,Z5748,Z1724,Z1724⟩,⟨(R u116 Z2648 116),Z7176,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3997 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5066 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1796 99),Z5794,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7256,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4715,Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5207 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6783 u80 80),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z3219 64),(R Z7449 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z459,(R (R Z4803 u12 12) u76 76),Z459,Z459⟩,⟨Z1370,(R Z5402 u127 127),Z1370,Z1370⟩,⟨Z2250,Z6892,Z2250,Z2250⟩,⟨Z3500,(R Z7607 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4878 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z5610,Z1564,Z1564⟩,⟨(R Z2453 u127 127),Z7059,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z994 u52 52),(R Z5091 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5842 u127 127),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R Z2850 u56 56),(R Z7298 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4745 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z5292,Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z7501,Z3339,Z3339⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4824 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨Z2285,Z6923,Z2285,Z2285⟩,⟨Z3547,Z7688,Z3547,Z3547⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4899 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1602 u127 127),Z5674,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),Z7087,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5137 u84 84) u127 127),Z1073,Z1073⟩,⟨Z1897,Z6721,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7353,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5322,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2167 110),Z6831,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3385,Z7535,Z3385,Z3385⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4841 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1418 u12 12),Z5490,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2336,Z6955,Z2336,Z2336⟩,⟨Z3591,Z7737,Z3591,Z3591⟩⟩,⟨⟨Z859,Z4954,Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5716 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),(R Z7132 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3801⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4485,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5170 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6748,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z7407 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4786 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨(R u99 Z2223 99),Z6862,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3445,(R Z7573 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z651,(R (R Z4859 u12 12) u76 76),Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),Z5542,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z6995,Z2407,Z2407⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩,⟨⟨Z910,Z5019,Z910,Z910⟩,⟨Z1735,Z5756,Z1735,Z1735⟩,⟨(R u99 Z2655 99),(R Z7193 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4021 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R Z5071 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1808 99),(R Z5801 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2758,Z7264,Z2758,Z2758⟩⟩,⟨⟨Z271,(R (R (R Z4733 u12 12) u76 76) u84 84),Z271,Z271⟩,⟨(R u71 Z1171 71),Z5240,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R (R Z6788 u80 80) u104 104),Z2052,Z2052⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7467 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4807 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1375,(R Z5417 u127 127),Z1375,Z1375⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,⟨Z3509,(R Z7623 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4883 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,Z5632,Z1574,Z1574⟩,⟨Z2463,(R Z7068 u80 80),Z2463,Z2463⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5102 u84 84),Z1032,Z1032⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5849 u127 127),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u120 Z2857 120),Z7307,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R Z5302 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2126 121),Z6810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4828 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1395,(R Z5453 u127 127),Z1395,Z1395⟩,⟨(R Z2292 u76 76),Z6928,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z4908 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,(R Z5679 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z7096,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4419 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5144 u84 84),Z1077,Z1077⟩,⟨Z1919,Z6727,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z7367,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2175 110),Z6840,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3412,Z7543,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z4845 u12 12) u76 76),Z620,Z620⟩,⟨Z1427,(R Z5502 u127 127),Z1427,Z1427⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6965,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3610,Z7744,Z3610,Z3610⟩⟩,⟨⟨Z876,Z4961,Z876,Z876⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z7148,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3808⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4583,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1968 110),Z6754,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z3047 121),(R Z7412 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4790 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5374,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u99 Z2230 99),(R Z6874 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3452,Z7588,Z3452,Z3452⟩⟩,⟨⟨Z657,(R (R Z4863 u12 12) u76 76),Z657,Z657⟩,⟨Z1487,(R Z5550 u127 127),Z1487,Z1487⟩,⟨Z2423,Z7005,Z2423,Z2423⟩,⟨Z3674,(R Z7811 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R Z914 u84 84),Z5040,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1751,(R Z5767 u127 127),Z1751,Z1751⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7215,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z975,(R Z5077 u84 84),Z975,Z975⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5817,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7278 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4737 u12 12) u76 76),Z289,Z289⟩,⟨Z1182,Z5258,Z1182,Z1182⟩,⟨(R Z2056 u56 56),Z6794,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7483 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z484,(R (R Z4813 u12 12) u76 76),Z484,Z484⟩,⟨Z1381,Z5424,Z1381,Z1381⟩,⟨Z2269,Z6909,Z2269,Z2269⟩,⟨Z3522,Z7634,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R Z5646 u127 127),Z1581,Z1581⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7073 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4188 u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R Z5125 u84 84),Z1051,Z1051⟩,⟨Z1859,(R Z5865 u127 127),Z1859,Z1859⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7317,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨Z2140,Z6817,Z2140,Z2140⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨Z519,(R (R Z4832 u12 12) u76 76),Z519,Z519⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨Z2310,(R Z6936 u80 80),Z2310,Z2310⟩,⟨Z3572,(R Z7718 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4920 u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1623,Z5689,Z1623,Z1623⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7103,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5151 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z6734,Z1923,Z1923⟩,⟨Z3018,(R Z7398 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4774 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1291,Z5350,Z1291,Z1291⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,⟨Z3422,(R Z7558 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z631,(R (R Z4850 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1444 u76 76) u84 84),Z5515,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6974,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3632,Z7758,Z3632,Z3632⟩⟩,⟨⟨Z885,(R Z4978 u127 127),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5739,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),Z7167,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6767,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),(R (R Z7418 u80 80) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4794 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,Z5385,Z1347,Z1347⟩,⟨(R u99 Z2235 99),Z6884,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3470,Z7593,Z3470,Z3470⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4868 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5576 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2432,Z7023,Z2432,Z2432⟩,⟨Z3690,(R Z7843 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z924,Z5052,Z924,Z924⟩,⟨Z1758,(R Z5773 u127 127),Z1758,Z1758⟩,⟨(R u116 Z2700 116),Z7223,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5061 u84 84),Z942,Z942⟩,⟨Z1763,(R Z5785 u127 127),Z1763,Z1763⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7251,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5200,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6780 u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u116 Z3106 116),(R Z7445 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4800 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1366,(R Z5396 u127 127),Z1366,Z1366⟩,⟨Z2245,Z6889,Z2245,Z2245⟩,⟨Z3491,Z7601,Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R (R Z4875 u12 12) u76 76) u127 127),Z705,Z705⟩,⟨Z1557,(R Z5597 u127 127),Z1557,Z1557⟩,⟨(R Z2450 u127 127),Z7055,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R (R Z5087 u84 84) u127 127),Z984,Z984⟩,⟨Z1833,(R Z5827 u127 127),Z1833,Z1833⟩,⟨Z2836,(R Z7294 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z297,(R (R Z4742 u12 12) u76 76),Z297,Z297⟩,⟨(R Z1205 u56 56),(R Z5276 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2112 121),(R Z6801 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,(R Z7496 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4819 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨Z2276,Z6920,Z2276,Z2276⟩,⟨Z3534,Z7656,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4894 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,Z5665,Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z7084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4311 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R Z5131 u84 84),Z1067,Z1067⟩,⟨Z1893,(R Z6716 u80 80),Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z7327 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),Z5318,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6825,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7526 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4838 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1412,Z5486,Z1412,Z1412⟩,⟨(R u110 Z2325 110),Z6946,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3583,Z7733,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z853 65),(R Z4951 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5707 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2589 116),Z7125,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4469,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R Z5165 u84 84),Z1114,Z1114⟩,⟨Z1937,Z6740,Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z7403 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4782 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1316,Z5363,Z1316,Z1316⟩,⟨Z2219,Z6857,Z2219,Z2219⟩,⟨Z3430,Z7568,Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R Z4855 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),Z5537,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6988,Z2401,Z2401⟩,⟨Z3656,Z7775,Z3656,Z3656⟩⟩,⟨⟨Z907,(R Z5011 u127 127),Z907,Z907⟩,⟨Z1726,(R Z5749 u127 127),Z1726,Z1726⟩,⟨(R u116 (R u99 Z2649 99) 116),Z7179,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4004 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5067 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1799 99),(R Z5795 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7259,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6784 u80 80),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z3220 64),(R Z7457 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4804 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1372,(R Z5407 u127 127),Z1372,Z1372⟩,⟨Z2253,Z6893,Z2253,Z2253⟩,⟨Z3501,Z7608,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4879 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z5615,Z1566,Z1566⟩,⟨Z2454,Z7060,Z2454,Z2454⟩,Z3713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4131 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z995 u52 52),(R Z5095 u84 84),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u99 Z1846 99),Z5845,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u120 Z2852 120),(R Z7299 u80 80),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4746 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5296,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),Z6806,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,Z7502,Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R (R Z4825 u12 12) u76 76) u127 127),Z493,Z493⟩,⟨Z1392,Z5445,Z1392,Z1392⟩,⟨Z2289,Z6924,Z2289,Z2289⟩,⟨Z3550,Z7689,Z3550,Z3550⟩⟩,⟨⟨Z782,(R (R (R Z4900 u12 12) u76 76) u127 127),Z782,Z782⟩,⟨(R Z1603 u127 127),Z5675,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2544 121),Z7091,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5138 u84 84),Z1074,Z1074⟩,⟨Z1900,Z6723,Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z7354,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2169 110),(R Z6834 u104 104),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3386,Z7540,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z4842 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1419 u12 12),Z5492,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2347 u125 125),Z6959,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3595,Z7738,Z3595,Z3595⟩⟩,⟨⟨Z864,Z4955,Z864,Z864⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5720,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7141,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4487,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5171 u84 84) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u110 Z1955 110),(R Z6749 u80 80),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3033 57),(R Z7408 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4787 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1336 u94 94) u122 122),Z5371,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u99 Z2224 99),(R Z6869 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3446,Z7577,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4860 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1473 u61 61),Z5543,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2411,(R Z6996 u104 104),Z2411,Z2411⟩,⟨Z3665,Z7804,Z3665,Z3665⟩⟩,⟨⟨(R Z911 u84 84),(R Z5020 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1738,Z5759,Z1738,Z1738⟩,⟨(R u99 Z2656 99),Z7203,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4023 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5072 u84 84) u127 127),Z971,Z971⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5802,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2761,Z7266,Z2761,Z2761⟩⟩,⟨⟨Z285,(R (R Z4734 u12 12) u76 76),Z285,Z285⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z6789 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7474 u80 80) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z472,(R (R Z4808 u12 12) u76 76),Z472,Z472⟩,⟨Z1376,Z5418,Z1376,Z1376⟩,⟨(R Z2264 u12 12),Z6898,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3512,(R Z7624 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,Z5636,Z1578,Z1578⟩,⟨Z2472,(R Z7069 u80 80),Z2472,Z2472⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4176 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5113 u84 84),Z1044,Z1044⟩,⟨(R u99 Z1853 99),(R Z5852 u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2863,Z7308,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),Z5303,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),Z6812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7509,Z3355,Z3355⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4829 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1396,Z5455,Z1396,Z1396⟩,⟨(R Z2293 u76 76),(R Z6932 u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3568,Z7706,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z4910 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1611,Z5680,Z1611,Z1611⟩,⟨(R u121 Z2551 121),Z7097,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4420 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5146 u84 84),Z1079,Z1079⟩,⟨Z1920,Z6731,Z1920,Z1920⟩,⟨(R u121 Z2962 121),Z7373,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4768 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1282,(R Z5339 u127 127),Z1282,Z1282⟩,⟨Z2177,Z6842,Z2177,Z2177⟩,⟨Z3413,Z7545,Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R Z4847 u12 12) u76 76),Z621,Z621⟩,⟨Z1433,(R Z5508 u127 127),Z1433,Z1433⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6966 u104 104),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3611,Z7745,Z3611,Z3611⟩⟩,⟨⟨Z877,Z4962,Z877,Z877⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5732,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7158 u104 104),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4628,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6760,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7413 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4791 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5377,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u99 Z2232 99),(R Z6875 u104 104),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩,⟨⟨Z663,(R (R Z4864 u12 12) u76 76),Z663,Z663⟩,⟨Z1490,Z5551,Z1490,Z1490⟩,⟨Z2426,Z7010,Z2426,Z2426⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩,⟨⟨(R Z916 u84 84),(R Z5041 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨(R u116 Z2694 116),Z7217,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z5079 u84 84),Z976,Z976⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5821,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7280,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z290,(R (R Z4738 u12 12) u76 76),Z290,Z290⟩,⟨Z1184,Z5264,Z1184,Z1184⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨Z3317,Z7489,Z3317,Z3317⟩⟩,⟨⟨Z485,(R (R Z4814 u12 12) u76 76),Z485,Z485⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨Z2270,Z6911,Z2270,Z2270⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4889 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z5648,Z1582,Z1582⟩,⟨Z2507,(R Z7074 u80 80),Z2507,Z2507⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5126 u84 84) u127 127),Z1053,Z1053⟩,⟨(R u116 Z1860 116),(R Z5868 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7320,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),Z5314,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,⟨Z3373,Z7518,Z3373,Z3373⟩⟩,⟨⟨Z532,(R (R Z4833 u12 12) u76 76),Z532,Z532⟩,⟨Z1403,(R Z5472 u127 127),Z1403,Z1403⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6937 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,Z7719,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,Z5691,Z1637,Z1637⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7104,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5156 u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,Z6735,Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R Z7399 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4776 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5351 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z6847,Z2196,Z2196⟩,⟨Z3424,Z7561,Z3424,Z3424⟩⟩,⟨⟨Z635,(R (R Z4851 u12 12) u76 76),Z635,Z635⟩,⟨(R (R Z1445 u76 76) u84 84),Z5519,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6977 u104 104),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3633,(R Z7759 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z889,Z4989,Z889,Z889⟩,⟨(R u65 Z1704 65),(R Z5742 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z7173 u80 80),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4660,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5195,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),(R Z7419 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4795 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R Z5389 u127 127),Z1349,Z1349⟩,⟨Z2238,Z6885,Z2238,Z2238⟩,⟨Z3471,Z7594,Z3471,Z3471⟩⟩,⟨⟨Z683,(R (R Z4869 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5586 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2434,Z7031,Z2434,Z2434⟩,Z3691⟩,⟨⟨Z926,(R Z5056 u127 127),Z926,Z926⟩,⟨Z1759,Z5775,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7226,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31860 ok31860)
