import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s24269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353654730852) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 1008923970718318656) (lf 15235080355) (lf 15235080355)) (node (lf 7047028745) (lf 8781478931584518651940) (lf 7047028745) (lf 7047028745)) (lf 811091)) (node (node (lf 900799099506311300) (lf 963869282075574312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 9150566962934502342742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8043744303020015894674) (lf 3326223)) (node (node (lf 1812111379) (lf 8265060173910305767468) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 6125057697579801018376) (lf 12550824083) (lf 12550824083)) (lf 123710025195735) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 1080963973643763766) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 6789149493632830849036) (lf 104466155454634) (lf 104466155454634)) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 1138823) (lf 1080949679992406044) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 1117018059967332416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8043708269824413548682) (lf 7010591501604692099110) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575)) (node (node (lf 81000834017446539126980612) (lf 102263037575208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8855464099248444571744) (lf 95119232770189) (lf 95119232770189)) (lf 14967038163) (lf 3178785)) (node (node (lf 10182981046450943836164) (lf 918833285130879028) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8781397851398063046664) (lf 30239992635415) (lf 30239992635415)) (lf 7181475939) (lf 3293521)) (node (node (lf 86321998758028) (lf 1008906380545622070) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819316918) (lf 8191183112428646236180) (lf 12819316918) (lf 12819316918)) (lf 1925227) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 8855256896282189807644) (lf 1409392645) (lf 1409392645)) (node (lf 100066766635142) (lf 963880279876485192) (lf 100066766635142) (lf 100066766635142)) (node (lf 647243) (lf 8560118005998136262698) (lf 647243) (lf 647243)) (lf 1040449)) (node (node (lf 647215) (lf 1008918473160097832) (lf 647215) (lf 647215)) (node (lf 26941189365801) (lf 5460866824533992112136) (lf 26941189365801) (lf 26941189365801)) (lf 1843413) (lf 3440941)) (node (node (lf 84023517546408279781031942) (lf 8412670159695316156468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 7231979435594699227144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 128108474425541) (lf 3318163)) (node (node (lf 14966595743) (lf 954865384040333370) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 882787995034877974) (lf 15235375299) (lf 15235375299)) (lf 1974477) (lf 109955995140107))) (node (node (node (lf 73735) (lf 954848891365916700) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 1026932873683042380) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096333) (lf 1071957873766481976) (lf 7584096333) (lf 7584096333)) (lf 3178761)) (node (node (lf 139277) (lf 810742495222071340) (lf 139277) (lf 139277)) (node (lf 131953275011216) (lf 7010438362724686807048) (lf 131953275011216) (lf 131953275011216)) (lf 120410684874907) (lf 3359035)) (node (node (lf 1515669) (lf 1080962875072053300) (lf 1515669) (lf 1515669)) (node (lf 11511056563710617616424) (lf 6789068428839538032652) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 135805726957799) (lf 3457387)) (node (node (lf 10805813393) (lf 954875276826345536) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 7231952427191074488352) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063) (lf 1035937874786959432)))) (node (node (node (node (lf 548871) (lf 126453166358630) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 117656200593472) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 8781532974780047196196) (lf 128106595131529) (lf 128106595131529)) (lf 2023651)) (node (node (lf 352267) (lf 1080962874132037672) (lf 352267) (lf 352267)) (node (lf 1053944578863022218) (lf 1008923972731666518) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1531270608053633044) (lf 3211543)) (node (node (lf 10403094675) (lf 8855446056262632734764) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 7010501413119470108680) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8265145767599913156766) (lf 3244363)) (node (node (lf 18143888236557) (lf 900819989488533558) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 6789194529629104635916) (lf 855786745484361882) (lf 855786745484361882)) (lf 108807456308923179341512744) (lf 136348770959367))) (node (node (node (lf 1204363) (lf 7822194192156302082076) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049348) (lf 126452293746752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634058124478159274122) (lf 8191183122324250886182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 125351036977192) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1053965466563592288) (lf 792728653582860428) (lf 792728653582860428)) (lf 135804653068439) (lf 3326241)) (node (node (lf 14295474325) (lf 1008905279020466228) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 7453250292487068925960) (lf 101717107957927) (lf 101717107957927)) (lf 15504023779) (lf 3473749)) (node (node (lf 2214846487) (lf 9150639002936354357302) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228145) (lf 8191048005539336503318) (lf 35738356228145) (lf 35738356228145)) (lf 1630363545429098538) (lf 981884783653765174))) (node (node (node (lf 4630814725) (lf 900805692213428252) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1026930674659786824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 7231952435987167510576) (lf 5302214727) (lf 5302214727)) (lf 925793)) (node (node (lf 1302673) (lf 1026938369496236072) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 6272523563778688778248) (lf 35737416605737) (lf 35737416605737)) (lf 16711950537) (lf 3211569)) (node (node (lf 100615985488019) (lf 8265105214304626065460) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 8781505937789120135176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1044961022799544484) (lf 3391845)) (node (node (lf 12819095703) (lf 1035930177333149754) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 6272640667264605274138) (lf 55531042054213) (lf 55531042054213)) (lf 1679533) (lf 123151745286155))) (node (node (node (lf 1122439) (lf 8855446047466539712540) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 1117004866230616140) (lf 57727112224777) (lf 57727112224777)) (lf 12396716473472877428752) (lf 3293449)) (node (node (lf 3288604689) (lf 6863008545114027376684) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8191029983444245594120) (lf 3959857203) (lf 3959857203)) (lf 120410617757850) (lf 3309887)) (node (node (lf 1515657) (lf 7896044233139708969014) (lf 1515657) (lf 1515657)) (node (lf 16711622839) (lf 7453151215494289850380) (lf 16711622839) (lf 16711622839)) (lf 135805726941351) (lf 3309935)) (node (node (lf 1008894837821505680) (lf 1053954470104891456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 6494001601647080685604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131957436268750) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 136347898544139) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 119855223881792) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 7010528451209908797478) (lf 58829979623499) (lf 58829979623499)) (lf 1859763)) (node (node (lf 1400971) (lf 954863182198259752) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1008926171754922074) (lf 24741897609229) (lf 24741897609229)) (lf 1761367) (lf 3326231)) (node (node (lf 12013723795) (lf 1116987274044571692) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918100) (lf 6494001586253917896712) (lf 101167217918100) (lf 101167217918100)) (lf 1004422578034032798) (lf 3375437)) (node (node (lf 1279039888305586188) (lf 954863185017077814) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 8781532961585907662860) (lf 69823350956087) (lf 69823350956087)) (lf 136904835915977) (lf 102263909990440))) (node (node (node (lf 1597587) (lf 8412526031313100505116) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 1117024657037197376) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 7453340380972290916390) (lf 42336231399437) (lf 42336231399437)) (lf 16712130793)) (node (node (lf 7527046286980976582794) (lf 8456241192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 9150639028225121796196) (lf 7449485359) (lf 7449485359)) (lf 15101255881) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 98964502741044) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 8560081958509419560968) (lf 135802102669479) (lf 135802102669479)) (lf 1876069) (lf 3408215)) (node (node (lf 4228112411) (lf 954865381221597242) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 7010510428015306260502) (lf 1597507) (lf 1597507)) (lf 131407411765419) (lf 100064887291958))) (node (node (node (lf 13221568645) (lf 1026906483658850332) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 1080973870188331080) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 8560145035292481929272) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 1302663) (lf 1035951066443415592) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 8190984947447971807240) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1117015867253227720) (lf 3326257)) (node (node (lf 10805764233) (lf 8486511179185817124916) (lf 10805764233) (lf 10805764233)) (node (lf 66524279136309) (lf 8191264170624869285896) (lf 66524279136309) (lf 66524279136309)) (lf 61029942616103) (lf 3539301)) (node (node (lf 53330676293663) (lf 963880277192015936) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571876035) (lf 7453232287984164061210) (lf 125907571876035) (lf 125907571876035)) (lf 69826572574827) (lf 136347495432203))) (node (node (node (lf 9740061023700435124228) (lf 8855473069064303984668) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 981901275455766612) (lf 57728185999369) (lf 57728185999369)) (lf 6107603027) (lf 3244301)) (node (node (lf 10805715085) (lf 837764097147093036) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 6272586614173472079880) (lf 12282405043) (lf 12282405043)) (lf 69825498701915) (lf 3195205)) (node (node (lf 50031738740763) (lf 900819985864589366) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 7231799293808627335180) (lf 34638576115755) (lf 34638576115755)) (lf 1108016365787996326) (lf 3391859)) (node (node (lf 6644080675) (lf 981901273039798336) (lf 6644080675) (lf 6644080675)) (node (lf 57729259987013) (lf 7231889378995314442276) (lf 57729259987013) (lf 57729259987013)) (lf 7584211049) (lf 117657073336406)))) (node (node (node (node (lf 1138821) (lf 819740897712603164) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 1080987063388209216) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 8781415882289246978086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523800679)) (node (node (lf 42333143932933) (lf 1035927976698888232) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351106279510409228) (lf 1053962168028708954) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232641372183) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 8486322028001467220020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 747672309632122888) (lf 1499191) (lf 1499191)) (lf 794657) (lf 3178833)) (node (node (lf 88521223348365) (lf 981884782781349942) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251527134608856891422) (lf 6789122476433113088020) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1080992019110461640) (lf 125353654517800))) (node (node (node (lf 872488965) (lf 7896026204447548293148) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 918844283602698312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980237) (lf 1044926379994955814) (lf 13758980237) (lf 13758980237)) (lf 69826438225983)) (node (node (lf 253963) (lf 1035937872303685672) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1117019159881777254) (lf 4228243495) (lf 4228243495)) (lf 1761481) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 7822338320538517733428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 7453313342881852227592) (lf 105015642742935) (lf 105015642742935)) (lf 1603338648727339044) (lf 3162463)) (node (node (lf 6375858207) (lf 1035930175722225722) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8191183113528157863958) (lf 13624713411) (lf 13624713411)) (lf 1925349) (lf 1026922978950807610))) (node (node (node (lf 11074183301) (lf 85770363207708) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 8412724216084984234060) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040845519) (lf 8560172056890246201400) (lf 16040845519) (lf 16040845519)) (lf 3252619)) (node (node (lf 1187857) (lf 125352782102568) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 8191020976244990836744) (lf 132503030833297) (lf 132503030833297)) (lf 1558297154224275482) (lf 3522869)) (node (node (lf 1515671) (lf 1026919679543509044) (lf 1515671) (lf 1515671)) (node (lf 35737953542185) (lf 6051198665889813790732) (lf 35737953542185) (lf 35737953542185)) (lf 108203214782563847118798886) (lf 3178857)) (node (node (lf 87046201075363972919820304) (lf 1053952271081603136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 828746998529589274) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324327) (lf 9329164352))) (node (node (node (lf 9740205152083120300038) (lf 94562295316520) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 58827831861283) (lf 1035944470984310868) (lf 58827831861283) (lf 58827831861283)) (lf 14698602707) (lf 3211535)) (node (node (lf 11879587985) (lf 1026915279751872556) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 693629114103578632) (lf 12550856883) (lf 12550856883)) (lf 69825364451415) (lf 3211591)) (node (node (lf 120407060603027) (lf 981884780365217846) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 6789122472035066576908) (lf 105015911276715) (lf 105015911276715)) (lf 57731273498697) (lf 3375481)) (node (node (lf 12013838499) (lf 1053958868151468096) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 7010591500505180471332) (lf 57729259986953) (lf 57729259986953)) (lf 16175194345) (lf 123154363039840))))) (node (node (node (node (node (lf 155653) (lf 1053968765970890854) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1035945568885194816) (lf 12013887651) (lf 12013887651)) (node (lf 12101532526851584983048) (lf 882795691616272420) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 811059)) (node (node (lf 1138699) (lf 1008905279020367912) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 981902374967394390) (lf 837764100167843978) (lf 837764100167843978)) (lf 1744981) (lf 3195157)) (node (node (lf 3422724115) (lf 8855355984270085161004) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 6272631650169745866760) (lf 1482805) (lf 1482805)) (lf 123710025195727) (lf 3457353)) (node (node (lf 8043618172539877081226) (lf 1116992771199598646) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 7231871351402665394188) (lf 104466155454618) (lf 104466155454618)) (lf 62129454227497) (lf 3416479))) (node (node (node (lf 1204359) (lf 85770363011100) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 125352782102592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 7231952430489609371686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130791)) (node (node (lf 81000834017453136398098442) (lf 109955995140136) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 1026943868799320160) (lf 97318390243469) (lf 97318390243469)) (lf 14430134423) (lf 3211553)) (node (node (lf 12147925139) (lf 954862082686713908) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 7010528434717234380808) (lf 34638307581975) (lf 34638307581975)) (lf 7181492323) (lf 3342673)) (node (node (lf 87971467526284) (lf 8486529194683838267446) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819316894) (lf 8560117993903508357140) (lf 12819316894) (lf 12819316894)) (lf 61030076604459) (lf 98965375156276))) (node (node (node (lf 2483134469) (lf 819740902544556060) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 981894678385999944) (lf 126455045701766) (lf 126455045701766)) (node (lf 647239) (lf 8781532978078582079530) (lf 647239) (lf 647239)) (lf 991345)) (node (node (lf 81605370723245044590002182) (lf 1008922871206674472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 5534653800828964536328) (lf 35737416622121) (lf 35737416622121)) (lf 16711852233) (lf 3457325)) (node (node (lf 12282159251) (lf 8634031088580233429044) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 855758700689211400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 125909316706469) (lf 3342687)) (node (node (lf 10671579287) (lf 963872583295090746) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1044917583901933590) (lf 1613893) (lf 1613893)) (lf 1974445) (lf 119856096297024))) (node (node (node (lf 188423) (lf 8855401011470265925660) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 8855473095452583051340) (lf 57727649128485) (lf 57727649128485)) (node (lf 7584096329) (lf 8781695115361749106744) (lf 7584096329) (lf 7584096329)) (lf 3211529)) (node (node (lf 2214731785) (lf 7822230229749414133804) (lf 2214731785) (lf 2214731785)) (node (lf 16107577488) (lf 7231799291609604079624) (lf 16107577488) (lf 16107577488)) (lf 122060489244874) (lf 3440955)) (node (node (lf 12416458889) (lf 1116991672091082804) (lf 12416458889) (lf 12416458889)) (node (lf 11511308769138242404392) (lf 7010429357724455305228) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 131407277777063) (lf 3162479)) (node (node (lf 15100813469) (lf 981896874993221696) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 828750297064472608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411994831) (lf 1080973871060746312)))) (node (node (node (node (lf 155659) (lf 1117021359777448042) (lf 155659) (lf 155659)) (node (lf 55528088969251) (lf 1008926169741606976) (lf 55528088969251) (lf 55528088969251)) (node (lf 15638012041) (lf 8191264186018032074788) (lf 15638012041) (lf 15638012041)) (lf 2023635)) (node (node (lf 614411) (lf 98964502642728) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1026938371241181270) (lf 1417261) (lf 1417261)) (lf 186922681532436) (lf 3227927)) (node (node (lf 12013707411) (lf 1008900882987483180) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112755220) (lf 738665110377365512) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1008928926708973726) (lf 3260747)) (node (node (lf 15944730714125) (lf 8265060179407863906358) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8560117989505461846028) (lf 1564735) (lf 1564735)) (lf 108807751488355205487591464) (lf 85771235622940))) (node (node (node (lf 1335435) (lf 8412490002516081475612) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1080992560946430016) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8560118003799113007142) (lf 1679437) (lf 1679437)) (lf 16577650871)) (node (node (lf 6346382602072256233604) (lf 126450682822696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 9150666047623862812768) (lf 3288719403) (lf 3288719403)) (lf 1108007568553951382) (lf 3195173)) (node (node (lf 12147925125) (lf 1026919677798383668) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 8191120055436793167880) (lf 105015777091751) (lf 105015777091751)) (lf 15772475619) (lf 3490133)) (node (node (lf 4228128799) (lf 1080963974583681078) (lf 4228128799) (lf 4228128799)) (node (lf 35738356228129) (lf 6789122477532624715798) (lf 35738356228129) (lf 35738356228129)) (lf 1630361895557480490) (lf 1026920779927552054))) (node (node (node (lf 9463472261) (lf 918820090991345692) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 8634112164368642523208) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 8560118009296671146032) (lf 6375989323) (lf 6375989323)) (lf 925761)) (node (node (lf 1695889) (lf 1117010363385823272) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 7010393326728413020168) (lf 62125695672361) (lf 62125695672361)) (lf 1843401) (lf 3244337)) (node (node (lf 7896026205551422750854) (lf 8486484157588052852788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7453367386077380771848) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3424613)) (node (node (lf 14966579351) (lf 1116994970625966138) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 6789149501329412243482) (lf 55531042086981) (lf 55531042086981)) (lf 1080992568731861164) (lf 125353654517824))) (node (node (node (lf 1237127) (lf 1008892086894460956) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 9150548947436481200212) (lf 31339370061833) (lf 31339370061833)) (lf 12396716473472877395984) (lf 3326217)) (node (node (lf 270353) (lf 819749694476828716) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 8559964864919107715080) (lf 3557187619) (lf 3557187619)) (lf 999919527894007962) (lf 3350935)) (node (node (lf 828750302433935496) (lf 8412553067204515938358) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622837) (lf 8191020978444014092300) (lf 16711622837) (lf 16711622837)) (lf 1108016365787996386) (lf 3342703)) (node (node (lf 1335331) (lf 1117004865827602496) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 6789149506826970382372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131957436235982) (lf 981902375839809622)))) (node (node (node (node (lf 548883) (lf 136348771008632) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1026943867054456896) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 765703200816054310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1728691)) (node (node (lf 1663115) (lf 963870381587218472) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 1026940570264436826) (lf 26941055082509) (lf 26941055082509)) (lf 52232641470535) (lf 3162395)) (node (node (lf 14161207443) (lf 819754092523339828) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 6789149491433807593480) (lf 828761849185206420) (lf 828761849185206420)) (lf 1843297) (lf 3440973)) (node (node (lf 88521223397525) (lf 8265105215404137693238) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148527) (lf 1044912086343794700) (lf 34638576148527) (lf 34638576148527)) (lf 136905372803301) (lf 4295294987))) (node (node (node (lf 1597603) (lf 810733703289798684) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 131949851967552) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947789) (lf 8191210143922015158310) (lf 5167947789) (lf 5167947789)) (lf 16712016057)) (node (node (lf 7527046286980775231620) (lf 918844280247222312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1053967665586847844) (lf 3154468903) (lf 3154468903)) (lf 16711950551) (lf 3260711)) (node (node (lf 1237015) (lf 7822320306140008218676) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 7010591485112017682440) (lf 105015642841255) (lf 105015642841255)) (lf 57731139264581) (lf 3490135)) (node (node (lf 6375596059) (lf 963872580610555962) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8191102048734865047574) (lf 4765294659) (lf 4765294659)) (lf 129207851638955) (lf 102263910039610))) (node (node (node (lf 10000375941) (lf 1053928081825726492) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 1117002667207360584) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449862223) (lf 882806686732550200) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 1695879) (lf 1080987063388209192) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 5534689829625983565832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1794139) (lf 3375413)) (node (node (lf 1319063) (lf 8855446060660679245876) (lf 1319063) (lf 1319063)) (node (lf 35737953558569) (lf 5534689831825006821388) (lf 35737953558569) (lf 35737953558569)) (lf 57731273252903) (lf 3359079)) (node (node (lf 53330676293661) (lf 1008916274136809536) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 8191102050933888303130) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574823) (lf 136348770959424))) (node (node (node (lf 9740205138888510980100) (lf 1035913684658733084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1008922873220038740) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3260685)) (node (node (lf 11879456909) (lf 954857684640202796) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 6789095448238279049224) (lf 12550840499) (lf 12550840499)) (lf 69825498701911) (lf 3227973)) (node (node (lf 85231410240267290920763402) (lf 918834384642506806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 6125012663782550487052) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365720846502) (lf 3424627)) (node (node (lf 2886000675) (lf 1008922871206674496) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 6789194542823244169252) (lf 40136939708425) (lf 40136939708425)) (lf 7584210993) (lf 1117012563684425818)))) (node (node (node (node (lf 1204357) (lf 900805692213231644) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 1117015860944044096) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 6789194543922755797030) (lf 120410416455883) (lf 120410416455883)) (lf 8523800663)) (node (node (lf 42334217805837) (lf 100064014286888) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 1080983765792981082) (lf 97318390292645) (lf 97318390292645)) (lf 65426780905495) (lf 3326235)) (node (node (lf 1220629) (lf 8855256909476329340980) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 7453232278088559411208) (lf 34638441930791) (lf 34638441930791)) (lf 15101321377) (lf 3211601)) (node (node (lf 720662262378037388) (lf 8412724203990356328502) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 7010483405318030360596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1117020816129425608) (lf 126453166161960))) (node (node (node (lf 1409359877) (lf 8264961085922410414108) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 8265096218100487585864) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758931085) (lf 1071947978161831974) (lf 13758931085) (lf 13758931085)) (lf 1040505)) (node (node (lf 385035) (lf 1080973869248479272) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1080992561886003306) (lf 7449468967) (lf 7449468967)) (lf 2040023) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 8265060178308352278580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 8191183105831576469512) (lf 135802505322663) (lf 135802505322663)) (lf 13134550210374361710628) (lf 3211615)) (node (node (lf 10805829787) (lf 1080966172667019322) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8560117995003019984918) (lf 14161584323) (lf 14161584323)) (lf 1925325) (lf 1035930178205564986))) (node (node (node (lf 13221666949) (lf 8486403079600620503068) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 8486511192379956658252) (lf 57728185999399) (lf 57728185999399)) (node (lf 7584096335) (lf 909828284765225016) (lf 7584096335) (lf 7584096335)) (lf 3285391)) (node (node (lf 1140957193) (lf 126452293746728) (lf 1140957193) (lf 1140957193)) (node (lf 11879678096) (lf 5682272789415183171592) (lf 11879678096) (lf 11879678096)) (lf 1558295504352788506) (lf 3359031)) (node (node (lf 12416458901) (lf 8855473082258443518004) (lf 12416458901) (lf 12416458901)) (node (lf 66524816023605) (lf 6124985642184786214924) (lf 66524816023605) (lf 66524816023605)) (lf 108203214755541699262988326) (lf 3228009)) (node (node (lf 10625756967207516225552) (lf 1080973869248479296) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 8191210137324945391642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110620845065368920025317422) (lf 918844284475113544))) (node (node (node (lf 9731907717) (lf 1008900880973791272) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 1053958869493825620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134419) (lf 3244303)) (node (node (lf 792721505079361672) (lf 1053936877918748716) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12282388643) (lf 7453178234893030866952) (lf 12282388643) (lf 12282388643)) (lf 105784551419033653416149022) (lf 3227975)) (node (node (lf 120409073885339) (lf 1008906378532094006) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 7010483400919983849484) (lf 105015911276699) (lf 105015911276699)) (lf 57731273498665) (lf 3449251)) (node (node (lf 15235063971) (lf 1080980466318344256) (lf 15235063971) (lf 15235063971)) (node (lf 7047028805) (lf 7231952429390097743908) (lf 7047028805) (lf 7047028805)) (lf 132507192074417) (lf 123153758814219))))) (node (node (node (node (node (lf 286725) (lf 1080990363735162982) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1080981565829988416) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 8191237164420267802660) (lf 15638012101) (lf 15638012101)) (lf 679987)) (node (node (lf 106507) (lf 1026919677798285352) (lf 106507) (lf 106507)) (node (lf 1053936882281627786) (lf 8412724221582542372950) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 186922681647172) (lf 3227925)) (node (node (lf 5570207763) (lf 954857687458938924) (lf 5570207763) (lf 5570207763)) (node (lf 1387139475112869924) (lf 6493992579054663139336) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 123710025195679) (lf 3162443)) (node (node (lf 1286173) (lf 100064014368822) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 747674508655378444) (lf 104466155389082) (lf 104466155389082)) (lf 66527500738601) (lf 3383707))) (node (node (node (lf 1335431) (lf 6641602571436743295004) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 1080990361923141696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478226456714) (lf 828753595599355942) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16712130743)) (node (node (lf 95118293082253) (lf 117653516058664) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 8855473106447699329120) (lf 11879686285) (lf 11879686285)) (lf 16577716439) (lf 3244321)) (node (node (lf 99516339626131) (lf 963869282075672628) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7231889363602151653384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6913024035) (lf 3375445)) (node (node (lf 1302559) (lf 1026920779055136822) (lf 1302559) (lf 1302559)) (node (lf 12819284126) (lf 6125012669280108625942) (lf 12819284126) (lf 12819284126)) (lf 58830516477995) (lf 837769595577647158))) (node (node (node (lf 4630618117) (lf 837755296893321244) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1008916276150272072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 778319) (lf 1071950177185087530) (lf 778319) (lf 778319)) (lf 991329)) (node (node (lf 1187979) (lf 1117009263874179112) (lf 1187979) (lf 1187979)) (node (lf 62125695688745) (lf 5682227753418909384712) (lf 62125695688745) (lf 62125695688745)) (lf 1745097) (lf 3522861)) (node (node (lf 12282224791) (lf 9150539922645040398388) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 7453340364479616499720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108474179749) (lf 3514795)) (node (node (lf 12819095707) (lf 1008908579568877626) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 6789122479731647971354) (lf 46734412161093) (lf 46734412161093)) (lf 1876173) (lf 123151745286151))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 9150639015030982262860) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396644405983100600336) (lf 1071967769371164742) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3227913)) (node (node (lf 3288473609) (lf 8264952087519248678956) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 675614715594063880) (lf 1466419) (lf 1466419)) (lf 122060489244826) (lf 3162431)) (node (node (lf 1319049) (lf 7379535399074901999670) (lf 1319049) (lf 1319049)) (node (lf 12416639157) (lf 7231790286609372577804) (lf 12416639157) (lf 12416639157)) (lf 135805324288167) (lf 3244399)) (node (node (lf 123705863938193) (lf 1008918473160097856) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 8191183119025716002848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131957436268774) (lf 1117002668079775816)))) (node (node (node (node (lf 286731) (lf 1117024658312331376) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 1080983764853276736) (lf 29140078370853) (lf 29140078370853)) (node (lf 127556839309448) (lf 8560199067492894195748) (lf 127556839309448) (lf 127556839309448)) (lf 2023603)) (node (node (lf 1155211) (lf 837769590141796392) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1035945570495938646) (lf 26941055131685) (lf 26941055131685)) (lf 14295916741) (lf 3277079)) (node (node (lf 14161191059) (lf 9150638997438796218412) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8560027915313891016712) (lf 99517816152213) (lf 99517816152213)) (lf 1008928926708908190) (lf 3293515)) (node (node (lf 18143888187405) (lf 8855355989767643299894) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 882782497476739084) (lf 35738356244535) (lf 35738356244535)) (lf 136904835916005) (lf 100059182333963))) (node (node (node (lf 1597579) (lf 810733699129049116) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1117021358502264896) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996997) (lf 8781478932684030279718) (lf 5167996997) (lf 5167996997)) (lf 2039929)) (node (node (lf 7526974222789667537028) (lf 131948912050216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 1080987064327864416) (lf 3288719399) (lf 3288719399)) (lf 16711868629) (lf 3162407)) (node (node (lf 14295670933) (lf 1053941275965259828) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091735) (lf 6789194527430081380360) (lf 105015777091735) (lf 105015777091735)) (lf 15504007363) (lf 3539285)) (node (node (lf 6375612447) (lf 1116992771602710582) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 6789140491931134230550) (lf 35738356162593) (lf 35738356162593)) (lf 131407411962059) (lf 1035927979182309430))) (node (node (node (lf 10000343173) (lf 954848888547180572) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 1035937873914544200) (lf 31338833174565) (lf 31338833174565)) (node (lf 7449731147) (lf 855785088968278072) (lf 7449731147) (lf 7449731147)) (lf 794689)) (node (node (lf 1302667) (lf 119855223881768) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 630578719320277000) (lf 62126769446957) (lf 62126769446957)) (lf 2040033) (lf 3260721)) (node (node (lf 10805764245) (lf 981883683269722164) (lf 10805764245) (lf 10805764245)) (node (lf 35737953558581) (lf 8191237149027105013768) (lf 35737953558581) (lf 35737953558581)) (lf 57731273482311) (lf 3457381)) (node (node (lf 14966841503) (lf 918844280247222336) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 7010510430214329516058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1957999) (lf 126453166161984))) (node (node (node (lf 1368199) (lf 8855464061865049227292) (lf 1368199) (lf 1368199)) (node (lf 57728186064937) (lf 963886876946251860) (lf 57728186064937) (lf 57728186064937)) (lf 1728595) (lf 3178765)) (node (node (lf 401425) (lf 819749698637578284) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 6051225685288554807304) (lf 3959873587) (lf 3959873587)) (lf 1826911) (lf 3547567)) (node (node (lf 1269787) (lf 8486340043499488362550) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 8559955859918876213260) (lf 136351858475188) (lf 136351858475188)) (lf 1071984270166999206) (lf 3482023)) (node (node (lf 2617548835) (lf 112158642372672) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8560036937906308562980) (lf 1646665) (lf 1646665)) (lf 131407344877774) (lf 1008923973604081750)))) (node (node (node (node (lf 548899) (lf 774704900767809564) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1035951066443415616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 7453250308979743342630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 135255098540210)) (node (node (lf 1155085) (lf 1008906378532012072) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 1035947769519194202) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 47834326425623) (lf 3195163)) (node (node (lf 12013756563) (lf 8264961099116549947444) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 7010510420318724866056) (lf 99517749035156) (lf 99517749035156)) (lf 794719) (lf 3490125)) (node (node (lf 88521223397517) (lf 9150548930943806783542) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705591) (lf 6789095454835348815892) (lf 69823216705591) (lf 69823216705591)) (lf 136904835899593) (lf 9328656424))) (node (node (node (lf 7158066364012550996100) (lf 6863008536317934354460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 136347898544192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 882796791127900198) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 136905708339384)) (node (node (lf 253969) (lf 1008916274136809512) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1117018060370149476) (lf 4228243499) (lf 4228243499)) (lf 1843415) (lf 3309863)) (node (node (lf 47830836371475) (lf 8265042163909842763828) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642841239) (lf 7231952413996934955016) (lf 105015642841239) (lf 105015642841239)) (lf 57731139018789) (lf 3359067)) (node (node (lf 4228112407) (lf 1008908577555349562) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7010591492808599076886) (lf 5033730115) (lf 5033730115)) (lf 1071985919098699946) (lf 900822189384204346))) (node (node (node (lf 11074117765) (lf 1080949679992602652) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 954875279644983372) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 7453367412465659838520) (lf 14966972619) (lf 14966972619)) (lf 3219847)) (node (node (lf 1695903) (lf 123153758814248) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 6124985639985762959368) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 52232909840411) (lf 3473717)) (node (node (lf 12416376969) (lf 1008905281033994292) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023607) (lf 5682263784414951669772) (lf 66524816023607) (lf 66524816023607)) (lf 61029808365639) (lf 3408231)) (node (node (lf 10625612834976808796176) (lf 1026930672914726976) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 7010591495007622332442) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856897071) (lf 9060728896))) (node (node (node (lf 79791760605864921497911300) (lf 1053928083168247836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 8855464092651374805076) (lf 58827831877675) (lf 58827831877675)) (lf 5839151123) (lf 3326221)) (node (node (lf 10805715081) (lf 981879282807078956) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 7010456377123196321800) (lf 12148170915) (lf 12148170915)) (lf 53332690001951) (lf 3342661)) (node (node (lf 85232590831888008332066826) (lf 954863182198341686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 6789095450437302304780) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1908841) (lf 3506547)) (node (node (lf 11208532131) (lf 1026937269984591936) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 7231916400593078714404) (lf 7047028807) (lf 7047028807)) (lf 7584161841) (lf 1035951068926492768)))) (node (node (node (node (lf 1335429) (lf 1008892084880736284) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 123153758814272) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 792724798580326438) (lf 120410416439491) (lf 120410416439491)) (lf 8523800631)) (node (node (lf 80999653353768227677749252) (lf 102258876825640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1117012562812010586) (lf 97318390292621) (lf 97318390292621)) (lf 12618104422856248672326) (lf 3375389)) (node (node (lf 46732801187861) (lf 819754096684089396) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 8191102041038283653128) (lf 34638441930775) (lf 34638441930775)) (lf 15101313184) (lf 3244369)) (node (node (lf 87971467575444) (lf 8486511180285328752694) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309471) (lf 6789149498030877360148) (lf 105015911309471) (lf 105015911309471)) (lf 1117024664621465800) (lf 136348770959400))) (node (node (node (lf 2483101701) (lf 8412535038512355262492) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8855392028460266979400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 8781559997477323096102) (lf 112713499443340) (lf 112713499443340)) (lf 1040497)) (node (node (lf 385031) (lf 1117002666804314152) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 1117021358905032810) (lf 7449600047) (lf 7449600047)) (lf 15101239497) (lf 3244331)) (node (node (lf 10256777044238822162438) (lf 918833288486420532) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 8560117987306438590472) (lf 135802505322647) (lf 135802505322647)) (lf 1603336999258325028) (lf 3244383)) (node (node (lf 10805829783) (lf 1116994970222854202) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 855766397270605846) (lf 15235326147) (lf 15235326147)) (lf 1925293) (lf 1116994971498381370))) (node (node (node (lf 13221798021) (lf 918820094346887196) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 1008918475173527628) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510190665) (lf 999900278654812216) (lf 6510190665) (lf 6510190665)) (lf 3318163)) (node (node (lf 2214731789) (lf 131949851967528) (lf 2214731789) (lf 2214731789)) (node (lf 16107577516) (lf 6124994647185017716744) (lf 16107577516) (lf 16107577516)) (lf 122610245066955) (lf 3408183)) (node (node (lf 1319061) (lf 1035926878798266420) (lf 1319061) (lf 1319061)) (node (lf 66524279119913) (lf 6272559594774731063308) (lf 66524279119913) (lf 66524279119913)) (lf 131407277777123) (lf 3309929)) (node (node (lf 10805829789) (lf 1117002666804314176) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 6789149504627947126816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110621361578709332567638062) (lf 981894679258415176))) (node (node (node (lf 13490004101) (lf 98960341893160) (lf 13490004101) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 1080980467258097748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14698569923) (lf 3260687)) (node (node (lf 1204243) (lf 1116987273641459756) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8191047997842755108872) (lf 12282388627) (lf 12282388627)) (lf 105785658228184424664121374) (lf 3260743)) (node (node (lf 120409073868947) (lf 1026920777310011446) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 6789140486433576091660) (lf 105015911211163) (lf 105015911211163)) (lf 62129454243881) (lf 3539321)) (node (node (lf 11476983971) (lf 1117009263874179136) (lf 11476983971) (lf 11476983971)) (node (lf 4899512329) (lf 828752496087728164) (lf 4899512329) (lf 4899512329)) (lf 16175145137) (lf 1035953267949748324))))) (node (node (node (node (node (lf 548869) (lf 1117019160754192486) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1117010363385823296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 8560172045895129923620) (lf 13490495625) (lf 13490495625)) (lf 1666396739890462770)) (node (node (lf 221195) (lf 1035926877187244072) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 8855446079352376918102) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 186922681647124) (lf 3162391)) (node (node (lf 1812127763) (lf 8412724198492798189612) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869908) (lf 6789140484234552836104) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1008928926708973774) (lf 3195211)) (node (node (lf 18143888236565) (lf 8265042165009354391606) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 6789167508031340363788) (lf 102816283967642) (lf 102816283967642)) (lf 57731139051561) (lf 9060024331))) (node (node (node (lf 1597575) (lf 7527046286976412385308) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1117019159478976576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058123378647646346) (lf 7453313359374526644262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577781975)) (node (node (lf 112710479126669) (lf 123151745286184) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 1035951068054077536) (lf 11611185293) (lf 11611185293)) (lf 14967038103) (lf 3277089)) (node (node (lf 12147990677) (lf 981883680853590068) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091763) (lf 765686708141637640) (lf 105015777091763) (lf 105015777091763)) (lf 7181459491) (lf 3424597)) (node (node (lf 2214846491) (lf 1035927978309894198) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 7010456384819777716246) (lf 105015844192414) (lf 105015844192414)) (lf 1630363545429098570) (lf 100064886784054))) (node (node (node (lf 4630683653) (lf 837755301054070812) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 8634103157169387765832) (lf 126456052375686) (lf 126456052375686)) (node (lf 909391) (lf 7010591507102250238000) (lf 909391) (lf 909391)) (lf 991297)) (node (node (lf 1187975) (lf 1008923970718318632) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 6124949611188743929864) (lf 62126769446959) (lf 62126769446959)) (lf 2040021) (lf 3178801)) (node (node (lf 14429905047) (lf 954862085505450036) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 8191210127429340741640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369543845) (lf 3375461)) (node (node (lf 14966579355) (lf 1026922978078392378) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 7010483408616565243930) (lf 55530505183301) (lf 55530505183301)) (lf 1876141) (lf 123154362794048))) (node (node (node (lf 581639) (lf 8486511165991677591580) (lf 581639) (lf 581639)) (node (lf 57728185999397) (lf 1053954471447314508) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716463577138528272) (lf 1071978764487606342) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3260681)) (node (node (lf 139273) (lf 810742499382820908) (lf 139273) (lf 139273)) (node (lf 3691421747) (lf 7453160220494521352200) (lf 3691421747) (lf 3691421747)) (lf 122060489179290) (lf 3277119)) (node (node (lf 1515681) (lf 7822257256844736544822) (lf 1515681) (lf 1515681)) (node (lf 136901614297269) (lf 666609715362562060) (lf 136901614297269) (lf 136901614297269)) (lf 131407143526567) (lf 3285391)) (node (node (lf 15100813457) (lf 1026932871938015296) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 8560118000500578123808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080995317913796814) (lf 1035940073810214988)))) (node (node (node (node (lf 548875) (lf 136348502573176) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 1117012562409111616) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 6789167522324991524902) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 1269899) (lf 100059853537320) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1117010363788755030) (lf 26941055131661) (lf 26941055131661)) (lf 14295802005) (lf 3293463)) (node (node (lf 10403111059) (lf 1053936879261270060) (lf 10403111059) (lf 10403111059)) (node (lf 101167217918116) (lf 6272640657369000624136) (lf 101167217918116) (lf 101167217918116)) (lf 1008928926440472734) (lf 3342667)) (node (node (lf 1279038238836817932) (lf 8412670160794827784246) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 8191237151226128269324) (lf 69823350956091) (lf 69823350956091)) (lf 136905372803303) (lf 100064886702120))) (node (node (node (lf 1335443) (lf 7822230220953321111580) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 128651317035072) (lf 56628003282983) (lf 56628003282983)) (node (lf 5167996941) (lf 855775193363628070) (lf 5167996941) (lf 5167996941)) (lf 1693419988264484920)) (node (node (lf 7527046280383705464964) (lf 136347495432232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1117015861346893920) (lf 4228259887) (lf 4228259887)) (lf 1761493) (lf 3211559)) (node (node (lf 99516339626117) (lf 1116991671687970868) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7010555456314998652936) (lf 101717107859607) (lf 101717107859607)) (lf 15504007331) (lf 3359063)) (node (node (lf 2080595991) (lf 900822184887844922) (lf 2080595991) (lf 2080595991)) (node (lf 35737953509409) (lf 6789149499130388987926) (lf 35737953509409) (lf 35737953509409)) (lf 131407411962027) (lf 1116992772475125814))) (node (node (node (lf 11074084997) (lf 1008892084880932892) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1053952272424058952) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 8191210153817619808312) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 1695883) (lf 1026943867054456872) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 7453115184498247565320) (lf 62126769446953) (lf 62126769446953)) (lf 2040009) (lf 3309873)) (node (node (lf 1237141) (lf 8412724202890844700724) (lf 1237141) (lf 1237141)) (node (lf 31339772813353) (lf 1071931485487415304) (lf 31339772813353) (lf 31339772813353)) (lf 61029942616135) (lf 3506533)) (node (node (lf 1318945) (lf 954873077803057216) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 747682205236772890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856929895) (lf 136348502523968))) (node (node (node (lf 1122313) (lf 1026906485403975708) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 9150566961834990714964) (lf 57727649128457) (lf 57727649128457)) (lf 5839167571) (lf 3195149)) (node (node (lf 9731940489) (lf 837764092986343468) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 6125012661583527231496) (lf 3691405347) (lf 3691405347)) (lf 53332690034775) (lf 3178821)) (node (node (lf 50031738724379) (lf 9150422830154240180278) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8781316788803793485836) (lf 1531963) (lf 1531963)) (lf 1108013067185963174) (lf 3359091)) (node (node (lf 2885984291) (lf 963886874261880896) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 6789167521225479897124) (lf 4899528773) (lf 4899528773)) (lf 1974385) (lf 1117010364661170262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733698323644444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1053965465221333056) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 8191120071929467584550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8121147447)) (node (node (lf 42334217707533) (lf 1026920777309929512) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351104630041640972) (lf 9150639022727563657306) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 65427317907527) (lf 3244315)) (node (node (lf 14161240211) (lf 8412535051706494795828) (lf 14161240211) (lf 14161240211)) (node (lf 101167217803412) (lf 7231871349203642138632) (lf 101167217803412) (lf 101167217803412)) (lf 6510338081) (lf 3539277)) (node (node (lf 86322065875085) (lf 963870384271835190) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 7010456383720266088468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136905372803273) (lf 109960491499560))) (node (node (node (lf 1089541) (lf 819740898383806492) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 7822338331533634011208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 909818389160575014) (lf 112713566560397) (lf 112713566560397)) (lf 8523735135)) (node (node (lf 385041) (lf 1026930672914726952) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1080990362862747750) (lf 7449468971) (lf 7449468971)) (lf 16711868617) (lf 3326247)) (node (node (lf 47832447049751) (lf 900818889976905780) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 828737102924939272) (lf 100617327796375) (lf 100617327796375)) (lf 1603338648727339076) (lf 3440987)) (node (node (lf 6375596055) (lf 1026922976333267002) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 7231952421693516349462) (lf 5033746499) (lf 5033746499)) (lf 1974507) (lf 981886982677020730))) (node (node (node (lf 13221601413) (lf 1116978477548437532) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 8265105227498765598796) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 8191237175415384080440) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 927828394321723526) (lf 1117018059967332392) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 91882494649641645491159056) (lf 6789068426640514777096) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1558297154224275530) (lf 3506485)) (node (node (lf 1237129) (lf 9150611980239078457396) (lf 1237129) (lf 1237129)) (node (lf 66524279136297) (lf 5903624713299868942348) (lf 66524279136297) (lf 66524279136297)) (lf 61029808136231) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 1035937872303685696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 7231952423892539605018) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826572574767) (lf 8456241163))) (node (node (node (lf 9740205152082650513412) (lf 1116978477951549468) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831894059) (lf 1026937271729553492) (lf 58827831894059) (lf 58827831894059)) (lf 14698586323) (lf 3162383)) (node (node (lf 11879456905) (lf 1008900880973955116) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 7231817306008113594376) (lf 12148170899) (lf 12148170899)) (lf 69825498701855) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 963870381587300406) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 7010456379322219577356) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 62129454243941) (lf 3252619)) (node (node (lf 11476967587) (lf 1035944469373550656) (lf 11476967587) (lf 11476967587)) (node (lf 4899528713) (lf 7453277329477995986980) (lf 4899528713) (lf 4899528713)) (lf 7584161841) (lf 1117015862219309152)))) (node (node (node (node (lf 1597573) (lf 1026906483658653724) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 1080989262411497536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314768067) (lf 8560081975002093977638) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679)) (node (node (lf 81000833945388945089052676) (lf 1008908577555300392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686315) (lf 8634103170363527299168) (lf 11879686315) (lf 11879686315)) (lf 12618104422856248672278) (lf 3522845)) (node (node (lf 10182836931262867980292) (lf 900818886352961588) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 8560036922513145774088) (lf 31339772698647) (lf 31339772698647)) (lf 6913040483) (lf 3260753)) (node (node (lf 87971467575436) (lf 8855446061760190873654) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015844192414) (lf 828743699994705940) (lf 105015844192414) (lf 105015844192414)) (lf 1117024664621449416) (lf 9329164328))) (node (node (node (lf 4630585349) (lf 8486322014807327686684) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 954873080621727816) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 6789194546121779052586) (lf 1695823) (lf 1695823)) (lf 1040481)) (node (node (lf 385055) (lf 109959619084328) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1117024657439916144) (lf 1450033) (lf 1450033)) (lf 16711950549) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 8265096207105371308084) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 8781478916191355863048) (lf 135801968320663) (lf 135801968320663)) (lf 1603338648727093284) (lf 3277151)) (node (node (lf 12819112095) (lf 900822188511789114) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 8191210135125922136086) (lf 14161633475) (lf 14161633475)) (lf 1974501) (lf 102263910547514))) (node (node (node (lf 7231862348606289805445) (lf 8855392004271011168284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 8634103159368411021388) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583932489) (lf 1044936275599605816) (lf 7583932489) (lf 7583932489)) (lf 3350935)) (node (node (lf 3288473613) (lf 136347898544168) (lf 3288473613) (lf 3288473613)) (node (lf 131953275011216) (lf 6272568599774962565128) (lf 131953275011216) (lf 131953275011216)) (lf 122610245001371) (lf 3309881)) (node (node (lf 1220745) (lf 1053941277307781172) (lf 1220745) (lf 1220745)) (node (lf 66524816023593) (lf 6493920523659648335884) (lf 66524816023593) (lf 66524816023593)) (lf 128108608643239) (lf 3359083)) (node (node (lf 15100813471) (lf 109959619084352) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 7010591498306157215776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 110621361578709332299202606) (lf 1026930675532202056))) (node (node (node (lf 13490069641) (lf 954862082686615592) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 1117009264277127252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14698569875) (lf 3293455)) (node (node (lf 1543675923) (lf 94566456229932) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8191075019440519381000) (lf 12550824099) (lf 12550824099)) (lf 105785658223678075989245982) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 1035927976698970166) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 7231862344203410636812) (lf 102816351084699) (lf 102816351084699)) (lf 57731273269289) (lf 3187075)) (node (node (lf 12013854883) (lf 116556688949312) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 8560118002699601379364) (lf 57729259970569) (lf 57729259970569)) (lf 132507124957360) (lf 1117018061242564708))))))
set_option maxRecDepth 524288 in
private def p24269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181a00bc657002d194e32980168c9f193c00b4d7586e606c415a8396997f019465f4ce1820e018c6704d73834e35ca649c0911925108604984208167023405940af811a02ba120c06d0481108e0498422884f024c213424580da0912121c06d0485091e036824685130244144428381220a0a142c091050931c60488c70850f0244143414b80d6052a056c08d015902ae04680aa81630234058408180d20202637c08f18dd0606047818082ff023c0bf4c7b809e31ea124c06d049135ce0438101030e05ca361c76d0d8535c615780e9075a0b426b7c50d0a1e35b623c84e88dd31d04374470f8dd61c3a349c77f0d2534de011802f048104e607f81388cef192c0ed40c3818619dc3bf8d369ad706f406b4d6988b2353a505ca910c82282a6b3c1f50445359607b82e299f70fd467d46bb8d760a02673c069009e02024ddc9bb14660e544c0467d8cfa030a422cce7014120d641a839110891e961b987a50f7e0e443d9467b80c219ec0614d6387ee35862f984668cf7018433d4d5d875a0752345c4491ab919ee120867b06321a2a6afc6f70cc13576030808b0cbe34e26adc6950df11d563b8875480f3018403c4ce999d2030a65fc2b3197d356637c87078f021c1a6abc09101ad109604984249aab0b6406b40278126009a6a9c0611aa533ae0618ceb02751bee06186770cf61dfc3bb86610df6354e039800707c5354619c83a68853024c2144d4f80da035a6a6c3fd08c9352e2f78c7c9a8306c40438d409a93032c16d4d3180c234c26a3c51308d521261d688489a8b1c642324d4386461ad26a0c1070646342269fc0cb05c5009e01384289a7b00e40504d39888201841db8d389a77018469cc3f707c934ce69980c29a6f1c642334027804e035a69ac0f101ad34ce33d866500e934c600380728d031a04061439b8c720e6a697c061027534b61c681d49a57145c2854d298cca1c7232cc0610cb1349e32f83e88f0719dc0614229845208da3b8c7830ee2181a446c38f11193496030824f007a01c2691c6650d9532e665c80789a43152c2f64d1f875a0b5a68ec51708d533ce06486390bbe33362f782e28d6b018467987410d6a08d40088005199933ce03086690d1e33ca674cce904751b9e3b386e699a7030c66981da99b7005c0618cdb0ca51afe3a086be8de71ddc37947018dd61c0268dc5fb05c5339e67380c29a3307dc10f46798cf2030a66ec373018633740b9450b818611ac28586768d0700ec03080e3030e01cc341811e8d3307d434c4d1780c2036c04e807312bf1994338427b86e609ea487c08904f523ee487864111f524b64af86411259345639186eb0ce9344e07982a305b5344631e8a2e9a0b023407982a31a09197632e872295531934554467f8cfe030a55dc64b1575343e17483049a1b07141d34abd8c8e2af2341c6830f02198a356c0ef0d591aee0618cdb0d751ae63bf86b8996332c448846b18eee1ac2685c6a50ccb1ddc3324d0980c6030c67581408dc31e143704d07945a18ec51746c98d761b24169466f8f0219ba65dccbb05a5341602a80aa9a071abc680c7810d7533a667486b099ef019467b4cff8186027c673c6770efe19b2356c08d009602aa32fc7010cbb030c32f86808ca31ab435a86510cba198437f8ce699fb19ec0614659818619dc33d86510cb2198437d8ce799ce01d267dc0c307ca19ec67cc7770df533de0f9823699eb0edc24c83ea8cb7018c32d4cf380e2000c09c46c98f021b22345c6590d1604e2678c063027133be67580c28cb7196c0614ced8eee1a2a675c68b19d31ddc33d465b8cb619f2367c65d0d9d339e00383e48d0f1dfc343465580c61952672c063007a038c671c0711973030c65c86608d3301b419582408d1b1d9c34c465b8cb61a3409c4cc999921ab2670c1af0271337e3bf86ac8d2b1e0434a46f78efe1bda66ec69519b71e0433c4cd986320e9a66bc6a103ad33560ea80c319a732e43504cd1837e0e8a32ac107018619dc33c867b0ca2195432c86a10d2a1a2c0eb817509de04ea667c68d0ece1aca666c13900e2332e3438cc98efe1982663c6a30f021a0a662c3650441320e0498c829987197435a42298d6a030c32e867e8443088400e822899830cb41d04183811e060a65fc1f30469060e0878182997b0b4465dc0c30d8e32e63bf8676996f01b40fa8240996b01b40fa8242996703241d14cb18c8e23fa657c08f030532b606a83a2993f327c3704cab83fe080430a4ca985e20c42653c1cd074532960fd80349947049c65146db8f0a1b6a651c2f319430dac1884c9f8f0a1b4a64ec2f3025a0c423b9c7730c0d1c9e3bd872699371c9439ac7850e69326607c82da992f181c39b877b0ee53256392872f8f0a1cba0f2c383070a0bfc14240a7814e07940cf4c93840a0a1230ec61d07220c92648c46f0909323e1c38c8d812207dc1424c8b8d5a1dfc36346e58efe1b92644c6fd190f1d9c3464c8585e60c3a069c0cf01a600d20fdc1f903f61852641c4550851320622c80d698ff07042844c7d888211a239cc77f0e7131ee03480f7010131e60348409010131de07c82e298eb1194639c6f70a171dfc38c42178246085c01a45078a1603542834219843a086401a4c7183fa0a0a3a4c7830e9131be08b818098db183c30582410add09260fe824898d713bc634c47309ad) (q (ReplayFast.packedGroup 6 0x18d26d5cdab00e931066208b8b051e312a3f8c0cf0126024430486230b691fb63f587ed09e21fc26e6c6230c692efe6278bbf063e30ca5e3c02b04812dfe1078b7e97370f2c303c607172f1cac24245b58b6a16dc2f54b9597322e540c48b60890f121c36b4b7b8e9a1b523ecc2e7060d14e6290853888ef024c04784768f7f1b64396447788ee13a23d9c5830f3907a60f48029019a1ecc0a5455d8aba18523d9c4bb0f631f4c32088128f4f1d3429b41e983d21ecc3ec87b1071e1e9a3c5c4491b9907a63df878b019a0e7c3df87b30052052c049808f03d238fc23c84a709d52dde5bd8e3683d300a4066814b02de12d4046808f16ee033406281e9178e06340a78b9696f738d45cd818b16f538fe32387c28fb30e341ca87d89c6f38dc5e344878e56121a3c5c6470f1538f601c807312be1d9a71dc6470c761f6271cc7d30c9a1fda3dfc08d011e053c0a9819a8f671efc3d94e37972e06345bb4e35830e06245b147bf8c821efa719c1fd0485332e6658cf09c63015c05742058406081430a4e2f81120aac33f4e2d8a36143a715c55707d138a60838cea9c4f022c22587449c4b09bc60f8c2a842b093c0f682149c4703cc14e80ae9c4307141be817e9c3f03e40df80d69c3b03e470dc1c101ad386614d8e1783ee0a0a60fce171662096460f4e1784da094c1358b1e957f384c55f863d0c8228c255fcabf0c9628d270aca7f0c8227f2709c6430c76191c5194e1188f23752707c5210a79383602e8d8c9c1710bc2168b649b8337041f14e098b6a16ec2104dc988860fdc6e483e89c0f00e4217809e9c0b0fdc1f44e0389aa104a700c68d0ce6027a6ffc1af020e05ca004c44d0b460adc070842f013e19b435c86ed082a105c004801517b605c41404dfd81fe041c5aa4caf822a32ba6fdc6530cc533ae0318cea9bf3017401a4df783de0a444874df58a5a18a430a4df3819617a26f8c2ab03de0a3413e4def88a2153c1f24ded819637ae121801d010137a62f982d69bcf070c087814a99df06a4677813e9bcb0df41414de388de121a6f0c6250b2618d21efc10902fd0f561ea801f07bd377e02b843707720f5a6eec6d90609376e17983869bb31c9c2424dd785e20c4a6eac17b09c9374e08e818e86ef0ba41bb4dd18a4216aa26dc47109b534361be8d0c9a6b019437f8cf9198633f4006823697b7022c22687448eab023469a45598eaa15625d4c05701592e9e5d381af1ba12e9e5d48ba7036e2f6a5d4c1b5036206e45d44dd1836606c45df4dcf8cde1be26e6c3b707f2372e1f28dc99abe01d26e3c06309321dbc64481409b8b010403180dd1b8604e4343866c9b87063404e43ff807e039413783ff00e90fce01f83f307ca37066af80729b7f012c0564dbd8a5617a26ddc5f10a9e176a6dcc11505e605fa6dbc0f718f3014463c4db58a8a10141ec4db3894e052a6d8c22104460bd41884daf81c2011421980a09b5b013c20580808d930a340f786c899bb022415a8cdc8d77022415a83730d7536ae66482369b53345c1eb47378e6e135a6d3c303023d36960f68d25199208d26d1c2f1061d368622287449b3f01ac0e480d69b3b00e41fe843300e6366e4af809e9ad701ac6b54d99856e33f26cbc3a51b2b0be41c34d93839a32026c8c3b307c5363e37586b68d47075c04f866f0d45363668b83da9b170c7c6704d8988b217aa6c3c6850ce13616295856e9b070ba41ba4d818866027a6bfc0330449333e09d8ccf047935f606483a49af707ec1114d798932050266bc74519ad17763a085dc9aef0dbc0b94d638cca01d26a6c6570da535061d983e48d930aac364827c9a7b1ac438e47338e66181a69dc107034e19c43368ced0d2633c40b98d2f8632347e1b7839e99cb027467286709a3b199403c4d17877a0eec30a42a780aa0a9c21d80ae99eb06cc3a24cf380e233a66658ce099cb19940384349997e1acc6438ce086830d0430683488cf701b433d484588a633ca32ac1b30ca91e16042884484530194114478380ca33a23c0c0ed1ac5194603386508eff06a467242178256085a13dc08904f51dee0738d4c8eef111468e4775855e347a3b9c2b91a811dbe2258cf48d070404341476d810a345a09cc1a902711dae0d48d2e8ed3110c69d4767810a34f203ac06100e901c6030807080ef018403b407380c201ca0b9c08702e508d6032823481430214050427d811209f20bac08702e905de043817687cf019c1f343e580ce0f9204ec08501391056045841487c7019c1f143eb80ce0faa1f4c06707d108e60328238847b019411e423780ca08da11dc0650475050603181408277018c09d413d80c604f209fc063027d104e0458412882f022c20b409f810a027a051c08501450a0604482808833022c20c427f811209fa3b1c77b0ee51d2e3bd874a802f1ddc00b475b8eee1d6a342c7770d091d163bf87828c9f1dfc32747058efe1d8a376c77f0e091b6637686d88d8b1bb4362469f8dda1a7a399c7450e651cae3a2872a8e2b1d1438a47618eda1d823abc76d0ead1c0e3b687028e9b1db43a646578f0a195a3afc7850ebd1d4e3c287528dd71bac3b547438dd61d0a391c6eb0e451bd637586f48e831d043b4475d8e821d7236fc7410dbd1cfe3b3873e8d4f1d9c35346538f02194a378c7810de11aae3c086aa8c0f1dd430346578ede) (ReplayFast.packedGroup 6 0x18fc472493b927a18fc49d4f2592b218fc4a74f23805e0a1278ccf191df7191c77d4f218e9e1d4436c872b061218142444f1f8e56122a78eca4d09e210d278dc64d0c7e21644f6811d0796122a78cc8770c82215a78bc9eb0c8229a2781c58f1e053c560c08d9698d728446358a089e27193431f87d68ae7188c2b94c678bb2319a3a5c74b1c1d3c4678786410c76283a787ca110c8e2a72779ca73099a2aaa683c64d11452aae50d86411de5286e4ff864714fd254e4b089530c7a25524b0c63f0c922582321c6430c96191c3268aaa8c87286c32286431431286e518864914352af6683864115792abe55786450c8e18ec50e4aaf9e1e19043268aae9e1f28d431f8a1a9dcf3c3c3238ee69e1f258c320892e9e1b007c1124f0b8e561d3a784c1c3021e0602783c58d0a523c0a633c4f918cd3c161ce83449e07188c2b54c6787c2319a780c359069a226a26bc47109ad3bfe01a83011dfb11ec30a44db88e2136c64dcc9b09093bee31d88589df303b40614eef9dde19043268aa29ddf288c64fc63f14252ab63208647139529f61bb8c9f1a1d27ee53e89ff0c7a27ea53ec6410c9629f2539ca7b0c8219345394a7b93e618fc4ff49f994f619044fc4923928e19044914a339466192c3268aac946728cc31f863d143128ce519864914393446504863f14012aee77789550c8224a2554c3c9192128ae5158641157528ae6888a2a938b27143208aa8938b271450b4a2f869a1f624e2c63f145d26d64e2864113692ab65568641143133be0318cee9def101c0b54e9d9d3a122a77ac9ff1de718ec4fe4ef18c76288a777c64d0c7e24c2776c1fd05113bae08481309dd324bc773c63b1261358e0738d629c4b01bc7124db580ba36d26d9c1cb1b6533760d88cdc8d7706c435d4ea981d23aa2351c0dd0d45354e0738d529cab0abc72a4e59810a39626f4c0ed1bd137260738dc89b8f06dc6e34dbb88a236ea3c0c4470f011a2e073868a905702344154e9f80863a7a736c2591cd9394e0d98e52842b00f410a4e2b88a238aa6c0c0e11b0138b60e08e2c9b8701046e14d9d81c2367213dc2b504f51dde07587768eeb03a43ba476f80ce1dba3b6c0390ed93b2602e8ec89d8b1104762481f838e207a772c1c71d613a960208ea49aa307246a84ee3839a0e9209cc06302711d9e06d87669d73157c75c4ee1824e390a3bec04b0ef9324e2d78c928163170c2db85c11dae3b8406580b1015e3b6400f84269dc3170c2db85c11dae10942118ed9003e02ca76bced71dbe02ba143c425084600cc1df8dd5050d3b7e00e82849dbb155c3284edb82f6139a76cc17b09ca184c1c34ed781960a1401984229dab084c14b434385f20d0a37dc6fb0002003c6e04ed383ea09126e5cdcb04713b4607286509d9f184c1a34d71851a35c2766c4570b62179a328cdcb0ca13b2e0f6824d0469393622c81cd0a19293e0f98e4c949b0f2c7074a4b949629342e78a4e9497174c2e88a4a9b7f0e1c14d8c8e906300e4418482b80d203bc640482981de36fa413c82710560f2c4144ec985361514763c1f704453b161da842d08253b0e0fe828499cb0ae418d87829063036c672482581c601c2024c04907f614d41e7481f88aa137c286481786d618d240ac815102e2094108882a902f08341078830902b205440f8213102d3b0616d85c305c53afe049806b067e0cdc6558615078200d275ec56d0ad60cfc313814a9d7707241d24eb98c12183c75bccab0485142e15780ed0bee142a732c5571cc93aa60c68ea8832b06540564eb588e21212351c0410d453ace319859e9d63137c0c04eaf835203a46754e2f921e1afc7174ead86323432755c1b7093204ea754c29301393a9e24183d69d4b063406e809e9d470e945a146a3831a1a8a6c3c04101ba361a750c3ef16693a7e14980a08cbb19742344e9d8e5a1b641854e9b81ca0954156874519d6198400180709d3319840384e9783e608a26fbc2b31bed33de1598cf69b4b093c6d24e95873e2d0a6a1c6fd19f2321c67e800b027515c615c8d428adb15c4304856c9d2706a45a94d87831a361a748c68719e13a3e6ac84129d1b0edc2094e29835e38a2745c2111a1d361e04f8d8702413a262e085b708453a1e73f8b369d0b0f846014dcb802a00146e54e838976143a740c03f00e60f3c37886629cff0fdc1fe8c529cfb1c8c73dc4650c92119a73cc72b19210fce1d983f29cef348c1694e758de20f32739c56f1b7a15c23fcc36b04491f1e3e387f90c9a1f523e3c63f0c821f1a738c6250c6939be0bd819c992b127c64a84849cdb09541278bf29cd700741204d538cce1bf41fb8d529cd316c42d9856a8ca3194411b42078c1e184c1034e6785120be41c14e65857608da6b1c4651ac61c72731c6f30e11398606585ec9cbf10dc72ec3b9084133560d583ab19a9396e080818b02e9396615880df19f9395e65582409cab0ea413682d69ca713540bb439b83720af41cd4e51835e041c0a04e4f87821852726c2b30479392e02d848f07b90f7e0cb83de8efb03bc04045338da61b6432b877d0a6618ba724c06d048600ac06b4e478c561852722c3c90a6f148429b4e4386ca32a26abc1bf1aad1c560cf819d00a602ba278c7150e9d135e27884d69c831d7c2d34e3f841e0b2414c4e37900e15f43ce4ddd9bba1d4271ac6230b22))) (q (ReplayFast.packedGroup 6 0x26865008a1d083a13e4605495996f6383a4a5c2c90b0e2fdc2fe8c0c8e6f328c3b18711029a27145398937141611c4208873705f209ca39bc5211576282c4a58641140225ec27c87369297252c50e49559e16383a388c8510c7e193438887630b96053450889ed138a104465184ad0c7e193447f893104262844688850709de02c41108c0a8e23193431f876314e625546518a1113da24c44e288ff08ba0f2c20885210426277c29e84b70e221d1a4aac14d0ec71704519414d8976053239bc7630e6d252e548890b0a422684544895504260b9c23986211a9a3c7a3b1c2e70c421d8a4a3c5751b99238e3118f2c90f318941b38924909714842d4414d82f6212c3058613105a0e1c00e8ec30342034c471850f10f6032c1b480af068e05340cf40d382f6034c273484b82f6375427488e310f10a5e14b84398d8a1d420eec17b10ee21ec0ee884b09ce10e40cf49439e3e2dec29c494188aa142226dc4571c9e10a2139c41107963ad426d872902da1d841398386927b20b41c3802f00661204102493b9e1614fa49cc3cb08d924de4f2864114b924ce1a688a6925b032c287492388b21422212c4550849247e230845d14792416306863491f73b0c195838090f70e941c142cd859a23dc167887a859b0b3416588a683cb0e940f248f388aa108a294c5290a9106860ce81a101e202ba473c01d00660f5a471c0cd109521e622a850e90ef023c015882c90df24c41af888a870b0e0c1c2809105fd2186047809107090c06065850885ff0bfc180803490a7192c4bd41218242331c0eb48518b7e28ca426c58d1b99212e0e681e48687189417c83811d860d0a31bc053015502c605884c70c6d0d0e1b483429067084c6e9482f8c5214bc30a482d850a0e1a388c73518d518de0c880b08a6f0d6c1ae88b0878f242c10688d4844f27b404d88fe8323130455740b1816227e42e085bf0322109429b84270782115c78183b9003e00cc05885c3044e12ec49187110c6e190453b8a55120a29e453683c704263a1231bc9f113fe27dc63389ee8b4f0be431286148a6f02c4555446d88da14da28ec46f07923914236cb970e9d10d62378a80883b084c1088878816306442e185c101621474212842700660a1401880d503c61072058c9c50322170421383c1084a115c5578f030b8600cc142801f0b7e089c1dc80b1081e11b421a86410c7e3bbc50a88f713ca176410983cb181110d621a87470c7e3c94793893b1e460f2c5268c4305222e42236c5c1084e0f0421284571e06170c0198285003e16fc11383b9081e169c77785c10b8611b4109863714ba2a9c1e58edf180630245f8828f0a9e2fd231bc64d13da0f2c31b45a7899e169a31bc515180910d639a875f0869169e4aa893d08ba24da278cab50c82288226bc05d07b511b647f864d121510760c0841c886b169c4a584d712a1107678a8384832306444fc85c30b82301c0c8884d083a064420784350a4211b41098637013613c41e387108e2712645b5471194e62aac2648a3f0c82273a31bc5c114aa19044f0446d8b86241432088f2886b16fc53b864113e910762e185c1180e06442df80b1081e238c49c8943105e251c4a0809b0a4218ec4a2863f127e13241ea8933078e10d45c787110c6e3902139c2731ba106462e085c3081e301c0c888530b8224b420e846d10c2299c32089e888db17042df8a5f1566026c31d863f08da2ac454f83c50992291a20ec5c311f506462e185c1180e107438988330322084c1e58a4d105a1d3c395884b0c8218ec31f8857099a213a425c75d0b82133478d886a8ebb3bec43b41918b86170460385bf032221bc3208850832320cc20e87130b7e103c04d846d078a0644320863b13a91a7e3ae86fe832310743898833081e026c23683c5023a16fc524884b156a132425b8aa31516378c396869f0321212e2df8647144520ce2e185c1180e212c20e87130b8216fc41988e7042620b41e486410c7e247c31d8f16923f17044e684c913c9239e32089e6906717042df8a6104261c9c534882d079228e42648a5d0c9a27b2416c11d1e42383a393c64713d91c4e389863f0c7619042e18f2f11f91c4e2e188ff0b861934323890b099a244220ec8e70b86170460380b1081e10744ac83cb106620b4498809b086a3b9c31d8abb0e261324393891e90670f2c2e085bf0b8619047738abb1066132404d822111160f545bf49598b82256220ec5bf0839239e2e188e6980f034c76c4bf5980e17f45fa448788de121a79bc2e706093cd631483469e67121c3ec4f3189c21852797c4cd11ed24962c78634923f247c49783c9192212ec4924f2d8b1e3cae1b486349e533b9c2668aba9e4725542ec89509e3f0b9c1a683049e3b0b9c1a68213060913c621a84f10a7921861e5809b08d921364308641109921d602a80b290bb18b4555485390ea1904429484b90ba19044254ddd86a237745264e4f877e393a4eaceef144213244ea41918a3206426e9c21110f50c1e1838f1f0dad1c5e0d48cea88db047421a87130e2e1c9c34f84891ba611b40b684e49dbf084c1e58f1c9daf18a42b545a78a4617642d348e791ce19044704959927a1904490441d925619044ac40d39e463b7c76b8ec301260a1c0bd819f01aa107406984e503420794101860b029a056c1a383a486131b641844f2791ce) (q (ReplayFast.packedGroup 6 0x26e64dc8b7503162f12605c5fb1d9926e60c68b7492ff28a44dc839512fd30262288edc980f036c03a4c05835603ac3404c03980630dc2a78c3c9807154c2a88c6497ef17a46c285ea96eb2de40c38b74978f2f1c06b4ab3807a2aca5fac26f00f12fc601e80728d9b1a9c3664bef807202725d9c10702752e6e22a84df1cb92e5e22a8e5c972307f42b18242971f08141414b879a460b425bfc2af19a52ade2a28eb2956709840384ab1876e11241f24a9f807201ca54bc08905560a3465e4a898312010c04f4a81950230941918c4c95030c7c18e8c2e8deb1bd433a4a77809e08942e3821e92530d4c1a7892894df20ec40e823110cd29b60fe824094d734d41f28a67801e00541144a659a7e17aa1e0c3c109d213942a48a61877223ca52fc0e51cee01d252ac44108cd294617b803502460c42524c3671ce1291e1b386348783183c27284e9078223ca498c4550841107e20f84e2923b017449c470d8aae154462f446d855a3b4220bc46d082e0d3c1ac8984882f24c41a9891c82df0edc2248067011606bc34086790e1e34043378413121e05bc051427f81da3582004c5a3056211342178009051e001c002841504fa1afc3864009885e0a3c2d182b101da113400480a10cda1ae4376827f02de105a51fc0611a6528f610f893d050501262168048947311241db83e2945704040d38174944b06dc6bc47d98b6217a2243c4870fb1127e37e8c87027511d607f8475093d28362d88422940b038c0ea8d0b00e527ee18e831b176527e66128499185127de174865693eb2c4c2ab8b3693e337ec03a49ef89321daa4f4c6231b7a15ba4f3c2051ccd278e721822493c3010475449db8886354a4ecc2b11bd120ae0e6882a93af037c74f49d581ba370a422c2bd108919560438654939f018c6a149cd855e19fc3678e54938b06a449b49b187fa00fc039476b9aa60fdc643876b0026000c6e049a9810e38a23a4c7490a7d268602d83d692f3182c3068118815f03bc05745d993ae17644ec49758c2218241a249738ad218524b7c6290add25a6610824f1665087625a8aae824b087409249658c7614024acc2f11be90a5613a829492ab30fc5f78293170d24e60498938824f049c0f081a291d30e441c788e88687031416d417982f20d0a4a5c4791c8d0dd613a8374928b01146c0493d85e60c4249cc3b9006924de07f813a924f0efc21049258c1e13a20eec0c903b9248624c8e28905f0d7c1aa889a886b20bc21a8a6e824b086417b812490ef18a43df86148c2f185c43b4125824a0c4247ac38f12c9228601d8072911f226c450838d1161223647a888d111d14de29b8b071cda2faa489c8cb06b2281a1aec35d114924460898614921b0fd42008b368c5718ac77e42f785ea0bdc01a47bf85f6243229bc5370f7d243617e803491eb0e441ca889c90f7019474d4877937a0e544c1453784c2092c58945018a0214dc46f8359146921be59e8c4b04aa30aa317c62f13f921760938316905b0e3c1c889688f7f306c7368b2c8df7019c37d46bb93620e544ba462f918a0d644a2461787220e3c4b74533983e09c4136825b16210436085810d0c2914161398c1b04ba2cb2280c86f12c511c63128f2a88db222c78088b086a307cc35d434388fe1392139c25704de2c4a0f2c293106105864c186411359029e05384c10161029e053862d157a058417c82f305ca029c29083510c8e384c2e081e504e611b4238834311d625cc109853288db23d44bc89e304263772139c92712262484238861717350586053862d157a029c3238161014e0d442e0846d0c5a18ec788827313d911b605885010c7628244f6846f0c5e24e21a8c85d014d0d0e290835082c3384c053c0a708da0d0c2e082f905e6079470a8ee702c23c442c0821303420f2c78b4161921a299454b89a9145a0f2c0b0434388da2afa0f2c2f90c2602c40bd8dd509d2141404981e482c33c743df8eb481a7294432089da814f029c0698abd014e0d0c069882d016214040b08f1104e619044f5482d814e034c55545018a0238421a1c0a701a60d0a2c0c8fd0c822442281ca53050f19044ee41a192aa3ad2069c4b30161029e053846d01a5058654e827314d1034e55580d31e222af41398f1681a705ec1c3828710f602c40bd882d003a06841c38ec30066034c2818423029e0584274860b068d0a1e05880d50a0a0a1c76d446d899a02c2053c0a70687170455f40a78b8228ac05380b10b820d0c238846d0c4613242c088770c82276c4928a2490ef29444928ab688db0d0c23884d30162170449e816d099216042368641140a276c27c83c919361362236ca51079211b42c388dc8b03192c31e89df0792160423643438b8227ea0eec0cb0a21029e2e081dd06860e74053887683bb07742e0887790ee19043258a9a90ef284431e8a0c814f21dc058817b105a029c01280d70836140c76d4925879215e4236490b9cf21b5a417c47108e629aa3bcc95906091d8e2fb8cba86a3185c1a84737905e00d2388c033044518be2c288b0816302c455745cb9a2a1192299c3cb149a3c2c75a44c3855638ba1a8c2e706a2195c30385330ef20c1429a862e878f188c492414d9e162932058c8511dde12ec65187630e22214439b85cb029a271449b8a0b0a0e2aec20880b1098608844d0864112160f1c46a894b1489) (ReplayFast.packedGroup 6 0x154c24f857b0af215dc25587f1102512ae066802b0c4a0e8c52382430f3e1e443d18b14893f033401588010f720e8c3e5838f04862c5223bc3850122023c6ca4385805a0da404b855302b7202432087cc812f00ac12280cf019a02440478b0f15de025c2f683850c220e9458a83890f49025e015824501262c6c224808d158e023c5778091161e019c066815b1642153c40185bd0b761e843f383a508ee026c04b8cdd162911de0478aef0202041c56a814f15b90e160678093012216d20adcb0f0b462c82016c0cd02b600b431483a4805b15d4016849f02b60e1423b449f819e39ca016c49f096200b4099815b06d203342ba84bd0c1e12ac1d28f2b0a56024c3f9880b0fde12645a884110b821fa225ec5750ade056c1c286350aea1ffc409879d0b0e1f8224fc15b0126023c2ba849f097a13ac305860f0ade0e1431a8e38897b056c3fb849f8126023c2ba84e90c16183c2b7838508ee12f431a87ff0f3a161c3f244778aea18d43c7402d8a960da406780cd012602340168019011e15d424f858315862b9c25884d308ee143428784e90c16183c2b5876f15c60f6c1ee84bd0b762dd23b7c3b708920fc42188e8f07c91436049808f1ad912c61b480cf019a143428884b309620fd43f2458382b615d425385828e1706240eb4583819e03340498029011e052c2888339124a25ba24fc15b012602440478575093e2bc45948adf16561354385449f82b6024c046808f0aea127c3858583159e2b1426a8ad08b07056c1b480cd0126023c2c18afb16a2113c0d983a50a96024c0418319065a0ce459c8b1b04b60acc07087828b0715d40ad870b06d20334014858308221dbc0a58629065a0ce44b7852b0c6a202a3b7c76f0e1703341d28093011e18a4196833912de183c27586350fe5160e1b483b70892056c2a580cd0052160c38584130e1233e435883eb07ca12441f8814b06320ce45278b168e170edc224854b019a00a4047876f02961c2c35b870107ca0fc457b84d516991dbe1db84490a96033404784910f320faa2c1c369076e11240ad854b019a023c2c1876f07da1e641f2476f82b6152c1b480cd005a006404783d90ede1e6637f8cc30e160e923b7c3b70892152c06780cd005215d41f58491029618a419c856d0b822fda385c3190672293c57784d51639160e1db8449005a0064209870919f20f941f683db08ee131c3f9449f8a960da4049808d005a00640478adb15862ba457384d5089e06cc1db849f08261c243858cf90d1a0f9472d83ed07e22b4c57184bf891e0f6a24fc09315ce02342178ac282b7152c1b48093011a020c048808f0b06251c0ac849f097e2e9c0ad8ac315be2ba457382b5089e0edc03380e119f513fe67c83e4897f251c0ac849f019e0334049808f096611dc25f84ff1ade02440498b29011a2b24016801909920f6c3b78b2489ff12cc23b8093011a00b400c808f06e62b1457d84ff09920f6c57b876f887a0fd43ed44ff819e033474144bf8966033c0668093011e35bc0498091011e1324274861307ea0e243da44b3819e033428684b30a21056e4a38159093e06d42a58067012602340418091011e12fc5a88ad115fa2cac2248373056a13fc37c8cf90d2a33f46ff80dd03162bfc0ad8ad889ff024c5a883b7089200b400c83e507da0fc45a684c707b512fe2a58093005a0064227849909fe1dbc1f583e907660fb45a583db08ee12fc25687ec8edf023c0498afb020e1bf46438eaa89ff152c046808f0ede1be434a84ff0ffa2b141b981071ca513fe3b786fd0e7e321c24c844f036a02440478af1020e13547288799072a13fa3fec54b0ede33e422781b500ce020c15a80e119f9127e2a58093011e2d1457a87fd15c2127c5a347fd81262d140468acb005a00643fb84c9097e0f6c1fa8b41087a1f6e21887da8fef024c06780cd011e35ba24fc1af020e126424f876e8f6715d479547a3803200ac1128091011e0e3c3e587a30f2a08443d945838aea204c3ff879d0b06161c3f8c80d0fc31f9425e863f0fed1ece576837316051e3e3c787fe8f5702440478dda8f3302440478af115be2cac3cbc76f1ab6394a3c7c7b3101910e61b98b42870b033419583a486d310e41b480cd070a0e8c1c2808f019a02446cb4385811e2be40488b27004200b400c8b43070a0dcc3de43698aea188c31a83690a9600ac1208b1900321f840488b2704a21e3c6818cf68f1f024459381f3011e2be40468acd019a0a446fb827b06de3a5221cc4390ffa1fc43cc857b0af20334014802b04861e5c58c84b706d2052c3c78ae506463a8a3ccc7f1003200ac3cc8243163209441188b0b0f560d9c11247fd8ffe15ec3ce44bd805a00642e084bd08191fc62ba8635019e00ac3f886250bda09143fccb4f0aa22c6221cc439100d1f863fc8b0a88731e6c3fe8587099e1f8214cc299087214f21aec63b14110d6e489835b06b9253e26f8c7e920f0c6477148e59106253c10788e4919f01746bf83da906720cc483820d119d30fe0718072987b039c4d84c3b88b215aa61bc641151d307e1b38de0983b0efc26e842885eb0bd41874b8588b23872004cc3b183a00245c244bd87ba12f41ec41d98a2e0762606c06101ca0aac33e4b87956609845c3412181fe06a409040af876a105473183ce8097012c0574bc5853e0b725bac4590bd1)))) (q (q (ReplayFast.packedGroup 6 0x99c5b788c91b261c4a3f0c28d1a3e243a09ec31902791f7e0fa89e28fbb03b42fb846a8ecb0fdc382c16515811b263dd8b5b01da1c1438c876519f211441fb846b0a161a7e2a58cb48a170fdc22887691a720fa42858b6909ea1b245b545898a9e2d9423b83f11bde1a7c2c447db9cd602023e9c45518391f0e6708b548453019434082290e1e005420c47898f8e2d7404887c315820ebc5af80f70f122d54043878304520c7c0f68b5316b2367c14d8d488f131f1c3c48b5c8f8f022474b47c380ca1f1c3e18089010e1f3618c87cb96ba34345aa47c78e8a08a4330800510491f0e11d878319be000474c424b84962d643ddc7b915821eec12987bd82d22d823ddc5f30576155c22887bb0f7a1b2c3b289d90c82177a3dec55708a233e435883e5002a39923ddc7b915820aec2ab83ed19ce03d40b4815716ae2d845a983af063e2764645823a8f7303b415d825507ee30223dbcb570f6b054c5a947b3800200346d5475b83ce143a364c4430eb61d943828cf90e320f9413f83b1002a0ecc21586c916c91d6e15885f301da110c2ed85a10eb60f9467c871d08d6144c40f8b55036206bc5b18b5306723aea3adc1a50762320c26f8b55036206bc5b18b5306720e92364c4550126058c5b682b10be6110c5cb88f309be16845aa8db50362069c0d78b5916c62d5c5a986c916b6155c12585db1b1e08da364c06b034a17cc076833901ae056407a8b61158209ac36486eb94da2d72285c3b316ca003c1d8816316da0ac42f980ed0886019c340867f01861c8c37586bf085611ac28585db0a96155c5ad8db516b237c4368ce3316b9142e21583b716d20ec42d088f30a2a2daa0b1c2b10be603b4221806707ea1b443ad89d904de09b412b826315822d845ad8b5902c61a645ab8b6303561ecc6f783b1001e0edc340850b01862da43758517085636ec5b585a111e51ece368875b13b2098c5ac826f158209b45b0816316ae095c5ad869916c606ac2f980ed05620b54145844300ce1bfc67c874119fa36ec04485a11d862d723adc75b04de09b412b826315822d845ad8b5902c61a645ab83ad16c51d6e2f982b101da153c1fa84430eb61c743b2846b0c7e177a3adc5f30a9e0fd43ad86470b151b462a783f5056217cc07684430d961b1c3688cf90e0a1c8c6f783e91b76177c13f846b07620edc27985a108562da44798b6a8f5f0fdc3d6c15715811ea63d68b6d04b61ea23d6c7a901ee09346d68b588f5305545b0455d8ac21572052c0a503451c562e087148f4b26e45ca47a392fe27241c689a68f432694511838d138d1e7e3cf897d072a26da3cfc391071e25aa3cec97f07220e3c4b6479b8f3623ac477839511fd1e6e47488ed071a23c23ccc9fd10ae04744974795886610b45b4479186e60a023c7c49911911e260e2876f86fa0e8a32fcd310ed1174602e83dc8b6b036c71e458380b604c22bbc42d14a914ce331866f1b5d14ae2658aae8a1b0c6412044eb9a2a119a25ec4530efd12de67589cf0967004c1f1425184a22ffc615824f16790946259825d04a22c1a259cbeb04d22c4a258c4b117da09c458044b184ca099c58f44ab869627ec5df449f888a27ba23cc5330a0a21ba21cc63f104510461a183858c9a18fc4584369822a05fa1a1c8a70c82235213cc39111e909de4c889c1071a27fa0f4c9c3132e0e34504417390fa1074454416f82de277c3268a4482df190431f89d282b7041c338866d0ce633b434986a719c234b40b940cf81ee02660288080812f133425d8506810713343e340099c760022016c4f30939006600c802b0449008630686110ad5002600487b1004218943d9402180421e54320879e804303341d288610042024c015808f0aea00b4259808302b631b427440838966024c047857b0afe15f427484b3019e033423c850f09921f7c2df87e2805b024c04784e70042033406780c5178e097401683a50126024404780831792305460884d50f6e1f0c1c687a88107008406680cf018a2f1c12e802d03d2023c1d28ba700c2024c0468083012e2f445e78b73174a2f3422583f901b6126415a865f1471025e0f480cd074a097401080cf018a2f1c04987a518622ec461784d509320fe43ee84b70fd500b606683a50122023c60b8c330f4a2f4a004c02d0b7e025c0b7802d013213341b480cf0b72179c2e2802b0486002440287f508c21f9a004c00904ee2c82004c09104f2024c601808d011e15442a78009179d09e613c85510a9e304a13ccc450aa6306213bc553169d05be0b785bf005905be06282e2812f025c31485751e561ec204bc02d012e171c1a140999c6e203204bc097019a0e9204bc02d0b72024c04680830122023c1c280970f121ebc40587d310c207a43de8439071a2bd45918acb168a2cbc570827704ea09e406f8449076e06bc083816f0cfa336c208868d013205d204bc02d070a12ac24f80970f9912ae01683850b72127c04b85bf0955025e01685b9019e17b40158245012e1fe2255c0cf0bda201440487ad100617441c88b48893f16e40678f070b7e17a221cc091011e2c9c21c8af8812f154c04b447796b214d45b2402d805a0e163d88369818a00642678080805b0e1401680cd08ee0da440388090f760e8c3e6838f0c4a00640158575148e090c3cd8225162a0944584436988ee0e1401683690aea) (q (ReplayFast.packedGroup 6 0xebc76589b70d650d2622b80931b26035c5b581c509322d5404383491c522d741568c0b16bd08e60f6816516ae03ac0d4806904721acc64389b7027e33c43c483af093237f415d8b5f16d6023c5b780f71b250d86133824d04be2db45ad8b5f081603dc3ed8081003a090c16dc54b1b6e2d941d98319088603dc0b28b5710fa06a4034815507de2da41f286fd190e04fc67884991bfa359416d8b6b038e11546aa418f82ca2d5c0d48067063a110c075897f16b6063c133825f16da2d7c2058db701ee02045b2801d07660fbc121854b0ac60f945b786fd0e020af4643897d1809063e033816516ae06a422180eb12fe2d6c18e83ab071626dc37e89b90d1e33b437486df0d4a201c1b1836103aa2d740fe818f02da021c33e82bd16de090412185691cce152c2b18e6916da2da41fa83b707c9063e0c7869d0dc20ddc31d8398937305945ab81a900ce04fc6788499001637f45b5867d011e071c15782bd16be2dbc07b8d68936f05945ab80eb03521a9c28c81da92ff0c740f6824d057208d435986b1190e33f44bec00b19e125be5ac826716c125b62fb857680930ed4024496b875a076a4a3c37302ed00460da8063064624bc67e8d090d62004411e492f8016003466749258922152c1f68b6700ce349a489c5f31df124460d481ab121f2d4c483c33916c523d60448b6700ce158c5b680d90196032406288f5158203d44068b5716be110c2fb82ab051a098c3fc8cba91eb2d9c2b18b6d01b200f41fc826900ea198433488f50d9e2d7c155828d0bee0b4a47ac80501f22d5c06c80c90d0e1bdc01e854b01122d9c6e487690922004c47a80bf056a0adc5b18b6f0ace15a44878b53093233c44838b6a921f0ce40a58111122123d6030877f0e8a2d4c0d381ab16aa2d8c19c8de691e320145b380f916ae03dc56081a90112018406c80cb01920fdc3b5849917e212445b586610cd61d1439182b716de36242f78d470a1d23be18c8d7c8fc30aac3f047e5892212643f24151836e06b45a98b5702a21ed456048ed805e045447686150c56189c12248ed805e159c12142498dee1a1c1248319067204fc5a9424984922d9c2a5856307d20fe45b648eb888a34aa474c1cd0b6213a428848b38b420a2243ec09300122da45b6815516cd21be2a585530bd617ec5b6480d80d203dc06b47df87ee2dac0a98b5702b22d8406c87df16c60ce45ad825900f2199c33586a70e462032430c745001a08d2406c1ad01b2145c33b87768fbf06b43728805028e050c18c806101b203241d5882510161d145af82b9057a2d6c5b786e70a2e2da40ed880d0d4a1f7c68e4825810e02ec0008b55072e28141b7818502fd1f7e138826516da2d6402e87de903f0364063807917e201cc12c8b59006e2d6c0fa8938902701bc07c834b02d620140a380d9101a2d9c1db8d3907ee20243808b6d0cd601e45f8807304b22d6401b8b5b0fbf15143ef480d81f22d5c06c80cb01922d9470589b107fa198433586ed0e463b1423284d30a26145c2848b6a901706ac157874490130fe413883e51abe01e2373c33916c60cbc5b08337067e20140a1814500d60c64049845701ae03640a98b570dce2d740fe85b11012136c73385671e611b9e1d581ab01120ad433e8cd50dce06146ba839716aa0dbc0bf480983fa16c476685c30509201e04482b519f920162218b66900708d4664807890033b945aa47ff84ca093c5b0832f16b51ff668b8df88fdb01b4559807116b200dc0fa803f006a345c5b242d581da0fbc033844101161c7467e85770fea17dc5b6415580ce110404580eb02aa0fbc5b280511b6e2d7c3fa87f90e8a1a8436387ef02d2118c5b083af05ae0b54129825f05162d6c5ac85451acd055607580670882022c3f68b5f0fea055467e87f983521faa3f6cdb716ca03dc07583b708821fb41f28cf90e3a33342bb47ed881e36dc21e8e0b01ee152c20581691b5a02044598b6116b20074126824316b5055667c8a3902aa1fb45b5415588820edc67c83e51472124435880690ff206ac0d481a716c62d4c5aa808f1bce055418c833916c22d6c2ab8253197e2dbc5ae8d9306fa32ca3fcc7f508820edc67c83e50a9628e424880eb00ce022c3a286790d421b1c38387f916b205a46d687ef16c203240658513075e32d42848b5b09a6094c209846105ad1fe6205816916c20ebc12f88a28fef032c2f547f181160fd45b683ef16ca36dc5af87f50eca2d5c075844300ce06b43a287f08feb0aac15682b116ba2d6c5c88b6e8fe31d945ab8517035a0fbc5b283f516da36dc5af80eb0fe11fce156844300ce03b422c845716d62da4045816516ae06b428b87450fe31a843f7c16916c20ebc0ed47ed89321fae0ab8b528fcf0f942a98b6c8f6b1d940338b5f01da098401e80750cc21bdc66f87b516b60ab40f687b9046a2dbc18c845908ae2dac5b48e27147206dc0d9849116a6379c5aa47b58eca2d7c0768261007a01d433587230cd21b3c33086f70fce152c3f48b6f08b2115c5b58b69147212643da47e996be098407682b10be638cc169828d16b91f9e21f80ed1a722da422b8b6f0be6142e285846a8fcb052c5a947e383fa07d415480f71d811c4e5a9806316c22d74221871301b203d407b8b5716be0ebc0d4825f152d1c4e03482090102101c20584b916ca15245b685350a9e) (ReplayFast.packedGroup 6 0x1e2c5b1832b04cd08060ef8b6f027e07d40b4839883ff08fc0ef8b6f16a603245b3827b0a960dda0efc13f07ce2d4c09f80c9003a08040fa8025010205a420584b9080e099c5b6854908ee2322012cb531582077c0128b5283bf2d5c0df8b6303822dac0dd8b55027e077c121824107ce152c18c8b6f19c2114c15e868f12fe1d0407284bc83bf2d5c0df8b6303762d5409f81ff03fa2d741c4837303be227c326889c804b2b0409f80e3004a2dbc1f381f503fa2d645ae803d00e2198433486870d9e09a45b1849f1ae21dfa134c1a5038a20246fe813a804b2b04071813f034a111c01282690002000c01e865b16b20ac415b865916be0e745ae4269827e009407181a504d201c40058cca84d3018409f81a501c600946798ce316aa0af40e28b6284cf08fc0998b61027e03245b3849916d607345b18975031e2d640fa8cb51b5a0f9c76b423f827e03241238241196e00740408b6702ae05a45a98b5902ca2d8477b818f0972102c5b18b6d0a52073423b878f16d504fe11f8b5302ae04fa11fc267047e04fa133c241003a032409f808103ea099c5ac423f84d2152c11f856316de2d9c13dc0c918f22d9418c816516ae11441d980eb07de1f0c1f28b630dfa07140e68c871bfa28945b5423f847e04cc5b6852d16be09b43de4269819232d41218b59003a0204133c40b16da099c3de413f834a2b0409f8cb51c66091c5ac884516ba0c643ff826516de022415b8b5316c20cac4dc8b57100a039c0dd8dfd0cb504fe1348b6d158201840d280c90a96158c2b28b6f16ce114409f8b530392070c0e581bd16c62d545b58b57057a18e404380e307e619e433f8b651a021d042ef85ef0662090453681eb16ba09ec14582cb07e30b7c5af433181a2033411f87ff066e05243fe8b58827f2b041f8813f16d607340e0833087e32b04064824103ea2d64130839b9d822d7a198c9b916ad04fe5b38499034a0c6409f8c8713b509a656081a501920fc4134827104de2dac5ac8b6116be32dc197832b06520c641988b5316c6127c5ab81bb19322d546fe82e3053633842db8b5d0d121a3c1b986950dd2394c0bb839b16d2134c26d8b6e87cf090c2b183e716cd0fc60e581cd03822d4c24f8b5687cf2db41208319028a2d4c1f3849916d607340e381c116c62d545ab8ce1093e1a3c29686cf0bea2d7a1f3c241028a2d4c5b683190486152c0d2813f0d22321c380866707e22b041fc8077000e0f9a1f8c241028a2db406481650a5a05a45ab8b5f16c20ebc45284b90132228c1f88b64908b2d6413482610eff2db44db8b5e8beb17d43ba44bd908a2d7a18ec49907d100962e6831901920904536824703ea2d745ac8089056e0c7425e802515810c7618c8a6d16ba0adc044824103ea2d645b1831d16c205a4560877f138311445b349b9893e2db456080e316c6069403089b9063232dc536824716b22d742b18b6716de1144403866507ee2fc24dcc49f16da2b040718b630cb22d641308b5f136e2dbc3e18b66936f032468d47c3834a0af4228878b09322dac0e38b551bfa1e46043865a8f17273c67780890cbf003c5ae83eb0a9638ca32cc49f16da2b0407181f5196e32d45b3854b0ac62dbc22883f316ca01742a289e2893f2b04071865904d22d6465b8cb50632152c5b383f9093e2dac0e38b5519c21a4464387010cce197a32cc65916de2b040718b63034a035403087c3063232dc5ac803d048e090453680710a9615a40f58b5d0cc219946558b67056a201c35c878b089e2da45b58c1d038e16843c88b548f872b040718b6707f2127c03c8b6b0cc2071c34387c28cb32b04071865916aa071c5b5849f16cd2496536808916b9127e071849e8cb324940d28ac1010e2d9c2a7845107f219644bf826903ea2d624bfc107010e069433d4925958202dc15b82bd05622d745b18b5f03fa07240e28b5316aa0e745ac803d04d21434679439d996e0e7470c452f81ce28fa25ec1bf039a2d5c25e8b6a804b2d9c00e808107da05945ab81fd16ba2dbc15b8089047e07d4297802f0a96114401283e912fe2d4c0e48ebd0e26159465584a101d62dac0d6892492ff05945ab81a901d6273a012c02f09221c4c5a98025093207345b5413596a612645b5823f1dc500ae26e8e09183900965ac8b5309322dac0f5802b004a007406b845516d204d4560816901022d84205836107322db209ac3b700ce00f469c868b0df204d4329480983fa2d740fa8b59005600944bf88f5101125fe0fe8b5d03ea2d64248802b004a2d9c24c8b6b08b2364c4788e2d01f522de0fe8b5d03ea2d640158025056e2dbc3c488099b262dac24c8b668f130adc5b782ab16be23d447847138392052a36fc32b10122d8234ec3f904ba154c6e5458999e206a40b38b568a5b2d4c0b28b57122203dc5b68009063201b4121854b0c5201f404083ed02d23bdc5b28b670766110c1f286fd190e338409f8cf116aa126407e8b6b006a071c2968c3b101901f65b6804f00a214a40b4805116ca013c23b8b5916c2099c03e83fb116d0ed622083b508290e660b281630be22d7c07b83991dee02621cccb65076616221b1c18f06c62d8a1bbc40b1bd50d8e2a5844304722d6c099834b02ca2d5c43e82431c6600741008712847305945ab80eb00d208e42a585570aa62dbc5b6815516d20d2407b8b5f055a))) (q (ReplayFast.packedGroup 6 0x155c0ac8b610636339411e8ecb0496096400a8b5916be2b041f283ed18f5050e1c182888283050c69b40bb88320dbc45940b7805e02ec120814116de2d9c05b80bb018203f4008831905fa0d242a585630ace178c1cb8b6d0c56044c23f8b530a222dac51286910e020fd418e434981760a7e0178242828302dc15b82b116ba2d7c2db8bc4816f02ec05b8b6f056e2d741588b5f053e3b0a05ec39d028102de05d80fd005e02dc22c845716ce2dac5b480bd048a0c641cc834916a61264512839d991228e21a4c02f017602f4122810f02260cfc19c8b6313ce0d221ccc3f70fe22b0205ec0b716ce115c5b483b708b22dac05d80c101fa00c400d80230052152c2b18b6d07ea0f9437c8695017a0dbc17f8e53072e045c5aa40bd816e152c22b8b6908b22dac5b380bb01fa00bc008828916ba0ad45b183a71aa20c646e38b52816f02ec06080b70062006c0118029005e004406b80bd05122d7415582b516be2d8c4068ac10486152c2b1856711ea2db45b38b590d3232dc5b0831910ee0ce436f8271022e2d4c0038cf316a902f60148023017600c400d802f05fe02f412183978ace25ca05ec03106de03f4008811308fe045c23d8b5308522d545b485ed0a962d9c3cb851116d502ee0118029005e00445ad82bb055a0acc5b78b5f16ba02ec05e82851aaa17a205ecb5b05662d7415c8b63017a0df401880290046006c17f80bb05762dbc01780110b5e0e5c5b5839908f63bfc2548118873323a423f8510872f2d6c1598b5d05762dbc2d88b690b420ae45b180bd06fa2d541b780c101fa1354729869b0e1e07b620c83b716cd02f65ad801105720e8c5b140bb96b60ae45b1801107460aec5b7845716d22d9c1db845916d6008c1598b5d055a2d7c15c8b63018202f405d80fd0062006c014836f05fe0df45aa84d51ca61a5c34d8cf90e1e106476285a116ca36fc5ac81ed002e00f45608db70fe21f9a1c4c1ad11d50dde2d18b5c86930ad45ae4267836a19940318025100e2d7433086f70266002c009874505720abc5ad8b5f06922b041338e32869307f47198a6d0ac614b2198c1b500c6009413482d70cc2199437b868719e2004c5b384430ed2201c2a586d085af009413dc07307ee2d9a134c1b5000e000c01e8cf116b21a4465a870104cf152c11fc76916cd08e622382bd19f908be1328b5880bf2d9c117854f00bd08be5b383b308860fb41f28cf90e3a1ddc2f8805f88162db2015c09300221154406809308aa08bc5b78b6716ca0044560840d0472152c2ab8b5b196a353c75c8b5900be38cc123824316ba00bc01988f100563afc5a94239888608ce01283f2845f11545b38b650022203420685fb002211544068ac1088600946c4854b07e508161d68b7e84032d6c5b381ed1cca1acc64386b108a20aec032816516ae00940b481570ff22d845a98cfd063e25f20e4c1b7035a1eda0dfc16516ae05545b48455012600440df8b5f01ee353c2fd8b5b0aae2dba0dfc54b039207fc0df8b5883ff05a45b08cb504a62d6a0e4c7f50bde05945ab87f90a96110c012806703922d640b48b6102ae32d41d78b5316b60b5c18f86cb0d8e1ac443041c98fea17bc2a5816516ae05545b48443004a019c03481c9037a2d740ff8b6f0aae38cc5ad41ff8b6239820e4c4550126004406b41bf84be1ef20dec089051a32ea0d2c9cf07c500460088b66831f192c3bb41498e461192012c0e701d60522008c02516b601940d280d5088600445a981c90386072c0de8b6316aa2dac5ab82b9010e03ac67e8cf9031e2b041fb88eb0bde07fc1008b6f037e19441f2825d07662db42028b648403063c56083f7004a2d6c032801116a606f45ab80eb0886070c5aa8087034a07245b182b919fa199467c855700e6001c1f241ff804a2d6c0088b5303922d8c15c81a503862d5404381bd16ae03ac0e58b6b00ca063c56083f711d617bc2218cfd19f208042ab81ff16dd080632883e5049e096412e83b316b22d845b68ab716c907fe0088b53037a2d5c07581c316aa021c0d2802516b601940e48b630572072c5b5818f15820fdc47585ef01aa06fe2a585ea831f00443f540d187de3642008c443004a2d6c0d281bf16ae03ac008849916d607340e38b6316aa37f415c83230f2100460df8b5701d6110c0088b63038a2d544d480d1037e2d5c0088b63039a2dac28b844301d61dac560802516b6035415d82b3055a2dbc5ae8b5f031e0fb420383e916ca33e438e846508d61e542f787d8831f00445b181bf16ae110c075876b158200945ad8c7b02d22d645b0824d063e08e2068c01116c607145aa8087039a2dac0df8b57088603ac3b58ac1004a2d6c06480d10a96154c2ab8b6d16de05545b48921046608bc1a44011837e2d5c22180eb0ed62b040128b5b01920ae4008855316da36b45ac818f0f7906fe221802516b605940dd81c1037e2b045aa8b6b16c6039c24c877283bf081414441498e0a2d5a09fc0e507520abc5c3839705160a345ae836f18e10096012813f1582051411f413f829200940de8b5701c601840e58b6b03922d8c09f81a500e219940ef8a6d16ba111440341df828a00920a4c02501a2033401e803f16b22d940fa8243048218a419b81490ff900960128b6703fe2db411f831902ca2d5c0ef8b6f16a6069422882010a5a2d7c07482b10f86) (q (ReplayFast.packedGroup 6 0x45c5ad8323023300545a980b701fa196c05d8b6b00422d5401180290022022c5b4845509be077406b411781762dac0108b55022e045400a8b53016e03f40118029005e00440128119027a2dbc1cb81ed08b2091406b83191a1206d45b188ed02fa077209ec11916ce00545a980fd005e0d4456083f7053e152c1f486fd190e04f41204119804a00845aa8117022a00545a980b701fa00bc17e8ac102ca2d5c0d4835116de0e5c0f6811904890d460108b55022e2d9c00a80310036008c014802f0482090c43b855f16da14b40b18b5e85fb00545a9849101762dac012802116aa02dc07e802f00220bf433d81a9036a2d5c5b1851b0a0e05f60be83a286931164716431d88aa253a17ecb6707ee02ec5b5802116aa00c4008808b00022da4039845509be1084335850908561c8c2898464817700bc17e8b5b0a1a0bf45ad80bb002a2d4c0db8b67093200845aa8117022a02dc07e802f144a1a4438080251a120224045800f16ba2da41f5837d0a963bb412285b30676185218dc54b048502ee5b18b6701fa00545a980bb144a1a443808ced05fa2d6c0db849900c602dc0128d09100e197a05dc2fd01762d6a17ec01516a60bf4191831b16c50bf65b382fd16de155c00a8b53036e126405b80fd004a24bc684431b96ce00845aa801516a602dc07e83191a1a2d740448025036e126467542fd802a2d4c0db8b67093202dc07e802519d607b60108b55006200bc0f6423b8b620a220f6c08901162d745b484570b620a240be842882db34d453383ea804300845ad801516a606bc0438b67016e03f401284431242196c5b5831903d9008601780210485046618c865a804300940108b6d0ac602ec5b38b6f08a200545a98087035e03f405b865a80432d9c221801502da15d401080250ace2d4c0d7808716ce018c05b80fd0062006c0118029005e004433e8c87017628947288b6b09221164288847f10ee0902010c979004215ac3078118845300441d241ed86463b8c5b1417786fa2d7203ac075000a08d20a1c5130a1d050612e87b30f0502ee017850c80cb0c6c05d401596ce01945b782290052008c008801501ae03640a08b5b021e2d5405b855708a2050c5ab81a705f9050e06c811382ca1d946048ac080cb08a401480230022005406b80d902862d8c0a08b5b00ca043c5aa80870226044405b823b0b420c745b48177100a18542d783a516ba0c640f98cbf0d5e1ac4680870719fa0a040b881ec82ef00440a1817716c50c762d681770c2908ee11480290046004400a80d701b2050c5b1814116b6044c088810f016e00c42f685e90a9615742f78b6716da0c745b48383084610ac771831908860fd42338d3d04750c7611480290046004400a80d701b205045ad810f16aa02dc22482fd034e2d5c0b287650ca22b0217ec7af14d508a65b380290046004400a80d702862d8c0a08b5b04522dbc1258b5f101a2b0412c8b61065a35f2114c11102260054014814116b60e745b6855d02862d8c00885eb074a17ec1968b5f04a62d820bbc33d074900560a18b6302822d6c032810f16aa021c08880b7087e009400a817716ce08a45b7845908ae2dac5b481b309aa0e64713867d0e321cfc28a846b047b18f427e422984962d7c3d48ac104b22d841c38cc082ef2d9c0a08b5b004a00545ae843f02862d8c032810f16aa021c05b80fd002205dc5b7845908ae2dac5b481b30cfa19fc3468cc31ca634bc65f417783e610fc0878b55016e39942ab86b70f8e1c040d9823d16d60edc22a8b68802b10fc0a08b5b021e2d5405b80150366069c5b58b5708b205945b78b671582155c3b2865102b3096405dc15916c1005621f80cb02822d6c032810f16aa021c05b867d0cfe33f4340868d19861d0467c870f01762dbc1148b670aae08f400a8e6504962d7c0bb85a1199a176a0bbc0fd006200bc144828506de05dc26985c9084d08f63b487ac8453043c5aa8087016e10fc0a08b5b00ca19f434686810e1e02ec5b78cfd19f22da45b38557076e1ebc1f240bb887e03f4017845908ae2d9c5b58b6909aa394c1db80ba828705045ad8065021e2d540438111016e03f4017838b036208f4012831d0d1a050c21f845908ae1a045b38b6b16d21c3c26a8e53076e0dcc17e841882870c74346823d004a043c5aa81b1071605045ad80870226044405b8029005e00441a4854b0aba2d9c5b6839d074e2d740a183510b4216c45b58b69089e135411443a7836202dc07e803103e60dcc3e38cf702ee112435784d316d2340421485a105010e76008825704ba2d7c4068ac086a3050c2d785b10c2a13a41d34349863a1a3411e8025021e2d540d8838b02822d6c08880fd006200bc402839d06922da41a8814319062d742698946869308f41ce8b67004a043c5aa8087016e06c40a08b5b00ca044408988050d021c3c1db85ed00ca00442d0841909a60e9c30a85af06910e9e2548510873b08f4012810f16aa021c05b81b102822d6c03280310222044c40286810e1e0c74346838b01fa00bc5b5839d16d21354729837316ba050c0f6c5a103d90e765aa835107071394214435180ca16842d8834986a22d7218ec025021e2d540d8814116b6019404380b7100a19f211ec02504790bf62d0814316b908f65b7814116b601940878b55010e02dc0d889c119fa33e433f8cc316ce) (ReplayFast.packedGroup 6 0x44034814316da00240158b6f004a054409e8b5f05c6178406b413d82a200942a58b6700562dbc0a18b6d001201a4008844307ea035c22b813d16d21c741db84fe82a300942a58b6700562dbc0a18b6d001205945ab8069002a03dc5af844307ea05445ad856902aa098c1368b5916c2013c65b81f50652244401a83970ffa0ec41df8b6507ca2da467c82d482ab1fac0a88b5b02862db407b8b5f0bee2d9c1fa844301b200942a5806702ca2d5c0348015035205543ee871d0e421c6467c86cf07ca06f41f48775001e0edc5b28b630e8a2da402888b712710556012802b16de05445ad856701ee2d7c06c80cb0a962d9c0a18b6d02ca2d5c00885130a2e2dac0aa82ab055e2d745b18a6d1c9a0ccc4a5850e82ab06a41fa844300ce055437b8745001e0f920aac5f707ea1d64322858a82a32d9c0a18b6d07ea110c07b8b5f01b2032c012854b001205945ab839d055a0552012cb6702862db4004816516ae00945ad855302a2032c06c80f7073a2d7c156844307ea05560ab8e9314d505465b3814316da00945ad855300562dbc004816516ae01a4008815102aa2d7c0be80d716d2110c1fa8459076e2dac1f28c730eed05565ad814316da0024034801104ae01d406b415182862db42f782e30bee2d7a012c14316da00240b28b5700d200441238e33048632d44888b5d003a2d640a880d701020fb43f180250bde17dc1f8402582ca2d5c0158b6f08b22dac012808916ce019c47582ab1a922d7a0a8c08916ce019c0a18b6d01b203dc5af82ab051a098c22187628057050c5b6802b0a9e2d9a03ec28d05a5017e1588cfc80572d9c0a18b6d02c60fd45af807d005605a463d896f117100ae5b3814316da058c5af83f50be200940b28b57080e2d940de805f19f22dac38e802b02a101f65b3807d02aa101c5b2415596ce17340a1856d00fa2db4004801102c62d7c07b8d4f07ea17c4012816516ae06f402f8cf916d61c7422a81518aee2da203ec14316da058c5af80f700fa02020a1cb6702ca2d5c0aa8b6902ae2d4c00a816d09322dac0a1808716aa068c772414383922d7c3fa815716a6018c0b28b570352009422187450d4205b424c8b6b092205445b7815516d2115c00881430fdd05b60b28b5702ae2d4c01281c916be1fd422181a9139e05b47578cef00260c641f5854b02d2091c5b0831f16b505b60e48b5f0fea055c5a9844302ca2d5c0d48025139e05445b7815516d2115c044800b001e2d7409d83eb0b6233b42a585e70d4a06fc5b585170fdd05460e48b5f16ce05b45ad824b02a107260b28b5710fa07545b781c902d231ec5b08b5916ce055c5a9816d06c208020eac16516ae00440be8b6702aa2da20e4cdb716ca05945ab8b6700be05545b5802b16d105f622b880c82db05945ab815516d2055c0b48b5316c205b467c817d16be07245b281bd0a96054412f81ff16b10726034801500a224e40fa815104be2d620dec44307de35020bec40b088636dc07b8c7b0fb62d945ac831907de0ecc1b0836307c905b60ab8b53081605945ab815516d2024c008816d16be203407b87db05b637b20b6c6a502ca2d5c0ab8b53035205a45b0844300ce009400a82b1075e1fbc67e81d50a2e021c0c2880116d505465b3816516ae0ac42218067004a0544367815702d22d4c5b081a9075e1e4c33f415182ca2d5c4ec83af0f7904f60b28b570886115c22c8b6916d605543f885170fba2db203acb6716b601d45ac813d16de1ee41008ac080eb0ab40338025087e032c00a80110f762dbc22b845916d22dac04583b707320724535867f0e8a33f42a98cc30cc233e45b683e30fca0c6403a8dad158104f615682bf08ae2da422c8b6b0732022c012843f0fe62b0401e87b5147e06b45ab4137857e2dbc22b8b6908b22dac1cc83b7011607ac0338025087e0054008822b03ea07f45ac8b5d05560a340a881bd0cfe33f426185f70d7e33e46f883e307ca16943f28497092612642ac8b5306e2241a08cc1b70372243a08bc27104ca2db45ac8563196903f607e8246822736cc5b540fd996a2d6401e80f916ae018406c891101762d8413280710cca38cc4028b5d100e23c448740bb86320cbc1958b5306622d8a014c25501da3472011c24116ce090c2a583b300462dbc22382328047152c2b18b6d004a110c36f4021835a389a00acb670886008400a8b5680432d9c08b8b5b0eca00a4011811316de02ec5b58b8516be00840b28ac108da154c5b6854b016f17e46c4402182262dbc08b8b5b01762dac0118029002a2d5c0b28b85158209545af401582262dbc0f68025004200545a980b701fa1c5a089c0bb16d600940108b67002a2d4c05b80fd0052004408c8b5f02262d5c0d4876b1582203422a8b69011633aa089c11301762dac011811916be008408b8b5b016e2d9c2ab802902ca387407c8765158211546a482e31c56093c5b485ef0dfe2d643a0829b06ee176a089cb67022e2d6c2ab8025004200545a980b702da06a40898b5682332d9c08b8b5b0aae0094010801516a602dc125816d03522d5c0b287b9158100860128b67002a2d4c248811716b602ec5b5802116aa02dc07e8119035204dc5ab81650a360d24560831d16de2da42ab83b70ed21d9437e8c09190e09642c48b608233046418c813d04522d8a08cc491023104f600a8b530922))))) (q (q (q (ReplayFast.packedGroup 6 0xcec5b0826516b207d4011c0bd00462d92034c06516a6009c06c8025158209041238cb716b209845af80f916ae2d9c09a876a80170bcc18a4003800601d433486cf0cc21bdc35c806516a606bc5aa800d000a2d6c005806b16be01a4199833b16ce01dc5ac807d16ba07f41be8de50b7a3bb203ec02701b237c403e85a10bde17cc6f98b6e80ef009c06380c5002a07d405e8b65063606f2034c00300ea198435c806516a606bc5aa800d000a2d6c005806b16be00446868b5d016e07bc3f04003801a00145ad800b00ca2d4c01380d9004a2b040308ce3000600f432d8b59063232da005c06516a6009c06c8025158200440448087017200040058b5d16aa01c41be86610d0e3364678400580d200340328b53002201dc00281af036e2d545b580750cc2337c7718319074632fc0bb4075804e01945a981a916ae03640128ac100f21d945b3400580ea2d7c034806516a6009c06c8025158201843a28cfd19c621ec33086b1000a01e411b83e116cd01de0328b53004e03640128ac10112021c05c8b5d16aa3ab435a407580d200340328b53004e03640128ac101f22d5c0d486b5063201ac04480870f9501ae0328b53004e03e45ab81a901b2009456080610e8a19840354069801a01945a9802701b2032c06280251582018412a839d049e2d7c5b68b5901f22d5c0d480690e8a33f43308cf900ea001c001865b046208fa034c06516a6009c07c8b570352022404387cd00d101d601380d9004a09ec560400d80ca2d4c01380d9004a2b040308b63036a00345af807716b60c8c2b8825d1b4a2db403a8b5880ef01dc5b18119804a2b0465b8b59007a009c0328b53036a03640308a6d16ba201c33282d6801b01dc0128ac1001a098412a813716b207d45ad400d804e03640128ac100ca2d4c5b181b5001a15c45ad400d80ee0094560800d007a02de65b8b58801b01945a98b63036a00945608061004e0364671807716c601945a98089000200345ae80b716b207dc09b81190cc2337c09e8cb716b504f61918234826f0094560825504822d6a08cc02701b200940388ac0816f01dc0328b5316c600945608261016e2d6c191878c816f249403bcb6300ee02dc5ad41138a360c7205ec1f50ff902de0128ac100ca2d4c18c833080ef0c640328b5316c606d401380d9004a2b0403085711b4a097412a8b5916da2d7c03ac0690e8a196c330800304f501a6013806516a603640128ac10112002c5ae8cf11d92321c5b2866713610196032814700d201dc5ad406996ce01d437b802700d203e45ab8065092203640128ac1002a0fdc2218e2b14720fa45b78b690a96154c5b68c0b16ba0acc37d81ad022501de03a86f7004e01a40328491004a2b0407e854b16ce20147024075804e01a40328025158201d45ad80fd0c4e128c6558241004e01a407c8b5700ca129c5b5851700ea2d6c35080d906720cbc4888b6316c20eac0ed40758cc20094560815900db009c06c8025158201ae5b383f700f101a6012802702a603ea032c02701b2031c062802515820054008814b100a2d9c0328b5f00d22d6c19c832f067e0cdc5b18b6104d61fb433086e50fbe01ac5ac81f50ffa2d9434f83f280d70c6401380cb004a2b04008813f12221d6c5ab406980ca2d7c5b380150022052c01380d901960094560825501f60fdc0f380790cc2143c3ef406596ce0054008814b100a0c6401380d9004a2b041fb806516c60ce41968b5b16c2096403c866119be372c01380cb00d501960138b67002a00440a588050632032c0328b5b00d201ae2ab886f16dd01a601380d9004a2b0415c8da516b203e45ab81ab07ee01841f9814116ca2db4764806916b9019601380f916ae06ac5b3802515820fdc00a80110296201418c80d900c20cbc07e8b610a960eac1f9881316ca2da440f86e70cc219945b786e5104a08e2013c02716cd00a601f83fd00ed009e1cd802716b60ab40128ac104aa03b400887b900ea0fdc2218b6f0ca2152c2a98b6d00522d7404880d700d62d4c05b878700d900a60138b5b004a2b041cd8255055a110c07683f70ca2154c5b6854b0f722dbc03a81f300ca2d8c05e80b716a6367c047809316aa2da41db85ed0052168435e8709050205c420c40b7836e02dc5b540bd804e2d6c0448443004a2b041fb839b055a0954076806d80c232e2032c02716b607cc0448443004a2b041fb839b055a095407680611972009456083f70736009c5ad82ad04aa03b440181b516a6009c0328b5a804f01b41cd80ed004a2b040308011004e2db4004826f0bee100406b843f027a2d9c0b18b6f026e116422b824516d62da418c8119011602f45a9832f06722d844e68b62817b126405e8a3900061c04335802a827b2db45b3854b004a2b04200839b01da058c5b7845716d234e4380866b17e9009e1cd8025158200445b38443027a152c2b185650abe2dbc15885f302860544130826b16b22d843648699196e0cbc2ef85db16c60ca45a985a10c7218540da8b6b0d162da422a84dd004d05460768025158200ac01b8007007e00f43b48b6516b21bfc2a281f50d9e088c14582d2828717cc221802515820fdc07686610cd61bdc391850a827b2d9c1cd82bf004a2b040088cb516b200f4130802b0cd21b3c3f48243026e392203ec2ab00f901a640386b1149d00ae1fb8076804b) (q (ReplayFast.packedGroup 6 0x45c4d7426984d20e3413c898886e71d1c3af884a86e30aac60743638e961b8a048c363068d020e041809085ab020c16a41c9810607220aac08302a90196041806481f7020c07d4005810600121b6c08312390da60418938824b020c09242f781060bda1b1c0830f7d0bfe04182fe86c3020c6ab4355810638721a8c0831c3d0d260418754867f020c6c942178106085a10cc0830431035e04180d6806b020c01a40a78b8616dc053428d851a293219bc649066d0a3614687508673247c51d43378c96274a199c08305aa107c01a42ad89320ab2198c3b3079905b61e4851f02d90c9e0838326865f110c1f1432789a605d205ac0b500e5099e0d681d68107020c133832686570cac5fe432d95022ef2129c25316090cae2ab8c00864f0c9c31d87d4864f020c3e7431d8c2a0dfc5c742b98a3e161c15c431b885e1d9a189c83311c90c0e41485c90d590bf65c5818d17cd0a363628294834b0a345be400f896e003c0d242e389ba1154493429b8a2e0a6a066c0cd0f560e8a16dc441085e119468a80a085b30b6416d8a0706ae229216dc35506a6232a16cc893132a0d7c4bb424183ea29dc0af816906220bc412042d785e20d941a242d588fe11f401a42d3946218f451a42d1888e17cc23542bb81f20b8215cc74d0e061d5c29d8403049e156a15ac45714190ace07683fb12d90ab60688dcf1b5d02460488c80853f021c67a429b888203ac0108d44850307141bd836884b7261c4ce83e1132508de12d8237108d09be28f821104dd09fe631870d185509ee223891284e702241558cfc84e307f46ac8a3884df15ec29d426d86b23a2a134c279137d092e070824a84cf1904323880e806300c400f813084c7261431d898284b708dc41a425181d20b4436681da846f08dc128885884af18ec30b4251872a20da125c42f08821e12124c4b509762aba11fcbbb175a14d45db4237871e0e3442142358c7e27b20a3c611028d08ce15c82b5181d08be3cf87a083bf18340ef422982221c4a0efc61303bd085626084c7155d06fe0d381be816316ec05842018112303206ec0dd151103960728bf483ff111c13f41ed84aa07b20fec4491d1907ce21683b481a3110c06841ef81b62a7a0e1c039180d064e0c38a2a8183064c06041838386060a0f6c2bf1c49079e136827283ab03c45d4419581e2065202fc4df00bd072602c8ca4837f037438541bb895e377a0dac1af1765067e1478bee82fb015c1dc843707b105ee2d88c8c82ef182c76740b18b9202c20b8c5870c420f8428f82310ab505b655487a70e51058e2bf82311871056640d857d10b505561b28a51025632a20a8c05b097d051e75b8346828b0d9c6d141439952368c0958d66816f110c23340a5816e02920a0c1cd033e0e8c0bd84590a2212d4726413f88861daa09ec1a903ad04de04a828f12a904d602d8d8c8233047474e4117871a0e544ef40fd8896380a07dc2f112b21cda063c1090301030608481bb030102f602980ac81770d9c65440b9905a25da05bc25104b612c2052c251096209641268b0c80db0844036830a80fb011406e81891c0205d203bc5c30e2901d60a282f91e0901c6178836502560c4a036cb7b0a7501ae3168f1080cb024c22a8e1a80bf071c4a040278c16184c1a240258b720f02011c1cd0a1d005622281b90e890046074805e801b03ac6d0400580ae24e2001c005063200445ad806516a6000c0138cb716b21e243754005804a008c01380fb00222d6c001806516a6009c06380c5004a2b0400a80fd00d62d8c0068b5d0f120adc5ac8b6f196e07d42b48004801b01ac5b1801116b600340328b53004a2b04011802701b200540fe806916aa33cc01b803d16b21a6414d8a3c80d7009c0088b5b001a01945a980251582000c06080bf01b20af41348b6f00e219841338e9080d338840528de48023000c00882b905662d8c5ae80690ede2d52034c06516a601a45b0831f00060acc5ae8027055a2d7c0068025158203646c58cf3190e00fc01e866716ca2d6403c8ec908022db2034c06b00ca2d4c0128ac10046009c06c806916b2349433186ab007a000c15c8b63055a2d7c1598b5d001a005416e828b042a0c0c0368075063233cc5aa81a31c4101d6319836c80db009c00182b916c62db46be80251582009c06c806916b234943308cdf0006030418c869d16cd01ae0128ac100462d5c01380d900d22d64692866b0e46000c1598b5d05722d8c15d8b6f055a2d7c06080cb002217bc2fd82d916da324c200877708d62dac2898ee31c9a143c193894a80d3000c15c8b63055a2d7c1598b5d05762dbc013800d00ca2d4c0128ac101b2004470c829b06fa0b745aa85fb16da0e94200831919d201e2006c003004e032c0628025158200345ad82ad05760acc1ce824f16be2dbc5ae8b6d16b217ec14d82dc801b000c0608025158200345b182bd16de046405d811716c1003600180c1004a2b04034832b001a08bc5b04023800603040138025158203e45af82ad055e2d6c5b1802300d209840068b588047000c01380f916be0abc5b182ab16ba0ac45b782ad16b6030405f806516a600945608b6700da1984124849109320d245b54003900a000a006c02703ea090c31480c7018a00945608015000b0ccc0114003804e031c062802515820054006800516b6000c034832b0666) (ReplayFast.packedGroup 6 0x5ec60745379aba3082294c1ef162505461ec815108563a945ce4515869a21fa236c72b08d9141e2a283d489ff19940f7445189be24c2210c18b00820404043806708a20ac433e86790d1a19bc0ba809f09a610ac21044f181123662259c82b028111de2f88466887b134c283407180e202021dfc3bf13a110d61fb800287f3055c1a04003800601ca0fdc61503f604541b642d181c601e2106c0670116112467e417385a205cc495820d11f10936126853687e32ce459d84d515e50eae50a83978c7e28a21c5c5fb01490dee2bd851f0ab50d6e2198c7503790a1e06f8272844f1104216877a842f03bc21e40b787de02da0e2c37b195d05b634386f70932113c2598eaa82872234447412b8c9a22c2091ca6d038903ee4518641117d024612480fb0b7e024207dc0fb028604ac0488879042d02461a5812b0c52048c0488abe82472afc26681228257050c770812b086a0d2c0a1812b072e0fc41fc887507560a1c1c5816d0c76191c113416d90ea151431d864702d90a1e0a1834b02560d6c1fc83ab07e211dc1cb8875050e2aaa23bc12b0a8e0fc221ac35b099616fc32143ab875604b40a143f98b8a04aa1f8c47702850eae0a182f106960c420b6c16d1451089e4ff8a29141221644ef822707f227b2143c581050e0eac5294287850e0eae2958f171e320e441f0809b078a2e321cbc21b1b450d6e0958143183e0e0210bc21706b613c2095c0fb02560e3a1adc35f1de1085e46c863b11ad04ae266812a83d313fc4114143872e050a0b6c64704d20eac50483e11725050e0b68143099a0fc20b6c14301f6133446b895706b228820a1caaf069604ac6f08a32825703ec77740918b1a18d2027c04f02ae0242091c1e901f703ec10e816d0f6103ee29484b506b605b410e834b0a2a050c65482170236048c095812d1b4600cc10480fb086a14e42db85c1029b2aac55e814d1e2d050e28a835b05e214c41a58ca90286053c79a45158a7e14a40b6821d041213042658515155514fe1ad84778696368a16ac2d5115d0d6e0b68ee70a52132c0b68501043a14fc294816d0a020874260862f02da08743208287115e084423b84b506b514fe32082870b0e22ba29cc16d157d14a6557816d899a05b225fc4bf0a23237432088ac897f18f432588b082db0d2c0b68ca9097e28cc284c62511c6053c178851082db133c0b64253943a0d6446a416d8c4a0d2c2638a3311c618d425d857504a614240b68529126a0d644e94529879214a44a4895104b32aa41f0861f04b114a61e48359142a2804137c26f1e162aa20b6c8d1118e05b445a45098a12230a129c16f0a720e1455d834b0c4a18d42ba84bb06b214a41294539898e29ca294c21108ed142649f835913e50ae629488d284cb14b4284425f9552096615c872884a718fc50440278c4a009c1a0424d849a09641298b00849b097c1268265162114b632485298c7a235227fc63f103905360a684fe8a2b0e4429585290a2a0a1a295cc37140d14a65298a8f157214562bc847688a729a41e58a7e843b18b410e8515071618b431d8647155e0e3450488ff041e1304555847708a50b4629882d08a13142446e45158b86384a288ccb5068d0cce02883da82f305e4199450d8a2e0c4a285c0331e19142631f88d289ff0f2c24444db813638fa20ec34d08390e2607583888667136c199407d834e01f2273c3cb0a7d136e047809309cd130e2ff83af8b6e39821b4c369075d0b6e07082da828f183c0a34251855e0eb412841178172045c1f083e6897f0d946d144bd8b7e167225bc96917f10b5632088de81f70b5407d430181920c021b9c3730a710fe61e283e117190c561fc85d106290bd61228ed305e90e9632288c282c70f840b14395803a02aa1c0c4cd146507a60f4864b0c9a2a820f4ca130c92287a015c03d005507161c083a5070207141c340b983d202e41ca882d13650e46513864115710a1e31d8286871f0e9c278427784ee1aec1c7839112cd12c62a2859a8957128c58944a9895215442a98c60895330942a78c2c89470fdc612449f80b60f6a135c54504d50c8e2558bbf17720c8c614426b8e220f6a12cc26b04ca09645f44003807600e4001449781c6076a249c90d092511ee23d8e8689272cf41fb8c5e88ff1d4c392447d90d218f4435447b9cfe3a8223bc3c912762aa2236c6010911114e2658268885316fc709441d84223cda17bc2f7061d0cd612a8c4685a310740b9820f11c103b607682d0833f036c0cf412f81d604ba09fc0e3027d077e1bc81de84530cd4114442780c227c220fc45911d109ee158827a82b706c40ad43fb83ee28f209bc2bf026d0766074880a801b06b4006412f835a0762092c125025d0fe602d83dc87e316fc55f43eb9922218a156cbe516f22f845f182ad17550f9e3ce87a2825f0c3c18b812f05ed0f3641788b106ae2612016c46f00590c1e173811d060d0f0636986db0c390efe3208a40876b222c31f8882875f0b54271438b8716384a1d5c647044e3bea1c5c5bf07150ea62778aa6874f191c778439d8c7628a2111c033003e088a013c0271d6d0e6e064892c873318b429543978c5a25921c6c63b0c8e22c21c5c63b0c8e22c42c28a228707073406b437788b2035a10bc2f11c860d9410b830e86730ce451b42798a0609a631d864713bd045e134897104d2))) (q (ReplayFast.packedGroup 6 0x17cc2fb8c2d185610146c4854b0aba34e42468ddf184d05ee1d687c103b105e60798c1b01de2c4c61284430a92036401f817907e601cc2a586610cd61994391817b0bde17cc0c1cd89185905ee37b80d1092203c45ee80f31836110c033854901b215dc2358c270a26017c5e58087034e07640088273184230b42a78c0e82f303bc5898c25078603cc60d84430a9230ac206847907fe19ac3918d070fb903f6223847681db144c1cd4007800e028e61280c9019630a428b8bdd06922e0407a8b13007203e460d85490146309c07e842b08c210cc0768c23185a0ee472e82b1084605e452f81ed1b6a09320bcc4331846306c1458293051e026c5f58c0f00ba07dc76381790a8a11e42ff882081fb028c61380c90196145c5ee83491702021407a8b1300c203e460d84450a9203f41458293051e2fac607817b191a30b42d082b10be609ec3c084f70bba1c8207ec0c90196145c5ee8349170203d4589803900c203e460d84450a9203643b386710cea33e433287230abe070c01484670bde0b143c284f501a20fa4611854b0a8a10142cc40a38a2e2f7407c8c1b0192032c1a48b8101ea2c4c2228549076e10bc051831b0ce219b467c86ed147213bc20940a3885e152406c828b05260a3c5f58c0f191a168420a87090dda199438c81c30596119a003cc29088a152461280071702028c5ee80f501f22c4c60d80390042309c217855b05b60b046b1402181ea2c4c01c80f918360084222854901b203b42328d630e360934337876705160a3c29c40ed81f2306c07a8b13088a1524065842b086608f46118c0f0772108c2d080ed09fe1af2076c28f05560ee4033827d1be207ac5f5836d01da0a1c0d981b71796043c5d740ed8cca36d42af40a38042021403384450a92036406581ad01460e240068cfd0cf21c640f38d0108ca2c4c215842f086603dc6138c23183601442fb8c2b08120f62051c021088a15240768b1301ee306c15782ab1842303c0f9871d0e3633e4383866f0146309c1db842f147203f420984991796134c5d7837d0305028e06c85b1047a275c5f581f7191a08ec145837d0ac6028a11ec42b08660ad41dc8c2283e7152406c846508d61f74215842f0bde30ac2b08c2681db06b4222854901b2032c0f3871d0e7a1194235842b085e10cc6138c231cba134c11e4021888a152406c8c2d0042306c07b8b1301da309c217826108c903b66168021183603dc58980f917ba019c2a480ed03e61ddc130c1e70e3907ce0108c1b01f22f740d680f7162611142a480d9019617542eb835b1846079c38e873d08ca13f421584d31cb9079e2a484fe81db2c4c5ee80850a920034015c66103dd008604280670a920ac42f980ed07121c745ee866501ea14a2003cc2500ce30a42a480f301e2306c5ee8007184e022c0108c2d056217cc1c44021984e0edc0788bdd01e6306c0778b1300ce30a42a485cd00560084611402b888a00fc113842d1ac61c7438d829b03ce0984379870705560f3c1b981f28043309c04580f117ba06b40798c1b01de2c4c03385490042303c155868b0712152c2f787f68043015c61380f117ba03cc60d80ef004200a41508c8d0b723b1a014cb13049a00ac5f54021835a019c222854901b21984333866b00421a9c391854708d5001e0788bdd035a03cc60d8067088a152406c80070cc219ac33286f70e4609cc2b2846501da303c1d8842b056a30b2003c0f117ba06b40798c1b00ce11142a480d90052119423587dd01da10ac2f78c2b185a15846078273000e33e42b24561856a3b342b08e4e800f03c45ee80ef162615240038c3e8acb15240798c1b01da30b422280d908d617bc0778b130ed2152c3fb402981e22f740778b130a92036438e8cf9000203cc60d80ef1626032c15882ab185a303c2d8802908460ec46908768805303cc60d82ab181e0ac461680ef162602a421b817b18460934014456383122f2a2afc1ed03850006030871d0e321994006800100e5156e589803900c2306c04284450a92036421782db08ca358c145828f0e320934607829f002a385c5e5837d1841155e5ce8109184d15261f680d90956309407b80ef01ea019c22183ef07ea306c5c08bdd184630ac04281510cde010c61682b10aa5010e07b8c1b00ce110c07a8bdd01de2e0404281510cda076461086750e461bb435c866f00a203642a480431852155c61383b703fa105426985a11c9a2dd42898d4a8aaf03dc60d80f517ba03bc5c0808503b2308406c854f181e0aac2a9c679035215460ab8bae808703dc60d80ef1702014407a8bdd02a219b435c85490cea1c8c22180d90a2e06b423485ef0085153e2d881df0fa615747304549819610ac2178c2707b30ee415a842307b2303c2d085451be22faa0a8c05109ae10ac2178c27077205441eb848f1739135e752813982be2e72021c05101de2e0404280f517ba03dc60d844300ce010c61383b902be055c5ce8baf01fe0544338866d19da076409c8eab18420c647718c2882a305444f0854517d5010e2218067076e03bc5c0842f01ea2f7407b8c1b01b2135c5f5804313ae0a4c33686730cea1e1437686a70e4610542d08b751852145c63e8547858e076a26bc54502be055c2cf8b9d175e131c0c680411d4a03fc26b86710a161a146d3453f9d8e303a084c18503122f2c0848eb08a73) (q (ReplayFast.packedGroup 6 0x1a9c03e8bcb0052251450281d71702144c07983011836134c1d681751842041c034402980522e040028179184501f60028c2300fe2c4c61e86610dda03b400380c9022a0604772807c80530014611803100fe2c4c61e86610dda03b45ee8007019206240148bcb184e04540c084d31d8901fe0188bdd01de2e0403f818d027101fe0028c2301de2e040768007001e00c45ee80a9128a19b4349807f04520a040ee8baf064e2f2a03fc0f701da00c42a4807f021103b60c28005184603b45898d9d02f22e02076c185000a308c003800f00622f74054854901b203dc0778c1b170210cc4a286730cea1a9c39181ff185a12cc29b4005800e003c0188bdd0152152406c8005162603dc077805118362e040428407184a019c22180ed0222057c5ce819b0082011404e866d02f61d1461082b1028230b2088c03117ba0014589805101de2e04076840701ee306c00780070c2218342a480c9021208a41408baf179634ec0a88c2b0ade056442d80d3075e12a2084cc1b17ba212461040ed800e03240c28189031a2f2c5ce8db9091e3baa054c1ab03523084034c229175d00a60c680a8800b00c45ee8111175e06a40378061000e0364612844303ee03cc02b8c1b005219941398c0f040601a40458087184e2f2c08a800480d3001c037803117ba30940fb80f3183601840888baf0352110c06c8057005219941398c0f0406003c30980c901da30840088c2d03be0de420f811507be01a2014c06f000e152406c80730052042401d81f90a8a08ea076c06f00622f7461281f701e6306c2218111175e06a4030800f075a076435080ed092d0446037806100622f7400780070a92036406482290222052c61082fb029e2e7401d8073184a198422181f701e6001460d8c2701160762018c1b5184603140658355183603241a48b8101ea2c4c003860d0c2615240f786610d7200c4215842f184e0ee422888f3179616840db876d03162e74085805b006a07241018beb1be2303a0dbc007018a0a2c149828f17d6303c0fc805d05fe0a0a018c54903de198c3378039000e183430980d9018a16d44eb809f05160a3c0228beb030a303c5e581f900ba35ec141818b05fe0f4c1798031173906d606280cb06aa306c0648349170203d458980070c1a184c2a480d9086606d45e58d9d0b6a062c1458293173a2fac0858059039235ec1d885311d0106d606480cb06922e0421980c506aa306c07a8b130a9201142da407d89a601f2022c0070c221834309828b051e06d2007c491001e308c0228b13187a198437b80d1184901f67628c26808b30940078c2301de2e0402284330922034437c87070cde01f2007c00f088630920dac31d181d0426589854903de0b445c080f308f1003e2488007036e129c6128baf001e2c4c08489db17ba321c0da8bcb03c20a02007cc25000e152406c80c901ee03d460d8bdd0352003c1558c0f06f20e8a0dbc491000e184430686130a92032c0628c21036e2e040f98bdd01ea0d545898c1b055e00ac0d88bcb184a07bc33086f7065e28e41d88c2708a207ec215826080572c4c03080850a9203643a2802a847708941868b9c83e73084248854901b206ac0848b1301ee306c15784a7184a003c5d741b781de03c45898bdd021307cc61240c78882309a054c109173901f60778b8101ea2f747528b9d01b2032404f81b7030a06242698043818e2f2a003c007184a02a45c0823b0086308c21980f517ba03dc60d854900fa30b413d81fe80fb019c221843304d630842a480d900fa39340ee85130922119463980d084d703d45ee80f7183602140ec866d09ad01f6219854909a601f45e584df184e09c4248827c80fb10cc07a8bdd00fa040409c4043847603d45ee80f7183602a45c08085184a110c033800701b2032c0288407008610ac2178c2707722e5c22883d709a62f2c24781a7173a064c210868d185a19f411e8370808708ec20380f7183602a45c08c250886152406c826b17d6275c33a872303fe119c61685f7008630aa135c23b01522e0461280070a9209ac13ec0f517ba110c2a480d90736144c232827b8e3619bc26b426b880e014425284a10c2a150c6c684ad04f108ee0548b81184a2c4c11d84430a9203640f78e7d0cd5098660d8beb0052257c4eb423b818a032c0038c25015207dc5ee835518362c4c5c08549085610bc2198c2718460ee411d86650abe36d4014423b8856001c0548b81085e309c2198c23077211445e58a6105c603140658c2503ee2f741aa8c1b0886019c71684a5094e18545d785ad035e396461641f797022c4c221854901b2079c352871d01ca308c28c8465037e10ac21781d197962e6c61341b781b20324752809f03fa155a072c443086639ea054cc25000e152406c80ef01e62c4c60d81791846015c0db802900e6039401d8c2b173a10142478507015209aa0dbc007184a03bc58980f117ba07cc0bc8c2301e6306c221854901b2032c33086690cd61b3c39181b708ce11ac215851303a211e43ba8023184107ce24884a703db04fc5d741d18a261bdc35c805701e22f740798c1b01de152406c840501a607b461681d1184e05f42a284290b26093445e41d185621bdc0338ab117b616dc2a581d10bb2277a0f6c54901960f64613839b092228e20dbc6f7000e03bc0bc8c2301e6306c5898c250bde) (ReplayFast.packedGroup 6 0xcfc610402182be2c4c0ae8bdd029e2ebc0d480eb002a12e409f8499185200c402d8405007e2f2c04383ed020e30ac1e184950936133c010800500b20b4433086f70d0e33841538beb007a01bc613843707722e5c26e80251c9501be1db8ab1084e15341778607074a2312034cb130cca07bc03c8b8108f2016668980a4807f30ac5898061002a0fb402f81c7184e00fc33281ef00f22e0423c80a5032e341201fc0090886001438e820d01ae116461680fd09e20ac4215842f181e306c7118b808063053c5d7815d17ba057c589844301d600541f680051846103401f8c3d07660fcc2ba86610cc619ac33286870e4603945c080311796065c31b85c9017900c609f8495093606a403080eb010e041c670865305de14943b885590dba08e4192401580620052021c005085602f42198b8080630164002815f1626038c0218c23006230f4335872300d202f42158c25066e02da034cc23187a19ac39180e317020394612405982be2c4c0218c23030a01646ce8b8080b300c40c281cf000a065c5e58077010e069c069815f01d600145898061007e30f450286610cce1a9c0eb845b0e8a0b1c60d82a505c1011617383c1145d010e034842b004201140ae8bdd029e2ebc0d4815f1626038c2688c250956110c09f84991852010c24f83bb077a0ee404b8c2709a613a42dd81fd038e1bb4287871908b2119c61685731495010e612844301c613442df80d300b215142c68beb17e2198433186650dee1bb43378043184e377c02f8b8101ba2f2a021c3b7041a2ac420a85d50b42010a034c15f16260084022815d17ba038c0a78baf09a23094033805b0786046c4d083d507620ee4613808b089212ac09f84990936125461485bf01a60ce424587250e6a0164283863117d636a401e8bf105ca198433186070dee1bb40f887690ca6148c08384d90831016661585f1185a11644f48d88808b3094248815f162605740a781ed17b9010e2f28c2c8043010c21580208087123c61180310906057c589803f187a198c3788331184900c61fe802b82be2c4a014c6a70a32075a010cc25091e308c241800507de0ecc094815f017a2c4c5c0803f187a10cc73a8662801f0384275809e800f054c5d7400580522e040778b1300c203cc60d8005185200845ee81ad0a2e003c22280070a9203640648031181e00ac14582a1049a0b4412886610cce19ac61086a70e4607140ed877717960b1c14f403180c206b428b844501120aac100827307121a9c33281db059e0b42015c029170203bc589806101e6306c0028c2900422f740d68517088a001c308860d0c2603641018283063a0de45e58c21010e0812014c005185200845ee81ad0a2e11142a480d90052119438f86a703ae00ac5ce802117ba003c06481850312010a014c4330052308a015c005185200845ee8517088a152406c8041031a01f461180290b96027a014c00f019610ac2178e5d184d00860028c29000e032c064834901f22e0460d8021173a00a434b802b05160a3c0228c0f179606cc1018283031604046bb402b805219c406480cb06922e0407a8b130072003c06c8daf063602846118c2708563972014c0c901960d245c080f503ce2c4a010c0c901960d245c080f5162600e407c800f000a30a4003860d0c261524062810b01822f2c0d98021005207e418681c9076200ac23c8225043e14c42a2828b184610cc6d786f5079d00ae003802903f2032406583491702021407a8b13007203e460d8005185211142a481c30a5e198c15782b1055619bc6108c2d181e077c1bc82830b620a2c18d8c268053032406583491702021407a8b13007203e460d8005185211142a480d9049a2fac0e1852f0526198c15882ab0cde30b4607831b014208f4613402181f2306c06480cb06922e0407a8b130a92016402d824d17d6308c0e182930a6500560ae8bdc801f0014003861309a613940078185000a30a4222800701920454140817f18420dfc0dc8c0f002a2e0407780f301e22c4c60d8bdd0402145c1d686a7092d0056003800f030a0a046108115019205fc1bf8c0f000a30a40dc844501b2005460d80f7162601840f38806802b001c0078185022a03240bf837f181e02241408c210466001461481b901b20afc1478021162603d45ee8517002a25aa010c0051852111400386110c1a184c2a480d900de018401c852f04961e141268c27086607ec611400f801e0014051400f80522f7407c80f5001e2e040028c29005602fc2ad8c250042309a015c0d90a9200146148445001e2e040148bdd01ea2c4c07c8c1b0062001c27d849100fe2ebc1148c21055e00aa018c0390e7a1cec39f86650cde1c7c0e1809d059611aa014c0051852111400380d90a2e06b40348c2100622ebc014807f800a27e203ec4330b962512034c005185206b428b800f170203640eb8015800a30a40d68517010a11142a480d90d421aa439c872309fa1ddc23286390bde10bc6168df3184e16c4119874500ce3092007c00518521114003854901b203bc07980f11626306c5ee80610a2e003c0188c21075a0abc09786a102f6005426587c8806306b41148491005313ec3a186a903ad003e0028c2901e22f7428b854901b22ebc09e86a102da3092002c0070a920364007803117ba02a40028c2300fe2c4c61e803f0cc2198c33386930cde)))) (q (q (ReplayFast.packedGroup 6 0xe541424051802a001c018819c80830fbc221806701d6030c3248cd68063006c00280930002071c06b40018026000c61183ef0886001c5ee80eb085630a402081ad0a2e075c23281850e3a000467c80311625006e009800318460fbc221800717ba03ac2158015173a115420d8c29008206b428b81d708ca06140c38719179605b47848bae8027001c5ee8003184600545ce800501d6004c06a843f08aa115c6128c29008230b41f781ad0a2e075c0c28187105202b45e58b13003630f41f98001030219843bb84d30e72174c27e4013800e2f740018c23002a2e7402880130922129c6128baf08860fbc6c8804b99122712009cc2500a2001c00a8013162620a4025819d0b7a137c21240138886000c61183b300ce004c02884ed000e2f740758015173a011c2078c3d07e6198437b869301a2187c02c851300be2f2c0438101034e061c34181751ae6193c634847305d2149464b40598006308c61e86670d4e01440038bdd01d6024c002807701ad01460038bdd01d6000c6118c29035a145c02081d703b606144148b1307fa00040c74041984a000c61186a50cca30f45898cf9185200c603c80d08027000c61183ef1849001e6128013000d00ae2158e228027004c0018c2302ca2c4c61e86610d0e00147558064802700545ce80ff000d000e00a8b9d00562e040098c25001e03840c6818b17ba2f2c0b28b130956000c3308153175e05b40898c2880570ee421b8057005600c426283dc8063001421b85c71c6100ae00284371c62171c0be4025802a2e74010c18d001f00545ce800f014600840808bcb011e009402e8051162600ac60d8031185611e420085f71062208445d828b051e36c460783d1024a3462018c02b1836014458980a3004a01742a284ab0eda0a2c147853e80570144255805100560a2c58980a3002a2e7401081011796003c0208031085610bc61383b908a230a405082bb17b90146051802500ba0142012c0a3013a0092028c005080e0202012c00f004a00ae58984ab0ed90096145800505be0092010c015173a01040288b130042309c21784ab006100860288b130146038400a8b9d0082025461284ab086a00c4330866b0d0e1c8c0108bdd00c600ac6148eab000d00ae00a80e1012a004c61284350cd61c8c22183b90126146c015805f00b1018e5ee8013184a11840448c2908aa38b2010c0a30a320082028c0a30786038400a8b9d00a2101c0b28bdd02ae2ebc6128063184e0ee404f80130109027e0d480410d4604842158ea6810b024c00780e10a26145c614845500be2f2c042845d08c2034a042c015173a0104002809f02b60e0c61040638886018c0708041010a10bc1db809f1b0e19c4336868519da005c376811f138a0bac20a84950936149c30340a381c2308c6ce8945162619cc353816502ae2f745d785190279016626980591795003e0078c24812f05945ee400f8bde00545ce80410886025c611843307de003a04bc097013b00142038098812f17bc0708015173a01045898d9d184612ac0f780310cc219ac215842f0d261c8c613809300263094221846b0a260224614805f172e2f2c269819300b22f72044c77702da001c5ee402596262fac60d824d03c9004e2488093000a00941f68407080a30945898c2b03de110c33086f707c60fa400984a9012e115c5d784a7185202846b58bdc804b022458984af004902260708089184a110c00a8b9d0082124403986610dee0f8c0098097175e129c61480a1013a2f72050c015173a063428b8020813b1244612808901c200545ce804100e6110c33086f707c6004c003809793b6321c002813f1d562f74032c065185100966ef8b8101120ee46128443092201441eb842b002a2e740b2815717ba2ebc75281a9004a19b2044c3b9092200545ce83ed095601440dd8165095e0f5c5c08bdd02ae10ac7528baf0ce233b44e24059802a2e740c581010cc2198c349866f02ea00545ce818b000a06cc0d88c29184211541b0835100b101fe0748d5c80fb2ebc07f8eaa80f312642a84077802a2e740e581c1038e2ebc5ee8bcb030e04f2037c1651625010e61e8d29044d00e610c8130805711544988e5f08562e040708464802b00540af8b130a26309402184ab0886039c01c8c23091e00ac21584650e3a19940f7843b170100ae01c8c2301ce00ac00a8513000a2ea44d08b81077207bc613866b085e0522021c4cb002900e601580150a26010c61e8d290ef500ae00a8513030a00e45c08199032e2f745e581a700de308c07581d70d4a199461e802a80df00ac01c8b8103322f740cb8bcb034e0054289818501d6075c3528665000a128c5f882a717d500fe2158437018e119201cc015030a144c01c8c2302be2c4c01f8bdd0956008606d81ef0042199c61486a704cd0166607819f183500fe0f18014807b06bc34386930e8a33846ff839306320dbc1cf8c208073057c0c28d9d162500c60f780db1b35009637b868707c6004c09d402181d600e40f786630cce19bc353809f1c0e06fc21581d0800306b4075871d0e3e000433286a703de01e45f8849717020b0c5f58d0518350056612815d17ba053c5d781a902be2c4c03080eb002a12e41f68443027e1264614803100b610146158009007e2f2c04380690d4a33f40088c1b00422e0428c81be8023001400882af185a) (q (ReplayFast.packedGroup 6 0x5e0af801700f603d45f380f718961df45c58ba3006e0bf44ea86730d4e014c6288157177623bc6e2403798962e2c145829318820fec5ff4017810201343be80171746059417e401798be020c04c8c590766019c040804d1746339c5ff80370efa2e2c219894507de19c407d86f3079e055c11f820b01fe005a042c297149901c66738070805300a405940838106191c0424087865223ea042c0830c761f5a041c0830fa219044084083899a3c4c3e486410ff501fe03f839106ce051405d850900fe0e041c8407f8c8e0e5c50a839d099a0e4203ec2f3024501e65528231133d000e00d800280ef187c3108898801f003c4ad40738a8a3832037c231069e0002036ca8d134e29e446d846f069e3cca034c873023a29e201ec03d10cd01961e4825e80c7245c08e883c80c31904501405f8462262a02ec2cf0592242202cc2f50001015e108830b00da11b436b405584221d2201cc03905ed01161a6804480a706ac03f40518c12051a025c09105b101260488416808f02441e640438c8225c2020c04101222254499888280830244494897b06b2245201fc2130a420ba413a8d0f14fa1de436a86d3008e1b0c3b086e11daa0a542d485ab1b06037c0c58431057a11340d88cfe807b0474539403b86d6217201acb2d0c662cc2018c335166500ae3938a688053014c02a800a804b12a413f40098012226a010c2470001006e127832a802b205418981d302e5004e048816080231384637400f923608c4444400d823a2192004c63f1129001e4d683531469001644388ab069a2262001c9f5167d00060018bdd02a60004001809680032ebc6128001184e00545ce8b13007600142558007147100165898005175e30942488499185212ac0018bdd0a36070400a8b9d007600046138c25076e112407380730cc219ac37b86ed0e462ac40fe841508ce173c2698923185900160028bae800f1bf43808c870cd602d449b400588560004613800317ba0014217842d1702308c02b81d51c6206540c28bcb000e039c0374007835e00545ce80ff184a000c5ee8001184e001c3448ced0d2a08340ba84d5185207041a48459185a0ac415b8c1b053a303a003c015173a03fc0008c27184a1124033800317ba022c7558c290382059458984ab007601cc01e8660800700545ce8005000606b401280eb0a2e2e040088c23000e10ac5d4818503ae1a946768c25001201f2003c0251702001c0068061001d0036001851701d60004613844b035a022c009800d0cba1a8433b401380262ebc00d8009984a00240ab84aa8013000461383b70cca33e40758015173a0cbc00488a11625006e0128b810022308c02b808d0006145c07581ad09da00046138015173a0014352871d03ae076c63e8185030e0b1c0558bcb18360a74151810f1e120da410384e28027000c28b80eb035a004c00d8ced0d4a19da00dc015173a03fc00d8002802700545ce80ff0006145c0758001184e112c23480130e39006e7558c24802730946768eaa8023001c0128b810006145c0008c270086003a003cc2507da00440038c228023000461383b70006145c075844b085a010c2328b130e3a002467c832e800f0fb40128b810006145c07581ad000a101c20280690d4a1c7400381d6801301e40014007830a00fc5d440039852000c003802509561df45c04007802a2e746148013162600ec07180730cd61c8c33086930d0e19940038001184e30942248067011600945c0805700122ebc07f81a919e21d1400881c7039a2f2c61083931ae500266148007004a2e0402b808d000600241df8c250002309c22483b7002a2e740098b130076038c03986610dee0f9430f866b0e461994033808b000a072c00881a7015206ac5e58c21021e379c19f833d185a345c2aa803503d6193c08181050e6611d2008c08d0002309c22483b70dee0f94033808b000a1d1400880d71836116461684f10baa303c01584668027001c00180050131003e3be8b12800f00046138c2508920edc0048c230026001c38d8663001e0f94033808b187a03ac2bb8b130aa617bc2a585d50305004e6118001184e30942248015173a144c075842d00861194589871b0e3e19bc3538ea517020c0c0c28157027a2eba007c0090002309c61284490df233e438e80070a2603ac2168464800f00046138707000d00266128001184e00540078b9c800730940008c27002a2e741f680090996000c007c491094e28e40258bae80130fb40008c27184a0edc2248067002a2e740028407080a2c4c61580eb007601cc00480690cc21a9437b83e509520cfc61081ab100e303c041851900ed000e6118001184e000c2058b13187a19843768007887a3b12001cc230002309c21680eb07da309461580031796071c00380b70e3a1c6c67c8707037a3b1425484d31245001e00480050be20ddc616400380120004613842d01d600545ce8047076e1124033808b000a04040c3800f1702001c15980fd0006306c6168beb067e012429a8c210dde02bc66e864f0b42303c0f5829d0509001e0c381a701d600a438f40038002309c2168005016e0acc2f78c1b05460b7a000c015173a001c5ee800100422e02000cc25000e2f74009842b002a2e740018c2300622f2c04381a7030e010402880010036024c00280d7039a308415e8233055e30b460d85b1053a) (ReplayFast.packedGroup 6 0x36406480130c62057c266839b0622002c266815f004a055c3be80090742184c6dc8e5700862ddc0358323065a113c0f4800700022f545ef8bb5045a1952035c02500120e8441c883b1032210c003806a808700240128143046e001c03f40138016057c4828ca100150026005836b127a00ac021815f00160dac009802500fa01c40398085010e002407d8c5e810f020c5e14085810630e2039c00b06d6004c012807d167a2c7c0048aea80e303ac077800b06d6009403e8b3716322b94004c31f001100ae266800a8053001c00080fb011d004e0058633127a057c179830f0c62004c07c802900161334004402980160bcc1a5830f127a18c4009802500fa057c0a780290056020c61a831f178100ae571831f162d00a61a5893d029e057c012807d01e203b4572831f1631002600380250011004e247807280172abc2608abf005600a40058ee71556190403885bf0a021cb41c786d900262ab405080a7019a02d404a40138b7e0e3c1368012805700a4005803f01763ba401580c10492031c237861b0b7e0e3c038872513ee148405b407184923244063402b807e0284124809308de02f40058ee9005216fc1c780a70426030c79080d3091100a65558aaf0b7e0e3c265808c8017170c2e08013013e00ac2df838f011601c405f80bd01660f2c04d820f0492031c30d846f010a00a417985b7157a032c2908a4d02361d1c005893d0cae088c6478087198a0c546f3826317060c845b84085841e026c0608085016f16dc55e408584ea0212038c6410057027c0098cb10eba00ac04d8a1b01760b242df838f00e2033c26d82990d8218046ec409f8026041404f802b017632c450d80b7059216fc1c780710b6e0a3455e409f8b7e2aac1c78107020a0c6412b80cd0c82031406885b701820f2c55e82ed013d041e3208ee104c504162df80a68207038c24e410198ee05aa07fc3f1010631745ec84d518b503f603084f9075103ee0778083167903e60798b350106314a079c0f101da2cda043c08700f9029e1c780a7157d02d605a811d0eb902be07980af01d2225a079c89901ce268a023c403008d03c61f7804681df0fd402340ed87fa011a075c401008d03a62bf804681cf161c02340e588c6011a071c3e1008d0386269848080a7139402940df89d2014a06ec0070a09006e003801a8063001c01840db800e12da01ec03d1575016e31f805a81af224c1a6888081ab193404940d38a7a1cb4301830881a3083c00940a988ba011a038c0a900e1033e0548452819b02a42c040cb81520532063c0a90a5503160548f16818702a43cc40c1815226f205fc0a913d502f605488fc817702a451a40b78152272a05ac0a912c502ce0548856815f15e4023404f8482013a056c2c9130102ae1f5885e815310a410e83a681470f1402340a18b862afa04fc36306e902767378052812f315c62a84d517ad0256109830a81273444266835d140d023e0038c5f04ba2cda035c4f3189d019622f804680a7014c0358064808b08c4022408d8792011a029c64100a5018e031898e8117190401f408994ea0474436408387ee011a03fc15f02ca1df43d24047808e09e200bc169002d00de4aa8037034a2e22038c8df041e2ad2036c12b11a901a600383850081016e02d895c809f05a4027406180c22a3202dc06900d9012e5248597004900fe77a84cd14e500e6041803e804b00e40128047899a05ba01cc0250a0609a4012c3650122009423d8071007209040af893d19660fe201ccdd702be0094048847a804b00941b282f1029e0c42012c025007232cc038809106ca011c3148625092612f42cd403986ca0d0402386290c4a0bc4048830f096209042494025808e18a41b28039004a090c1a04025808e18943148365190a12c403f8091067600940258071019e130c3fb404b86ca02442494039806600e2023c36505e20b5c1a380cd008e321468b81f502a9011e16b836505e232cc668807102d604b402d81351a2e17141eb4039805e00743d583651dc2327449e803907b5004e1c682d4800f001c1a98357008e004c169404780260e02021c14f1279004e00984cb0085004e0098191000e0d5c1a9801313ba27f40238013009616fc003835706a628842c3851d0b6e28b2023c4b500872abc009c5bf099a3bbc1a584cd078e001c1a983ab0976133400383531a22001c26684c706a629ec00384cd099e05bc0b8847f1551001e021801306be001c048839912e1010e26780070122010c4c44007800e011c31d8012808f133404440078112024402384cd000d02260468089012226ac2df8091011602342638991069602244d583c7134e269425d83c904b2265a046c08b01120fb4048834b098e18fc4cf8a73078e267430c85bf133612ec1e4899304b6097a045c0130c76011c00940898122192442940678c7e2692032ca0f099a014c31f8a0a80a728440358a9d00ca014c52140659e1e019431184c714e202242c785bf102e2a4c0338a1081132a6c266808a80cb2a540448a9309762a0c26383e10c3e23340328a7081132a5446680891536164c23884bb048e26640b18a828117192454840898c962842029c4c900a501ee1b5805880cf253478888cd099e290c1e480671332238c25d8a9504de2a0a033c8cd0b0e08444a185b71531014e3268a90806f255409b829117e5))) (q (ReplayFast.packedGroup 6 0x24400680f9009a085442883d48007000c10a804d000202840ab81650efa057c028800505f201d40538347068a37b471982431c92008c017803301ee038404e8007001217141994009842e00441c340078002024401b82a9042a013400488e7000e0ab42df804b002a03c45fe40058002055c0138005001b0134000803501590016001804d0efa00040ab8cb30132020400e80050142090c1a38177003e32b4653815f02ca085404880ad0346166414085c30bfa3a2403f8053012e2e3c01b8826800b085402685bf0b72171c17085c50512001a001c851042a013400080a101220024467850b0032013c07c4001809a00ac10a8249001e16fc002813300120004024807b01160104051808d0019000600780b3000a091c0ab8153029e00ac10a85bf0012006c0008047002e02742e1822100060932000c01b001e02cc0028249048e00046f38153029e055c01582150b7e10f4009819b002e2e84021803c803700ac208401381f205f407f400f805628ca006c61b08de13cc64a400b816628ca002c005013e00340058005016600ac009806b042a29cc12480091576006c2e4802100ca295c4f2898b001e2962010c99f14322a840078a868037002402082dd04420c4c00d8bf300ba286200dc00900820b741108313059a2fca009c8a70c82020a007c08d12161072005c64d0015003604a808e8017002c10a803e80170014059802b0016099402680130492024c05985750136192450f808d04220162005c089000b01340158005001616fc006821507a90036015800d003603e2005c01b001e0082002c02b0b82002c00282b880070e2c001400b816a0016002802b016200ac00682470036172400083a105ba00c406e8479049a0f9c3cd85990a8a08c401d807d0015006e0048068801b0014026815f02ca0032007c00f004a006c072805f14b500962888a6304622632007c0a900ca01e4288400d8efa068a003c009016e009401b890101ca240a002c2150009000e1d08002800b001403580050b7e00b47798009049200ac0068007048e000400780790052057c0b2806f023a2e640e98093090e2602014c247000a003402680070b7e00a40808479049a151407c4029800e00a4022808701f1011600380090b0603e2016c02b000a0034016804502be001c026806b001203cc07c8abb14e63a742c18209005e021c12280a4808b0014006800700560134016806b04920024123800101ca2aec5398a6f173e03c4183825a805b0014035800d005601340038009048e00040728abb14e60474537400d800a16fc25f4005805600240068007008201ec051804d049202340458c9108de1c94397852d0a2202cc036800500ee01c2006c02b001a0134124802d082200f453980ab090e018402280e900ae2a2a022c093008a018201ec41100123bcc0578abb00ae019a016c04d001a00ac00482470002005c779802d023a0ed2016c43914dd005e0008249001200b401e8ef300c602bc046801718b2233c052402d801215d401e8ef300c6016c55d808d023a0154537883910861cc4071861b0059016e48c811d107d00f6118805b00790036059809f0056023c2ba80950492003413280ab01723bcc033c0671336121c542406780ce121c06a40b980ae3bca055c0091575022600480b312c1003601580b304ca00ac059809f011e02540048953005602ac00680e5011102ae015824901723bcc046811d01562154420872d0db2107205cc0e514e6047423e4005800e0012001c00101b6000c1f3407b80f600fa051c007115222141a68896804b002405b80a900ca00940518a190a220b2462440b7800e02d4020408b8116024a05ac0e50a21028e0518a72806b17042e28598801700d400540b3878e002a056ce710015009e013800a814f169c00540a18c4a002a04fc6230015026e2c6800a812b1644005408f8c6a002a045c0070122035a03dc007012201ea029c05301be11540114087801618c42a0810c80db00ac03640858c9a020e51985bf1546020c07388d48107002c26380731576094c51985bf154629cc04688d50422170452e84e70e9e1d4439586d9060a1814242407b8a2a2242039c00b06d60022038c4f3020501be420806f10e1015e003808d00ad00360068a7280b324ec648404b84422fec5f0850d18ad011e56b8083173d009605480651211006e07280651181004e6e6800a8013002c01580250026002431f80070255004e004800700560d0a004c00b099e006c0048c4d0012006c00980831665002600483a0808708c407e401b8016006c0158025809628ca00dc00b008e21340058071004a011c2df80430286001c1f3805905ba299410d801b00f501660218143008e01c4039802500b2091c0038001049a09542a2807d81da312202cc00700b101ce00585bf000e171c2ca8e3505ba016602c847880e3002c267801280d72134005405984560162012c0470b8e011c2df80430286001c16e879b004a2cb2023c00b008600ac02383e7078e28ca023c00b0976002c0268043045e050c26380b90c3e152c08b851f01ce09dc046846f090a1ca43a687030eae14ec023824f06f50136267800a8087002c267800880770b2c056402585960b244dd401380260dac005401380161df4009803b024e339a009c01319ce020402683168027002c25d800b01ea) (q (ReplayFast.packedGroup 2 0x19040424001800217040074001809a00ac005800f000202a411a4001842a00fc04685b70b86085450b80010f8a00fc79488f70426001400381a10236000c427809d1369002e511802b193d00262df800e8007000c01c400780060462002c0031d3900060b3800080070d2c000c02b00160924000804d0006) (ReplayFast.packedGroup 0 0x9a01cc004802b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24269 : (runProg 6 (evenMask 217) (s24269,get4 s24269 0) p24269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h99 h104 h108 h118 h127
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have good : Claims4 f s24269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4692 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5618 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1837 40),Z7530,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z190 u84 84),(R Z5079 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,Z5794,Z1049,Z1049⟩,Z2131,Z3390⟩,⟨⟨(R u1 Z392 1),Z5261,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6793,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2428,Z3651⟩,⟨⟨Z647,(R Z5440 u96 96),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),Z6961,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4918 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z912 u84 84),(R Z5641 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1919,Z7588,Z1919,Z1919⟩,(R u57 Z3034 57)⟩,⟨⟨Z270,(R (R Z5114 u84 84) u127 127),Z270,Z270⟩,⟨Z1108,Z5840,Z1108,Z1108⟩,(R u108 Z2216 108),Z3469⟩,⟨⟨(R Z462 u12 12),(R Z5341 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,Z6817,Z1355,Z1355⟩,(R u57 Z2512 57),Z3694⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5493 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z7134,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2719,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4963,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5679 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7650,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z316 7),(R Z5141 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1183,Z6713,Z1183,Z1183⟩,(R u108 (R u76 Z2281 76) 108),Z3530⟩,⟨⟨Z519,Z5376,Z519,Z519⟩,⟨Z1388,Z6848,Z1388,Z1388⟩,Z2589,Z3756⟩,⟨⟨(R u71 Z740 71),(R Z5550 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R Z7265 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z5742 u127 127),Z982,Z982⟩,⟨(R u40 Z2044 40),(R Z7753 u99 99),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3351⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5195 u96 96),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6755,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2339,Z3589⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5416 u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1415 u12 12),Z6891,(R Z1415 u12 12),(R Z1415 u12 12)⟩,Z2644,Z3806⟩,⟨⟨(R u76 Z795 76),(R Z5598 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,Z7445,Z1773,Z1773⟩,Z2857,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4708 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5624 u96 96) u127 127),Z864,Z864⟩,⟨Z1860,Z7545,Z1860,Z1860⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5085 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u87 87),(R Z5801 u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R (R Z2161 u46 46) u58 58),Z3424⟩,⟨⟨(R u65 Z418 65),Z5295,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6797,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2449,Z3665⟩,⟨⟨Z654,(R Z5453 u127 127),Z654,Z654⟩,⟨(R Z1499 u125 125),Z6982,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2689,Z3966⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z916 u84 84),(R (R Z5646 u96 96) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1923,Z7594,Z1923,Z1923⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,(R (R Z5121 u84 84) u96 96),Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5849 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2234,Z3475⟩,⟨⟨(R u76 Z479 76),(R Z5345 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,Z6823,Z1369,Z1369⟩,(R u121 Z2535 121),Z3712⟩,⟨⟨(R u7 Z710 7),Z5504,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1611,Z7185,Z1611,Z1611⟩,(R (R Z2741 u54 54) u61 61),Z4340⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4979 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),(R Z5697 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1990 7),Z7689,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z320 71),(R Z5159 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z6719,Z1193,Z1193⟩,(R u108 Z2285 108),Z3546⟩,⟨⟨Z531,Z5383,Z531,Z531⟩,⟨Z1392,Z6855,Z1392,Z1392⟩,(R Z2610 u122 122),Z3776⟩,⟨⟨(R u71 Z748 71),(R Z5580 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z7320,Z1726,Z1726⟩,(R u126 (R u118 Z2818 118) 126),(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R Z5752 u127 127),Z986,Z986⟩,(R u40 Z2054 40),Z3357⟩,⟨⟨(R u7 Z342 7),Z5208,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z6761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2346 u110 110) u125 125),Z3611⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5422,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1430 76),Z6895,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2657,Z3824⟩,⟨⟨(R Z808 u96 96),(R Z5604 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1790,Z7490,Z1790,Z1790⟩,(R (R Z2875 u87 87) u127 127),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4731 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R (R Z5631 u96 96) u127 127),Z879,Z879⟩,⟨Z1879,Z7569,Z1879,Z1879⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5822 u127 127),Z1082,Z1082⟩,Z2189,Z3430⟩,⟨⟨(R u65 Z427 65),(R Z5312 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6807,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2453 u127 127),Z3671⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5472 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,Z7015,Z1560,Z1560⟩,Z2700,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4946,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5650 u96 96),Z926,Z926⟩,⟨Z1931,Z7599,Z1931,Z1931⟩,(R u108 Z3105 108)⟩,⟨⟨Z297,(R (R (R Z5126 u84 84) u96 96) u127 127),Z297,Z297⟩,⟨(R u7 Z1139 7),Z5858,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2273 108),Z3501⟩,⟨⟨Z491,(R (R Z5351 u96 96) u127 127),Z491,Z491⟩,⟨Z1376,Z6837,Z1376,Z1376⟩,Z2560,Z3718⟩,⟨⟨(R u7 Z719 7),(R Z5511 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z7218,Z1659,Z1659⟩,Z2761,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4985 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,(R Z5706 u127 127),Z974,Z974⟩,⟨(R u7 Z1996 7),Z7739,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R Z5173 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,Z6728,Z1203,Z1203⟩,(R u108 Z2289 108),Z3551⟩,⟨⟨(R u76 Z577 76),Z5398,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1398,Z6871,Z1398,Z1398⟩,Z2620,Z3783⟩,⟨⟨Z768,(R Z5589 u96 96),Z768,Z768⟩,⟨Z1741,Z7326,Z1741,Z1741⟩,Z2827,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5048,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z990,(R Z5767 u127 127),Z990,Z990⟩,(R u57 Z2089 57),Z3375⟩,⟨⟨(R u71 Z362 71),(R Z5234 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),Z6767,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2404,Z3633⟩,⟨⟨Z615,(R Z5431 u96 96),Z615,Z615⟩,⟨Z1458,Z6909,Z1458,Z1458⟩,(R Z2664 u99 99),Z3835⟩,⟨⟨(R u1 Z821 1),(R Z5609 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1821,Z7504,Z1821,Z1821⟩,(R u40 Z2884 40),(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4906 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R Z5635 u96 96),Z899,Z899⟩,⟨Z1897,Z7577,Z1897,Z1897⟩,(R u57 Z3029 57)⟩,⟨⟨Z265,(R Z5097 u84 84),Z265,Z265⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5834 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2207,Z3446⟩,⟨⟨Z436,Z5322,Z436,Z436⟩,⟨Z1341,(R Z6811 u99 99),Z1341,Z1341⟩,(R u64 (R u40 Z2474 40) 64),Z3689⟩,⟨⟨Z689,(R Z5487 u127 127),Z689,Z689⟩,⟨Z1576,Z7072,Z1576,Z1576⟩,(R Z2715 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5662 u127 127),Z941,Z941⟩,⟨(R u118 Z1960 118),(R Z7616 u99 99),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3231⟩,⟨⟨(R u7 Z308 7),(R Z5133 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5868 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u76 Z2277 76) 108),Z3517⟩,⟨⟨(R Z514 u12 12),Z5363,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z6842,Z1384,Z1384⟩,(R (R Z2582 u54 54) u58 58),Z3750⟩,⟨⟨(R u7 Z725 7),(R Z5516 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z7254,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u118 Z2803 118) 126),Z4400⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4990 u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z978,Z5732,Z978,Z978⟩,⟨(R u71 Z2023 71),Z7746,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3322⟩,⟨⟨Z334,(R (R Z5182 u84 84) u127 127),Z334,Z334⟩,⟨Z1224,Z6745,Z1224,Z1224⟩,(R (R Z2318 u46 46) u61 61),Z3570⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5407 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1405,Z6887,Z1405,Z1405⟩,Z2635,Z3793⟩,⟨⟨Z782,(R Z5594 u96 96),Z782,Z782⟩,⟨Z1761,(R Z7355 u99 99),Z1761,Z1761⟩,Z2836,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5060 u84 84) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1041,(R Z5782 u127 127),Z1041,Z1041⟩,(R u121 Z2121 121),Z3384⟩,⟨⟨(R u71 Z368 71),(R Z5241 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z6772 u99 99),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2413,Z3644⟩,⟨⟨Z632,(R Z5435 u96 96),Z632,Z632⟩,⟨Z1484,Z6936,Z1484,Z1484⟩,Z2669,Z3858⟩,⟨⟨(R u65 Z845 65),(R Z5613 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z7522,Z1828,Z1828⟩,(R u118 Z2905 118),(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5620 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u44 44),(R Z7539 u99 99),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u57 Z2946 57)⟩,⟨⟨Z194,(R Z5081 u84 84),Z194,Z194⟩,⟨(R Z1070 u87 87),(R Z5795 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2136,Z3413⟩,⟨⟨(R u1 Z395 1),Z5265,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1288,Z6794,Z1288,Z1288⟩,Z2429,Z3656⟩,⟨⟨Z651,(R Z5441 u96 96),Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),Z6963,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2679,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4920 u84 84) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z5642 u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1920,Z7589,Z1920,Z1920⟩,(R u121 Z3046 121)⟩,⟨⟨Z271,(R (R Z5115 u84 84) u96 96),Z271,Z271⟩,⟨Z1114,(R Z5842 u127 127),Z1114,Z1114⟩,(R u108 Z2219 108),Z3470⟩,⟨⟨(R u76 Z469 76),(R Z5342 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1358,Z6820,Z1358,Z1358⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5494,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z7135,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,Z2735,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4965 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5686 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7666,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z317 7),(R Z5150 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1187,Z6714,Z1187,Z1187⟩,(R u108 Z2282 108),Z3531⟩,⟨⟨(R u76 Z522 76),Z5378,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,(R Z6849 u99 99),Z1389,Z1389⟩,Z2596,Z3757⟩,⟨⟨(R u71 Z742 71),(R Z5558 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z7276 u99 99),Z1712,Z1712⟩,(R u126 (R u118 Z2813 118) 126),(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z5744,Z983,Z983⟩,⟨(R u40 Z2047 40),Z7768,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3352⟩,⟨⟨(R u7 Z339 7),Z5198,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6756,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,(R (R Z2342 u110 110) u125 125),Z3593⟩,⟨⟨(R u76 Z589 76),(R Z5417 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1419 u12 12),Z6892,(R Z1419 u12 12),(R Z1419 u12 12)⟩,Z2646,Z3818⟩,⟨⟨(R u76 Z797 76),(R Z5600 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R Z7446 u99 99),Z1787,Z1787⟩,Z2863,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z868,(R Z5625 u96 96),Z868,Z868⟩,⟨(R u108 Z1864 108),Z7554,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5087 u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5806 u127 127),Z1076,Z1076⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3425⟩,⟨⟨(R u65 Z421 65),(R Z5297 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6799 u99 99),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2450 u127 127),Z3666⟩,⟨⟨Z657,Z5457,Z657,Z657⟩,⟨Z1553,Z6999,Z1553,Z1553⟩,Z2691,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5647 u96 96),Z917,Z917⟩,⟨Z1924,Z7595,Z1924,Z1924⟩,(R u121 Z3060 121)⟩,⟨⟨Z294,(R (R Z5122 u84 84) u96 96),Z294,Z294⟩,⟨(R u7 Z1132 7),Z5850,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2241 u99 99),Z3489⟩,⟨⟨(R u76 Z480 76),(R Z5346 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1372,Z6826,Z1372,Z1372⟩,(R u121 Z2544 121),Z3713⟩,⟨⟨(R u7 Z713 7),(R Z5507 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1612,Z7192,Z1612,Z1612⟩,(R (R Z2744 u54 54) u61 61),Z4348⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4980 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5698,Z971,Z971⟩,⟨(R u7 Z1992 7),Z7695,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u71 Z322 71),(R Z5163 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z6722,Z1195,Z1195⟩,(R u108 (R u76 Z2286 76) 108),Z3547⟩,⟨⟨Z545,Z5392,Z545,Z545⟩,⟨Z1394,Z6857,Z1394,Z1394⟩,Z2613,Z3778⟩,⟨⟨(R u71 Z749 71),(R Z5586 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z7322,Z1729,Z1729⟩,(R u118 Z2821 118),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5041 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z5759,Z987,Z987⟩,(R u40 Z2055 40),Z3359⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5209 u96 96),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1244 57),Z6762,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2347 u125 125),Z3613⟩,⟨⟨(R u76 Z593 76),Z5425,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1436 76),Z6898,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2660 u99 99),Z3825⟩,⟨⟨Z811,(R Z5606 u96 96),Z811,Z811⟩,⟨Z1791,Z7491,Z1791,Z1791⟩,(R (R Z2876 u87 87) u127 127),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4732 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5632 u96 96),Z882,Z882⟩,⟨Z1893,(R Z7571 u99 99),Z1893,Z1893⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5093 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5827 u127 127),Z1088,Z1088⟩,Z2200,Z3441⟩,⟨⟨(R u65 Z428 65),(R Z5314 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),Z6808,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2454,Z3674⟩,⟨⟨Z679,Z5474,Z679,Z679⟩,⟨Z1564,(R Z7020 u99 99),Z1564,Z1564⟩,Z2703,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4951 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R Z5651 u96 96) u127 127),Z935,Z935⟩,⟨(R u40 Z1937 40),Z7602,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u108 Z3117 108)⟩,⟨⟨Z298,(R Z5127 u84 84),Z298,Z298⟩,⟨(R u7 Z1141 7),(R Z5859 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2274 108),Z3503⟩,⟨⟨Z493,Z5353,Z493,Z493⟩,⟨Z1378,Z6839,Z1378,Z1378⟩,Z2563,Z3722⟩,⟨⟨(R u7 Z720 7),(R Z5512 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z7224,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2764,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4987 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z975,(R Z5707 u127 127),Z975,Z975⟩,⟨(R u7 Z1997 7),(R Z7741 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R Z5175 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,Z6731,Z1205,Z1205⟩,Z2295,Z3563⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5400,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1399,Z6884,Z1399,Z1399⟩,Z2623,Z3784⟩,⟨⟨Z774,(R Z5591 u96 96),Z774,Z774⟩,⟨Z1746,Z7329,Z1746,Z1746⟩,Z2830,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5050 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,(R Z5773 u127 127),Z1023,Z1023⟩,(R u57 Z2095 57),Z3376⟩,⟨⟨(R u71 Z363 71),(R Z5237 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z6769,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2407,Z3635⟩,⟨⟨Z620,(R Z5432 u96 96),Z620,Z620⟩,⟨Z1461,Z6919,Z1461,Z1461⟩,(R Z2665 u99 99),Z3837⟩,⟨⟨(R u1 Z823 1),(R Z5610 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z7512,Z1822,Z1822⟩,(R u40 Z2888 40),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4909 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R Z5636 u96 96),Z908,Z908⟩,⟨Z1899,Z7578,Z1899,Z1899⟩,(R u57 Z3030 57)⟩,⟨⟨Z267,(R (R Z5101 u84 84) u127 127),Z267,Z267⟩,⟨Z1103,(R Z5836 u127 127),Z1103,Z1103⟩,Z2209,Z3449⟩,⟨⟨Z440,Z5324,Z440,Z440⟩,⟨Z1346,Z6812,Z1346,Z1346⟩,(R u108 Z2487 108),Z3690⟩,⟨⟨(R Z700 u110 110),Z5488,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1579,Z7073,Z1579,Z1579⟩,(R Z2716 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4959,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,Z5665,Z942,Z942⟩,⟨(R u118 Z1969 118),(R Z7617 u99 99),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z309 7),(R Z5135 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5870 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u76 Z2278 76) 108),Z3519⟩,⟨⟨(R Z515 u12 12),Z5366,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,Z6845,Z1385,Z1385⟩,(R Z2584 u58 58),Z3752⟩,⟨⟨(R u71 Z733 71),(R Z5518 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z7255,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u118 Z2806 118) 126),Z4404⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4997,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z5733,Z979,Z979⟩,⟨(R u40 Z2038 40),(R Z7748 u99 99),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3324⟩,⟨⟨(R u7 Z335 7),(R (R Z5186 u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6748,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,(R (R Z2320 u46 46) u61 61),Z3572⟩,⟨⟨(R u76 Z584 76),Z5409,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1407,Z6888,Z1407,Z1407⟩,Z2637,Z3795⟩,⟨⟨(R Z783 u12 12),(R Z5595 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,Z7367,Z1762,Z1762⟩,Z2848,Z4472⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5066 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1044,(R Z5785 u127 127),Z1044,Z1044⟩,(R u121 Z2125 121),Z3385⟩,⟨⟨(R Z386 u104 104),(R Z5243 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1276 121),Z6773,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2423,Z3645⟩,⟨⟨Z635,(R Z5436 u96 96),Z635,Z635⟩,⟨Z1485,Z6937,Z1485,Z1485⟩,Z2670,Z3861⟩,⟨⟨(R u65 Z847 65),(R Z5614 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1830 40),Z7523,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2911,(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4700,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5622 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1858 108),Z7543,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5082 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u87 87),Z5796,(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3415⟩,⟨⟨(R u1 Z396 1),(R Z5276 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6795,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2431,Z3661⟩,⟨⟨Z652,(R (R Z5442 u96 96) u127 127),Z652,Z652⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6964 u99 99),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2681,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4921,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R Z5644 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1921,(R Z7590 u99 99),Z1921,Z1921⟩,(R u121 Z3048 121)⟩,⟨⟨Z287,(R (R Z5118 u84 84) u96 96),Z287,Z287⟩,⟨(R u118 Z1118 118),Z5844,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u108 Z2221 108),Z3471⟩,⟨⟨Z472,(R Z5343 u96 96),Z472,Z472⟩,⟨Z1363,Z6821,Z1363,Z1363⟩,(R u57 Z2522 57),Z3707⟩,⟨⟨Z705,(R Z5498 u127 127),Z705,Z705⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z7175,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,Z2738,Z4316⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4966 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z5692 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7672 u99 99),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z318 71),(R Z5155 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1189,Z6715,Z1189,Z1189⟩,(R u108 (R u76 Z2283 76) 108),Z3534⟩,⟨⟨(R u76 Z525 76),Z5380,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1390,Z6850,Z1390,Z1390⟩,Z2602,Z3763⟩,⟨⟨(R u71 Z745 71),(R Z5571 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z7297,Z1723,Z1723⟩,(R u126 (R u118 Z2815 118) 126),(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,Z5748,Z984,Z984⟩,⟨(R u40 Z2052 40),(R Z7822 u99 99),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3353⟩,⟨⟨(R u7 Z340 7),Z5201,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6757 u99 99),Z1235,Z1235⟩,(R (R Z2344 u110 110) u125 125),Z3606⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5419,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u76 Z1423 76),Z6893,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2648,Z3821⟩,⟨⟨Z799,(R Z5601 u96 96),Z799,Z799⟩,⟨Z1788,Z7450,Z1788,Z1788⟩,(R (R Z2873 u87 87) u127 127),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4724,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R Z5629 u96 96),Z875,Z875⟩,⟨(R (R Z1867 u99 99) u104 104),Z7555,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5088 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5810 u127 127),Z1077,Z1077⟩,(R u108 Z2164 108),Z3427⟩,⟨⟨(R u65 Z422 65),Z5308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z6804,Z1322,Z1322⟩,(R Z2451 u127 127),Z3668⟩,⟨⟨Z663,Z5461,Z663,Z663⟩,⟨Z1554,(R Z7009 u99 99),Z1554,Z1554⟩,Z2694,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4939 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z5648 u96 96),Z922,Z922⟩,⟨(R u40 Z1925 40),Z7596,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3071⟩,⟨⟨Z295,(R (R Z5124 u84 84) u96 96),Z295,Z295⟩,⟨(R u7 Z1135 7),(R Z5851 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 Z2271 108),Z3498⟩,⟨⟨(R u76 Z482 76),(R Z5348 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1373,Z6829,Z1373,Z1373⟩,(R u121 Z2547 121),Z3715⟩,⟨⟨(R u7 Z714 7),(R Z5508 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z7205,Z1614,Z1614⟩,Z2757,Z4352⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4981 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R Z5701 u127 127),Z972,Z972⟩,⟨(R u7 Z1993 7),(R Z7734 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z5171 u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z6724 u99 99),Z1197,Z1197⟩,(R u108 (R u76 Z2287 76) 108),Z3548⟩,⟨⟨(R u76 Z573 76),(R Z5396 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1395,Z6860,Z1395,Z1395⟩,Z2616,Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5587 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z7323,Z1734,Z1734⟩,Z2825,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z5760 u127 127),Z988,Z988⟩,Z2083,Z3372⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5221 u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1248 57),Z6765,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2401,Z3620⟩,⟨⟨Z599,Z5426,Z599,Z599⟩,⟨(R (R Z1442 u84 84) u96 96),Z6899,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R Z2662 u99 99),Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5607 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z7499,Z1818,Z1818⟩,(R (R Z2877 u87 87) u127 127),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4904 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R Z5633 u96 96),Z885,Z885⟩,⟨Z1894,Z7572,Z1894,Z1894⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z247,(R Z5095 u84 84),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5831 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2204,Z3443⟩,⟨⟨(R u65 Z430 65),Z5320,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6809,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u64 (R u40 Z2462 40) 64),Z3677⟩,⟨⟨Z680,Z5479,Z680,Z680⟩,⟨Z1566,Z7058,Z1566,Z1566⟩,Z2706,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4952,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R (R Z5652 u96 96) u127 127),Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7605 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z5131 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5862 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 (R u76 Z2275 76) 108),Z3505⟩,⟨⟨Z506,Z5356,Z506,Z506⟩,⟨Z1379,Z6840,Z1379,Z1379⟩,Z2576,Z3733⟩,⟨⟨(R u7 Z722 7),(R Z5514 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z7248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2771 u125 125),Z4376⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4988 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5716 u127 127),Z976,Z976⟩,⟨(R u71 Z2018 71),Z7742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3320⟩,⟨⟨(R u71 Z331 71),(R (R Z5177 u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z6735,Z1206,Z1206⟩,Z2310,Z3568⟩,⟨⟨(R u76 Z580 76),(R Z5402 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1401,Z6885,Z1401,Z1401⟩,Z2625,Z3786⟩,⟨⟨(R Z779 u12 12),(R Z5592 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1759,Z7353,Z1759,Z1759⟩,Z2832,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5053 u127 127),Z164,Z164⟩,⟨Z1032,Z5776,Z1032,Z1032⟩,(R u57 Z2099 57),Z3380⟩,⟨⟨(R u71 Z365 71),(R Z5239 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z6770,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2408,Z3641⟩,⟨⟨Z621,(R Z5433 u96 96),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z6922,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2666,Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5611 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1824 40),Z7514,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u64 Z2896 64),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4914 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R (R Z5637 u96 96) u127 127),Z910,Z910⟩,⟨Z1908,(R Z7581 u99 99),Z1908,Z1908⟩,(R u57 Z3031 57)⟩,⟨⟨Z268,(R (R Z5102 u84 84) u96 96),Z268,Z268⟩,⟨Z1105,(R Z5837 u127 127),Z1105,Z1105⟩,(R Z2210 u44 44),Z3451⟩,⟨⟨Z459,(R Z5326 u127 127),Z459,Z459⟩,⟨Z1347,Z6815,Z1347,Z1347⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3691⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5489,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1591,Z7097,Z1591,Z1591⟩,(R Z2717 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4960,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5669,Z943,Z943⟩,⟨(R (R Z1972 u104 104) u110 110),Z7622,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z312 7),(R Z5136 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),(R Z5871 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 Z2279 108),Z3521⟩,⟨⟨(R Z517 u12 12),(R Z5372 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,Z6846,Z1386,Z1386⟩,(R (R Z2585 u54 54) u58 58),Z3753⟩,⟨⟨(R u71 Z736 71),(R Z5519 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z7258 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u118 Z2807 118) 126),Z4416⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5011 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z5737 u127 127),Z980,Z980⟩,⟨(R u40 Z2041 40),(R Z7751 u99 99),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R (R Z5191 u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6751,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,Z2332,Z3574⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5411 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1409,Z6889,Z1409,Z1409⟩,Z2640,Z3799⟩,⟨⟨(R u76 Z785 76),(R Z5596 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,Z7413,Z1763,Z1763⟩,Z2849,Z4484⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5075 u84 84) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1046,(R Z5787 u127 127),Z1046,Z1046⟩,(R u121 Z2126 121),Z3386⟩,⟨⟨Z387,(R Z5245 u96 96),Z387,Z387⟩,⟨(R u121 Z1277 121),Z6776,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2425,Z3647⟩,⟨⟨Z644,(R Z5437 u96 96),Z644,Z644⟩,⟨Z1487,Z6949,Z1487,Z1487⟩,Z2673,Z3864⟩,⟨⟨(R u65 Z849 65),(R Z5615 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1831 40),(R Z7524 u99 99),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u118 Z2917 118),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4704,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5623 u96 96),Z859,Z859⟩,⟨(R u108 Z1859 108),Z7544,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5083 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,Z5799,Z1074,Z1074⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3422⟩,⟨⟨(R u1 Z398 1),Z5292,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6796,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2448 u127 127),Z3663⟩,⟨⟨Z653,Z5447,Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),Z6972,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2682,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4926,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5645 u96 96),Z915,Z915⟩,⟨Z1922,Z7591,Z1922,Z1922⟩,(R u121 Z3058 121)⟩,⟨⟨Z288,(R (R Z5120 u84 84) u96 96),Z288,Z288⟩,⟨(R u118 Z1121 118),(R Z5846 u127 127),(R u118 Z1121 118),(R u118 Z1121 118)⟩,(R u108 Z2222 108),Z3472⟩,⟨⟨(R u76 Z478 76),(R Z5344 u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1368,(R Z6822 u99 99),Z1368,Z1368⟩,(R u57 Z2525 57),Z3710⟩,⟨⟨(R u7 Z707 7),(R Z5502 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u87 87) u127 127),Z7179,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R (R Z2740 u54 54) u61 61),(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4978 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5694,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7688,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z319 71),(R Z5158 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z6718,Z1191,Z1191⟩,(R u108 (R u76 Z2284 76) 108),Z3545⟩,⟨⟨(R u76 Z529 76),(R Z5381 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1391,Z6853,Z1391,Z1391⟩,(R u118 Z2605 118),Z3775⟩,⟨⟨(R u71 Z746 71),(R Z5576 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z7298,Z1724,Z1724⟩,(R u126 (R u118 Z2816 118) 126),(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,(R Z5749 u127 127),Z985,Z985⟩,⟨(R u40 Z2053 40),(R Z7831 u99 99),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3355⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5207 u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1239 57),Z6758,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2345 u110 110) u125 125),Z3610⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5421,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1424,(R Z6894 u99 99),Z1424,Z1424⟩,Z2652,Z3823⟩,⟨⟨(R u76 Z802 76),(R Z5602 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1789,Z7451,Z1789,Z1789⟩,(R Z2874 u87 87),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4730 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R Z5630 u96 96),Z877,Z877⟩,⟨Z1871,Z7568,Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5089 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5816 u127 127),Z1079,Z1079⟩,(R u108 Z2177 108),Z3428⟩,⟨⟨(R u65 Z424 65),(R Z5309 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6806,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2452 u127 127),Z3670⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5467,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,Z7013,Z1557,Z1557⟩,Z2697,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4942,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R Z5649 u96 96) u127 127),Z924,Z924⟩,⟨(R u40 Z1928 40),(R Z7598 u99 99),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z296,(R (R Z5125 u84 84) u96 96),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5852 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u76 Z2272 76) 108),Z3500⟩,⟨⟨Z483,(R Z5350 u96 96),Z483,Z483⟩,⟨Z1375,Z6830,Z1375,Z1375⟩,(R u121 Z2548 121),Z3716⟩,⟨⟨(R u7 Z716 7),(R Z5509 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1623,Z7217,Z1623,Z1623⟩,Z2758,Z4364⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4984 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R Z5704 u127 127),Z973,Z973⟩,⟨(R u7 Z1995 7),Z7738,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R Z5172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,Z6725,Z1200,Z1200⟩,(R u108 (R u76 Z2288 76) 108),Z3550⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5397,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1396,(R Z6868 u99 99),Z1396,Z1396⟩,Z2619,Z3782⟩,⟨⟨Z758,(R Z5588 u96 96),Z758,Z758⟩,⟨Z1735,(R Z7325 u99 99),Z1735,Z1735⟩,Z2826,(R Z4462 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5046 u127 127),Z141,Z141⟩,⟨Z989,Z5766,Z989,Z989⟩,(R u57 Z2086 57),Z3373⟩,⟨⟨(R u71 Z361 71),(R Z5222 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),Z6766,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2402,Z3632⟩,⟨⟨Z609,Z5429,Z609,Z609⟩,⟨Z1447,Z6900,Z1447,Z1447⟩,(R Z2663 u99 99),Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5608 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1819 40),Z7502,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2878,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4905 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z5634 u96 96),Z895,Z895⟩,⟨Z1895,Z7575,Z1895,Z1895⟩,(R u57 Z3022 57)⟩,⟨⟨Z263,(R Z5096 u84 84),Z263,Z263⟩,⟨(R (R Z1101 u30 30) u54 54),Z5833,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2206,Z3445⟩,⟨⟨(R u65 Z431 65),Z5321,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6810,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u40 Z2463 40),Z3679⟩,⟨⟨Z683,(R Z5480 u127 127),Z683,Z683⟩,⟨Z1574,Z7059,Z1574,Z1574⟩,Z2709,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4953 u96 96),Z35,Z35⟩,⟨Z940,Z5653,Z940,Z940⟩,⟨Z1957,(R Z7612 u99 99),Z1957,Z1957⟩,(R u64 Z3219 64)⟩,⟨⟨(R u7 Z305 7),(R Z5132 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5867 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2276 108),Z3506⟩,⟨⟨Z512,(R Z5362 u127 127),Z512,Z512⟩,⟨Z1381,(R Z6841 u99 99),Z1381,Z1381⟩,(R (R Z2581 u54 54) u58 58),Z3737⟩,⟨⟨(R u7 Z723 7),(R Z5515 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z7249,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u118 Z2800 118) 126),Z4392⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4989 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,Z5718,Z977,Z977⟩,⟨(R u71 Z2019 71),Z7745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5181 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1207,Z6738,Z1207,Z1207⟩,(R (R Z2316 u46 46) u61 61),Z3569⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5406,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1403,Z6886,Z1403,Z1403⟩,Z2632,Z3789⟩,⟨⟨(R Z780 u12 12),(R Z5593 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1760,Z7354,Z1760,Z1760⟩,Z2834,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5056 u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1038,(R Z5778 u127 127),Z1038,Z1038⟩,(R u121 Z2115 121),Z3382⟩,⟨⟨(R u71 Z366 71),(R Z5240 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z6771,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2411,Z3642⟩,⟨⟨Z625,(R Z5434 u96 96),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z6923,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2667,Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5612 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1825 40),Z7516,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u40 Z2897 40),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4915 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),(R Z5640 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1914,Z7586,Z1914,Z1914⟩,(R u57 Z3032 57)⟩,⟨⟨Z269,(R Z5108 u84 84),Z269,Z269⟩,⟨(R u118 Z1106 118),Z5839,(R u118 Z1106 118),(R u118 Z1106 118)⟩,(R Z2212 u44 44),Z3458⟩,⟨⟨(R Z461 u12 12),(R Z5340 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1349,Z6816,Z1349,Z1349⟩,(R u57 Z2509 57),Z3692⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5491,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z7130 u99 99),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R Z2718 u84 84),(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4961,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z5671 u127 127),Z958,Z958⟩,⟨Z1977,Z7633,Z1977,Z1977⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z314 7),(R (R Z5137 u84 84) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5872 u127 127),Z1182,Z1182⟩,(R u108 Z2280 108),Z3524⟩,⟨⟨(R Z518 u12 12),Z5375,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,Z6847,Z1387,Z1387⟩,(R (R Z2586 u54 54) u58 58),Z3754⟩,⟨⟨(R u71 Z739 71),(R Z5531 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z7262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u118 Z2809 118) 126),(R Z4420 u127 127)⟩⟩,⟨⟨⟨Z87,Z5018,Z87,Z87⟩,⟨Z981,Z5739,Z981,Z981⟩,⟨(R u40 Z2042 40),(R Z7752 u99 99),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3328⟩,⟨⟨(R u7 Z337 7),(R (R Z5192 u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z6752,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2336,Z3586⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5414 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1412,Z6890,Z1412,Z1412⟩,Z2643,Z3801⟩,⟨⟨(R u76 Z791 76),(R (R Z5597 u96 96) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,Z7444,Z1764,Z1764⟩,Z2850,Z4492⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5078 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1047,(R Z5788 u127 127),Z1047,Z1047⟩,(R u121 Z2128 121),Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z5246 u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6790,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2427,Z3649⟩,⟨⟨Z646,(R Z5438 u96 96),Z646,Z646⟩,⟨Z1490,Z6951,Z1490,Z1490⟩,Z2676,Z3866⟩,⟨⟨(R u65 Z851 65),(R (R Z5616 u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,Z7529,Z1834,Z1834⟩,(R (R Z2929 u104 104) u128 128),Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24269 ok24269)
