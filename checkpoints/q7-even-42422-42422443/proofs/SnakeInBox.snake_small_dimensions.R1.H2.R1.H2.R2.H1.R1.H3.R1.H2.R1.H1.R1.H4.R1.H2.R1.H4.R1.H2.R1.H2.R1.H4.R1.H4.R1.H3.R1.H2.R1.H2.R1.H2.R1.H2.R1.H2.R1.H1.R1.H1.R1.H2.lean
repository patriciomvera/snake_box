import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s21383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544060000) (lf 57349) (lf 57349)) (node (lf 303113) (lf 105565599039546) (lf 303113) (lf 303113)) (node (lf 47834326425623) (lf 1044957722384859206) (lf 47834326425623) (lf 47834326425623)) (lf 16712114393)) (node (node (lf 5033517067) (lf 702640713149677584) (lf 5033517067) (lf 5033517067)) (node (lf 16577388711) (lf 981901273442500692) (lf 16577388711) (lf 16577388711)) (node (lf 843877) (lf 6936642379230459625480) (lf 843877) (lf 843877)) (lf 2105473)) (node (node (lf 14295441557) (lf 927825092565123096) (lf 14295441557) (lf 14295441557)) (node (lf 565315) (lf 127558314950668) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 81370034765844) (lf 136355080093924) (lf 136355080093924)) (lf 3506497)) (node (node (lf 846764701413228692) (lf 927841590339813430) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8191291231262545068174) (lf 1004411579695415334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 1044949469739221028) (lf 141303419347153) (lf 141303419347153)) (lf 3375481))) (node (node (node (lf 1597575) (lf 981891933365026870) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 117660629778496) (lf 130304812884139) (lf 130304812884139)) (node (lf 136903762043033) (lf 1098989367538212938) (lf 136903762043033) (lf 136903762043033)) (lf 16846250203)) (node (node (lf 5301723143) (lf 7822203192758487072784) (lf 5301723143) (lf 5301723143)) (node (lf 103916399583387) (lf 127556167467103) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 747672311108517896) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 14429905047) (lf 1080958479038808092) (lf 14429905047) (lf 14429905047)) (node (lf 15369543813) (lf 1004411578487455764) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 846758099980615700) (lf 1941613) (lf 1941613)) (lf 3342667)) (node (node (lf 1826977) (lf 963875884916981824) (lf 1826977) (lf 1826977)) (node (lf 16174948497) (lf 1098969576328912934) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 7748515307749944885286) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 1597536) (lf 13221568645) (lf 13221568645)) (node (lf 385041) (lf 13825212494) (lf 385041) (lf 385041)) (node (lf 1126021967331868826) (lf 1044950569250971730) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 139105067180221)) (node (node (lf 114909770817673) (lf 6862891440528599253016) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115557187757) (lf 1004418174752014344) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778560549) (lf 8560235080896750436360) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 14563877013) (lf 117658213859356) (lf 14563877013) (lf 14563877013)) (node (lf 8486466157489704943750) (lf 122606686879780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 846767993437601828) (lf 139104127590573) (lf 139104127590573)) (lf 3391835)) (node (node (lf 6509830161) (lf 981901278542774356) (lf 6509830161) (lf 6509830161)) (node (lf 8929188018558074372242) (lf 882808887433527356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114405) (lf 1098976173398655026) (lf 16712114405) (lf 16712114405)) (lf 1116999919636250640))) (node (node (node (lf 1122313) (lf 119859854442586) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 16107044960) (lf 1548467) (lf 1548467)) (node (lf 12839492374438441811996) (lf 134148203995228) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2105595)) (node (node (lf 14161436819) (lf 1116987275789402136) (lf 14161436819) (lf 14161436819)) (node (lf 139100905906333) (lf 122606686879756) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257831) (lf 127550328438796) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 12550627467) (lf 981870487116922908) (lf 12550627467) (lf 12550627467)) (node (lf 13960298692) (lf 14967046180) (lf 13960298692) (lf 13960298692)) (node (lf 16040911023) (lf 1062947375842476068) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 1315106069256880132) (lf 7822284274044454305838) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311307530389) (lf 122610043617348) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 118760409890884) (lf 16577781975) (lf 16577781975)) (lf 927848736091652124)))) (node (node (node (node (lf 90119) (lf 136350985904248) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 8855301948771138011194) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 936859779543466058) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302812360920)) (node (node (lf 13624369291) (lf 864785696119324688) (lf 13624369291) (lf 13624369291)) (node (lf 2039991) (lf 9298239993616737894484) (lf 2039991) (lf 2039991)) (node (lf 942187) (lf 801715503818375176) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 14295408773) (lf 9298140881439586730008) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 81370236092436) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 7231871355800711905300) (lf 7315742795) (lf 7315742795)) (lf 3195205)) (node (node (lf 103364630364308) (lf 1080963977670688822) (lf 103364630364308) (lf 103364630364308)) (node (lf 1712209) (lf 936853736994242598) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 14496268324) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 963877535123947578) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989961386) (lf 138551351017536) (lf 129754989961386) (lf 129754989961386)) (node (lf 136354006220952) (lf 118761215221840) (lf 136354006220952) (lf 136354006220952)) (lf 2072701)) (node (node (lf 11745239183) (lf 7822284257551779889168) (lf 11745239183) (lf 11745239183)) (node (lf 138001260044443) (lf 1004384089891045384) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 8560090965708674318344) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834057990151) (lf 1004417076045676564) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 882786896999645204) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673)) (node (node (lf 1237135) (lf 1135012670757371968) (lf 1237135) (lf 1237135)) (node (lf 102158438020456222141603906) (lf 122610043404330) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 8560199068592405823526) (lf 16309182643) (lf 16309182643)) (lf 94568939913232))) (node (node (node (lf 2617368583) (lf 954876383787122766) (lf 2617368583) (lf 2617368583)) (node (lf 7583686673) (lf 14227865684) (lf 7583686673) (lf 7583686673)) (node (lf 68725987057755) (lf 14496292956) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975724)) (node (node (lf 114359947894926) (lf 702645111196188696) (lf 114359947894926) (lf 114359947894926)) (node (lf 12685107357) (lf 1044940126038065160) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 1098953083654471688) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 14563877001) (lf 136349911810076) (lf 14563877001) (lf 14563877001)) (node (lf 12175256455500754599946) (lf 107758515421220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 118758396182564) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 12953329821) (lf 1135023665873649748) (lf 12953329821) (lf 12953329821)) (node (lf 51132995625029) (lf 103360469106748) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 972888582803505212) (lf 16443547861) (lf 16443547861)) (lf 878297595049787416))) (node (node (node (lf 84122371432581) (lf 131954482479200) (lf 84122371432581) (lf 84122371432581)) (node (lf 16443220147) (lf 138554572243056) (lf 16443220147) (lf 16443220147)) (node (lf 778327) (lf 1099005860212703327) (lf 778327) (lf 778327)) (lf 2105535)) (node (node (lf 15944596496389) (lf 7084387477402337886232) (lf 15944596496389) (lf 15944596496389)) (node (lf 516151) (lf 107758515421196) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 118759872757772) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 15839396036) (lf 127550328922148) (lf 15839396036) (lf 15839396036)) (node (lf 7584211049) (lf 1062952873400696868) (lf 7584211049) (lf 7584211049)) (lf 3195245)) (node (node (lf 127005875364007) (lf 131953073193006) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704738771141) (lf 1044957722250641476) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 8707908145663846449220) (lf 66528440393833) (lf 66528440393833)) (lf 107212853477404)))) (node (node (node (node (lf 1106053) (lf 13087653934) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804116164807) (lf 118760812568650) (lf 135804116164807) (lf 135804116164807)) (lf 8389615675)) (node (node (lf 1206980094371930122) (lf 963864887921655824) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 2039961) (lf 1135024762163822678) (lf 2039961) (lf 2039961)) (node (lf 1925349) (lf 118756382900232) (lf 1925349) (lf 1925349)) (lf 8657838145)) (node (node (lf 5838675991) (lf 783720903631814684) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 1004396185324437524) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 9002758786880050085908) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 221207) (lf 12483657786) (lf 221207) (lf 221207)) (node (lf 62128917192721) (lf 118760074952742) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 129749620588580) (lf 1990771) (lf 1990771)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (node (lf 96218744414351) (lf 8855392024062220468288) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978123) (lf 1044949469739343952) (lf 67626206978123) (lf 67626206978123)) (lf 68727329235005)) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 860278797419986952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 7748515291257270468616) (lf 7852597349) (lf 7852597349)) (lf 3260685)) (node (node (lf 1261025489527668744) (lf 8855274910680699322396) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12027736550504384708614) (lf 81370236551188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 972891878654083092) (lf 16980484331) (lf 16980484331)) (lf 3293523)) (node (node (lf 8191210140627507527822) (lf 1409120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953392339) (lf 1099000916034355242) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 118758396624934) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 864780748316999696))) (node (node (node (lf 10134560903) (lf 1117005970372755534) (lf 10134560903) (lf 10134560903)) (node (lf 7583834129) (lf 119861129461846) (lf 7583834129) (lf 7583834129)) (node (lf 68725718605853) (lf 129756868477023) (lf 68725718605853) (lf 68725718605853)) (lf 1139548161054703804)) (node (node (lf 5570207763) (lf 819749700382408728) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 1062972116733624328) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 936830091722391564) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 6107144219) (lf 927827291588378652) (lf 6107144219) (lf 6107144219)) (node (lf 14698537163) (lf 111057050353700) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 846770192460890148) (lf 7449731119) (lf 7449731119)) (lf 3375457)) (node (node (lf 864779649611399312) (lf 1080983768879988826) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 945859282015502396) (lf 8121147447) (lf 8121147447)) (lf 981891931351760920))) (node (node (node (lf 83572078723204) (lf 1135039060579942512) (lf 83572078723204) (lf 83572078723204)) (node (lf 2007189) (lf 963883576398102606) (lf 2007189) (lf 2007189)) (node (lf 1827023) (lf 666607512983797768) (lf 1827023) (lf 1827023)) (lf 2056383)) (node (node (lf 10182981044251920580612) (lf 864774697781821464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 122609505796108) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 14496268300) (lf 8121032807) (lf 8121032807)) (lf 3359035)) (node (node (lf 51129505521677) (lf 11678351406) (lf 51129505521677) (lf 51129505521677)) (node (lf 61028197556295) (lf 134148203995172) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 107758314094628) (lf 7584194641) (lf 7584194641)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 7822284278442500816950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1098997070630109380) (lf 1099000917779185732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693423836756623464) (lf 118761349414994) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 107214062059566)))) (node (node (node (node (lf 1597573) (lf 1116999921649516590) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810658) (lf 1135009369001033786) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9076798002144061472918) (lf 1044946171204460618) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980599003)) (node (node (lf 1140973575) (lf 1116987275252531216) (lf 1140973575) (lf 1140973575)) (node (lf 33539064487979) (lf 9298276037806919712880) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 1098953083654012936) (lf 1925351) (lf 1925351)) (lf 17249018097)) (node (node (lf 14429659287) (lf 954857689472204828) (lf 14429659287) (lf 14429659287)) (node (lf 11953940565910645915652) (lf 846758100181942292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 7453331363877431509012) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 1319067) (lf 1116994973712973882) (lf 1319067) (lf 1319067)) (node (lf 12396716473473078771728) (lf 1044957720237375526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 1099008059235991588) (lf 7718199347) (lf 7718199347)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 1135012667535917120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 1099000918584492112) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 44531361882121) (lf 138548129792016) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311931) (lf 1004411577682149384) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 8560199052099731406856) (lf 7315693637) (lf 7315693637)) (lf 3227925)) (node (node (lf 14563877015) (lf 864776896805077020) (lf 14563877015) (lf 14563877015)) (node (lf 1035945575865442498) (lf 1062930883168428052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517101) (lf 1044953870738718740) (lf 16980517101) (lf 16980517101)) (lf 3424599)) (node (node (lf 4362346525) (lf 113261241172046) (lf 4362346525) (lf 4362346525)) (node (lf 120410819158163) (lf 1004417078058942514) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549875) (lf 972880885014036522) (lf 16980549875) (lf 16980549875)) (lf 963877532305375248))) (node (node (node (lf 13355835527) (lf 117658683703382) (lf 13355835527) (lf 13355835527)) (node (lf 12550856883) (lf 14630518874) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 127550328922204) (lf 68725718556701) (lf 68725718556701)) (lf 1007735)) (node (node (lf 12013723795) (lf 954857689203769368) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472861) (lf 122605478772748) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 97859890610188) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 12550643867) (lf 9298113862040845713436) (lf 12550643867) (lf 12550643867)) (node (lf 15906513099) (lf 115455096930340) (lf 15906513099) (lf 15906513099)) (node (lf 16175194287) (lf 882803388063301668) (lf 16175194287) (lf 16175194287)) (lf 3490145)) (node (node (lf 417827) (lf 1117024660526923888) (lf 417827) (lf 417827)) (node (lf 64327672045589) (lf 1004417079266902084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 1044938474623041596) (lf 16712130791) (lf 16712130791)) (lf 878297595318222876))) (node (node (node (lf 2885787659) (lf 684626314640162832) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544503578646) (lf 1135020364117311566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12986944728738600452128) (lf 118756382703624) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1958111)) (node (node (lf 117108525670547) (lf 10201333784) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559201) (lf 14967046156) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803301) (lf 882786895388770324) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 51131384569869) (lf 1116988376643207214) (lf 51131384569869) (lf 51131384569869)) (node (lf 131405532717255) (lf 1004400584578973734) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 1044943972181000228) (lf 132507192107217) (lf 132507192107217)) (lf 3277173)) (node (node (lf 7046750245) (lf 117659958689846) (lf 7046750245) (lf 7046750245)) (node (lf 1098995421161226388) (lf 122610043633734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130777) (lf 127557845188700) (lf 16712130777) (lf 16712130777)) (lf 1409187))))) (node (node (node (node (node (lf 90117) (lf 13087637600) (lf 90117) (lf 90117)) (node (lf 860197) (lf 7600923351756606799930) (lf 860197) (lf 860197)) (node (lf 12618104422856248672326) (lf 1062958370959122502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018089)) (node (node (lf 11476787339) (lf 783720902826508304) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 9298140914424935563348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 666607517815701512) (lf 876645) (lf 876645)) (lf 8658067577)) (node (node (lf 10537312389) (lf 9298113859841822457880) (lf 10537312389) (lf 10537312389)) (node (lf 581699) (lf 129749620613132) (lf 581699) (lf 581699)) (node (lf 136355549880550) (lf 1044916484390027284) (lf 136355549880550) (lf 136355549880550)) (lf 3522881)) (node (node (lf 87971467575444) (lf 954863188104085558) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092566125297806) (lf 909832139229970470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 1098992666072973348) (lf 141303419314385) (lf 141303419314385)) (lf 3424633))) (node (node (node (lf 1204363) (lf 1116999922186387510) (lf 1204363) (lf 1204363)) (node (lf 12617883818) (lf 12885688384) (lf 12617883818) (lf 12617883818)) (node (lf 136354006221012) (lf 1099000918181838922) (lf 136354006221012) (lf 136354006221012)) (lf 16846250171)) (node (node (lf 5301985295) (lf 783705506442493968) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393259) (lf 129755190755423) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 1116987276057837596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1026937276495052932) (lf 909808494965243924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408036) (lf 8560136008302017871892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178833)) (node (node (lf 1269911) (lf 105564659777600) (lf 1269911) (lf 1269911)) (node (lf 131955422773392) (lf 1099000915765919782) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 972885282792177702) (lf 16577880243) (lf 16577880243)) (lf 107214061027363))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (node (lf 925743) (lf 131955220676686) (lf 925743) (lf 925743)) (node (lf 1126021967331803290) (lf 1044957723190165586) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304224719085)) (node (node (lf 87970662170760) (lf 7084252369413516525592) (lf 87970662170760) (lf 87970662170760)) (node (lf 106115557187741) (lf 122610043125768) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 9002956938666584981512) (lf 15906709733) (lf 15906709733)) (lf 3408153)) (node (node (lf 10805780617) (lf 119857237147676) (lf 10805780617) (lf 10805780617)) (node (lf 1663051) (lf 122606955348004) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 882796790993436708) (lf 15906676909) (lf 15906676909)) (lf 3440987)) (node (node (lf 6510092321) (lf 116559776055380) (lf 6510092321) (lf 6510092321)) (node (lf 8929206032956583854226) (lf 909830485197799484) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114389) (lf 7748515319844572790844) (lf 16712114389) (lf 16712114389)) (lf 878287699444989976))) (node (node (node (lf 13745036271623) (lf 1117012567442522202) (lf 13745036271623) (lf 13745036271623)) (node (lf 1466517) (lf 16643981408) (lf 1466517) (lf 1466517)) (node (lf 1826911) (lf 134155384815708) (lf 1826911) (lf 1826911)) (lf 2105591)) (node (node (lf 7748434236364146507923) (lf 1135001674298916888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9298023808194401632412) (lf 93464864047116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911047) (lf 134148203511820) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 14698111115) (lf 9298140883638609985564) (lf 14698111115) (lf 14698111115)) (node (lf 129756332376260) (lf 6376095780) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040714415) (lf 118759872757796) (lf 16040714415) (lf 16040714415)) (lf 3342691)) (node (node (lf 1368103) (lf 864786792409727022) (lf 1368103) (lf 1368103)) (node (lf 134704470319301) (lf 107758515617860) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 1044953873959944260) (lf 16577781943) (lf 16577781943)) (lf 954870333855924252)))) (node (node (node (node (lf 155659) (lf 136352529481848) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 12483035194) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804250415315) (lf 1004417079669555274) (lf 135804250415315) (lf 135804250415315)) (lf 2056315)) (node (node (lf 13624500363) (lf 11543904272) (lf 13624500363) (lf 13624500363)) (node (lf 12953510041) (lf 981902372954128470) (lf 12953510041) (lf 12953510041)) (node (lf 876579) (lf 846751500763168776) (lf 876579) (lf 876579)) (lf 8658034785)) (node (node (lf 7822122132367603810436) (lf 1080947480969609240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1630403) (lf 122605478903828) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 7674593213570546450452) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 103364831715476) (lf 1116992774689718326) (lf 103364831715476) (lf 103364831715476)) (node (lf 62128917192783) (lf 1004417077253636134) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837136) (lf 127557845188644) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3187075))) (node (node (node (lf 1089541) (lf 981891933633462330) (lf 1089541) (lf 1089541)) (node (lf 15839232173) (lf 927847082797678656) (lf 15839232173) (lf 15839232173)) (node (lf 136354006204568) (lf 122610043715664) (lf 136354006204568) (lf 136354006204568)) (lf 70926889361469)) (node (node (lf 13892722831) (lf 864770299735310352) (lf 13892722831) (lf 13892722831)) (node (lf 7010609527555859234970) (lf 105012487553032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 972880882732335112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 10330320810210796666888) (lf 100066027552796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736550504854511682) (lf 945837291984273428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 8560172037099036901396) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451)) (node (node (lf 1826967) (lf 13825835086) (lf 1826967) (lf 1826967)) (node (lf 102157552558725185994768402) (lf 122606955757610) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 972891879862042662) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107213927612432))) (node (node (node (lf 4764917767) (lf 963883583041880142) (lf 4764917767) (lf 4764917767)) (node (lf 532497) (lf 131955623329876) (lf 532497) (lf 532497)) (node (lf 53332555816989) (lf 14967046236) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131196)) (node (node (lf 936836693155233928) (lf 9150287705672744402968) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980091067) (lf 1044909887320743944) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 8707908112678497615880) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 7969714099905612644488) (lf 138548935098396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12175328513094792527882) (lf 122608700391460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 91265639432228) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 10805780625) (lf 117659287683158) (lf 10805780625) (lf 10805780625)) (node (lf 64327672045651) (lf 1044938474623066172) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 909830484996472892) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878301993096364056))) (node (node (node (lf 684626317392527492) (lf 136352529055840) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16443138197) (lf 138555109113976) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 1099005867393450088) (lf 778319) (lf 778319)) (lf 2056439)) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 108858027065356) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1044938474622779404) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 33537051025429) (lf 819750801236213806) (lf 33537051025429) (lf 33537051025429)) (node (lf 1695823) (lf 127558314950692) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 1098981670956531748) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)) (node (node (lf 819750800901554310) (lf 138550143057966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307415701) (lf 1062957271447494724) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926621122665) (lf 9003056050843736145988) (lf 70926621122665) (lf 70926621122665)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138821) (lf 927848737299611694) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 927843784262795322) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061571270) (lf 122610043666506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8255135803)) (node (node (lf 1206980094170578948) (lf 981879286431170576) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16711688345) (lf 1080983764853325914) (lf 16711688345) (lf 16711688345)) (node (lf 1990885) (lf 74772964999176) (lf 1990885) (lf 1990885)) (lf 17249050873)) (node (node (lf 5838659603) (lf 819749700650844188) (lf 5838659603) (lf 5838659603)) (node (lf 1459221260487139394) (lf 801722103908155412) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 6936741465019331723284) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 778267) (lf 954865387127341114) (lf 778267) (lf 778267)) (node (lf 1513271053890756686) (lf 122610043371558) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 134148203970596) (lf 7852679251) (lf 7852679251)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 9298113881832055013440) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072694859) (lf 1044957723055947856) (lf 67626072694859) (lf 67626072694859)) (lf 68726792364093)) (node (node (lf 13892968591) (lf 9664462864) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 1004393985495842824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 882780299929878536) (lf 7047258181) (lf 7047258181)) (lf 3293453)) (node (node (lf 84122774184073) (lf 105563585773596) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821735768159698950) (lf 122605479362580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 936830092528189460) (lf 15906726061) (lf 15906726061)) (lf 3342675)) (node (node (lf 1318945) (lf 16107536496) (lf 1318945) (lf 1318945)) (node (lf 133605092925651) (lf 1004411580500721714) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 1044953871946678310) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 981901280086278228) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 14362083414) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 129757339123820) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609204256956)) (node (node (lf 3422773267) (lf 837764098891923480) (lf 3422773267) (lf 3422773267)) (node (lf 16980123837) (lf 1098953083654496264) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 118757188075532) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 6107389979) (lf 8043735265026314502172) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 122609103093796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 909820588183601188) (lf 16175194347) (lf 16175194347)) (lf 3408225)) (node (node (lf 303139) (lf 131952938975328) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 909834883244310596) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 118759873019964) (lf 7986798647) (lf 7986798647)) (lf 1080971123154092056))) (node (node (node (lf 83572548509830) (lf 1135043458626453624) (lf 83572548509830) (lf 83572548509830)) (node (lf 16443220117) (lf 981897974907617358) (lf 16443220117) (lf 16443220117)) (node (lf 70925010313297) (lf 74769206706184) (lf 70925010313297) (lf 70925010313297)) (lf 2023663)) (node (node (lf 10182981046450943836164) (lf 116558433779736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 115455096930316) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 127557845188620) (lf 8121098345) (lf 8121098345)) (lf 3391803)) (node (node (lf 33537050976269) (lf 954858790057574446) (lf 33537050976269) (lf 33537050976269)) (node (lf 43435743043599) (lf 134155384815652) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 1044942872669356068) (lf 7584161873) (lf 7584161873)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 7896071254737473241142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972894631594852500) (lf 909835982755938374) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693423836756607080) (lf 1044953874899468370) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 100067102187574)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 9298239979323086733370) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798001593970114710) (lf 1044957722653294666) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971)) (node (node (lf 3154255887) (lf 1135001673762045968) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 122604673818632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887)) (lf 17249018049)) (node (node (lf 12282159251) (lf 963864888726962204) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 1004406080929234964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 7674692292762348781588) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 1319063) (lf 1135009372222488634) (lf 1319063) (lf 1319063)) (node (lf 16174948559) (lf 1062954526560845862) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 972880884745601062) (lf 16577896691) (lf 16577896691)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 9298239982621621616704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 122610043732050) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672121417788)) (node (node (lf 5435957261) (lf 8043735258429244735504) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860061) (lf 909801897895477256) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 972891877848776712) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 88520954912905) (lf 8855301932278463594524) (lf 88520954912905) (lf 88520954912905)) (node (lf 963883583311200390) (lf 1062972117538930708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091565) (lf 1098997066267262996) (lf 139104396091565) (lf 139104396091565)) (lf 3490135)) (node (node (lf 6509830173) (lf 1080977171810222158) (lf 6509830173) (lf 6509830173)) (node (lf 133605361377491) (lf 122610043469874) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662549) (lf 1098971775352143914) (lf 16443662549) (lf 16443662549)) (lf 89619862126608))) (node (node (node (lf 11208417415) (lf 117660831187030) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 131956025983066) (lf 16308953267) (lf 16308953267)) (node (lf 12839492374438441861204) (lf 127558314950748) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1007711)) (node (node (lf 14161207443) (lf 963864888458526744) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 6375637004) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 103358119837708) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 14698127515) (lf 8043744272225569259548) (lf 14698127515) (lf 14698127515)) (node (lf 15906463941) (lf 122609640030244) (lf 15906463941) (lf 15906463941)) (node (lf 16040943823) (lf 936846584397053988) (lf 16040943823) (lf 16040943823)) (lf 3514795)) (node (node (lf 1368227) (lf 1135039059036438640) (lf 1368227) (lf 1368227)) (node (lf 64327135043605) (lf 945863680263340100) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 9003056046445689634876) (lf 16712130775) (lf 16712130775)) (lf 878301993364799516))) (node (node (node (lf 5033271307) (lf 774704907478597648) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544503480342) (lf 8043744303011894837332) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12987084341976450695200) (lf 74772964802568) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1958079)) (node (node (lf 14295408787) (lf 131951596797976) (lf 14295408787) (lf 14295408787)) (node (lf 17248559293) (lf 6376095756) (lf 17248559293) (lf 17248559293)) (node (lf 1117024664621465828) (lf 936830091722522644) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375425)) (node (node (lf 85837127537679366701088780) (lf 1135002775152721966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 131405532717199) (lf 860290894061338662) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 118760812396580) (lf 132507192074449) (lf 132507192074449)) (lf 3309941)) (node (node (lf 319497) (lf 12214599734) (lf 319497) (lf 319497)) (node (lf 1098997070629994644) (lf 108858027245638) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018101) (lf 134154915053660) (lf 17249018101) (lf 17249018101)) (lf 1597612))))) (node (node (node (node (node (lf 155653) (lf 131952939393136) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 7822284280641524072506) (lf 7046733833) (lf 7046733833)) (node (lf 12618104422856248672278) (lf 1062972120894373958) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018073)) (node (node (lf 13624270987) (lf 819749699845537808) (lf 13624270987) (lf 13624270987)) (node (lf 1581239) (lf 1080980466318442580) (lf 1581239) (lf 1581239)) (node (lf 876647) (lf 9002677715489687502856) (lf 876647) (lf 876647)) (lf 8658067553)) (node (node (lf 117108525670533) (lf 981868288093667352) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 134148203995148) (lf 614467) (lf 614467)) (node (lf 136355549880548) (lf 1098959680723779604) (lf 136355549880548) (lf 136355549880548)) (lf 3547567)) (node (node (lf 846764701413228692) (lf 963870387358842934) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8781650092566125265038) (lf 909818390569893926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 118761349333028) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3449251))) (node (node (node (lf 1597579) (lf 1135014320695902262) (lf 1597579) (lf 1597579)) (node (lf 129754989961386) (lf 131954281152576) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311374647448) (lf 945870277333106768) (lf 119311374647448) (lf 119311374647448)) (lf 16846119099)) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 74773166129160) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (lf 3219847)) (node (node (lf 1253401) (lf 1135001674567352348) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1004413777510744084) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 8707709960891962720276) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3211601)) (node (node (lf 1269903) (lf 1080969475228827712) (lf 1269903) (lf 1269903)) (node (lf 1728595) (lf 1004410480452206634) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 8560172046994641551398) (lf 16846315731) (lf 16846315731)) (lf 131954482479139))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 4362461201) (lf 136353267253326) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956382669815962) (lf 1062964968028889170) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653501)) (node (node (lf 936836693155233928) (lf 85772107743256) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139101174472891) (lf 74773166784520) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 1044953869933412360) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 119307817394313) (lf 10469769244) (lf 119307817394313) (lf 119307817394313)) (node (lf 58829979639883) (lf 122607492284452) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484269) (lf 909818389160312868) (lf 16980484269) (lf 16980484269)) (lf 3539291)) (node (node (lf 10805813401) (lf 1080980470345105492) (lf 10805813401) (lf 10805813401)) (node (lf 8929206034056095482002) (lf 1004418178241675324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 972885284268572732) (lf 16980549861) (lf 16980549861)) (lf 94568939978776))) (node (node (node (lf 1677860873) (lf 1135026965952036954) (lf 1677860873) (lf 1677860873)) (node (lf 2007219) (lf 16912449632) (lf 2007219) (lf 2007219)) (node (lf 794719) (lf 1062977062656868447) (lf 794719) (lf 794719)) (lf 2105583)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 97862910623756) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 1044926379994693644) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 14698373275) (lf 1080949679992864796) (lf 14698373275) (lf 14698373275)) (node (lf 15839396042) (lf 14966030372) (lf 15839396042) (lf 15839396042)) (node (lf 8855513644349823500462) (lf 103360267517988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 3691372583) (lf 113261375242286) (lf 3691372583) (lf 3691372583)) (node (lf 117112149942421) (lf 122608700588100) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1098997069488488516) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628)))) (node (node (node (node (lf 286739) (lf 878301994572759086) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415303) (lf 945866978798223434) (lf 135804250415303) (lf 135804250415303)) (lf 8389615731)) (node (node (lf 9887580933094851559428) (lf 927836090902626320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1581209) (lf 9298140915524447191126) (lf 1581209) (lf 1581209)) (node (lf 106994141370981130044981282) (lf 882780298319003656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658034753)) (node (node (lf 1237015) (lf 1134990677303361560) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 860278798225293332) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 7748380189865518874644) (lf 7449960523) (lf 7449960523)) (lf 3260741)) (node (node (lf 270359) (lf 1135007173199233078) (lf 270359) (lf 270359)) (node (lf 53331750412305) (lf 945860936248999974) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 134154915053604) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3219847))) (node (node (node (lf 872488965) (lf 1080971125435793466) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9298086860234290741312) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 114355585384528) (lf 1794139) (lf 1794139)) (lf 68727329366109)) (node (node (lf 11745222795) (lf 113259361976336) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 74773166325768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 846751502910849032) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 1261025489527685140) (lf 102265050841116) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12027664488512300269574) (lf 1004418175557320724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 9002893894868871446548) (lf 139104396091627) (lf 139104396091627)) (lf 3227987)) (node (node (lf 1564815) (lf 14228488276) (lf 1564815) (lf 1564815)) (node (lf 102158438002440724053245970) (lf 1044957720505810986) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 8560226090190170095654) (lf 2007157) (lf 2007157)) (lf 878297594512916496))) (node (node (node (lf 4765048839) (lf 113260637192270) (lf 4765048839) (lf 4765048839)) (node (lf 925761) (lf 136353669906516) (lf 925761) (lf 925761)) (node (lf 68725718605909) (lf 127557845188703) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975676)) (node (node (lf 114359947894920) (lf 9297861658262689251352) (lf 114359947894920) (lf 114359947894920)) (node (lf 139100906021037) (lf 1044957718224109576) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 81366276538380) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 1269787) (lf 7896134290838605381660) (lf 1269787) (lf 1269787)) (node (lf 12175328519691862294538) (lf 108858027065380) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 1044926379994693668) (lf 7584210991) (lf 7584210991)) (lf 3342685)) (node (node (lf 12953329817) (lf 1117010366875762774) (lf 12953329817) (lf 12953329817)) (node (lf 51132995624981) (lf 1044957721713770556) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 936852082760745020) (lf 2023543) (lf 2023543)) (lf 878304192119652376))) (node (node (node (lf 684626317392527492) (lf 138551552344160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1548437) (lf 8043735292514105196622) (lf 1548437) (lf 1548437)) (node (lf 1827035) (lf 1099008059235991647) (lf 1827035) (lf 1827035)) (lf 2056431)) (node (node (lf 10182728842672787832836) (lf 9150422813661565763608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581247) (lf 111057050353676) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 118761215098892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506487)) (node (node (lf 51129237069845) (lf 837765199745728558) (lf 51129237069845) (lf 51129237069845)) (node (lf 44535523139655) (lf 129749620613156) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 945863679390810148) (lf 7584194665) (lf 7584194665)) (lf 3260781)) (node (node (lf 1035927981531652258) (lf 1080959575597514798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 134704738771093) (lf 1062972120760156228) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693423836756623476) (lf 9003074065242245660740) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1135014318951071772)))) (node (node (node (node (lf 1204357) (lf 954870335063883822) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 963872581281824826) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191327264458147414166) (lf 111057050501194) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980599027)) (node (node (lf 1206980094371930116) (lf 94567664451600) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 136352328237208) (lf 1135026961187078234) (lf 136352328237208) (lf 136352328237208)) (node (lf 1876163) (lf 1044909887320260616) (lf 1876163) (lf 1876163)) (lf 17249050865)) (node (node (lf 5838921751) (lf 864785696924631068) (lf 5838921751) (lf 5838921751)) (node (lf 1459212463387459588) (lf 1004400583371014164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846266603) (lf 7231970434992514236436) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 188431) (lf 102266124894266) (lf 188431) (lf 188431)) (node (lf 1513262256791076880) (lf 105014501277734) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679219) (lf 1062977062656868388) (lf 7852679219) (lf 7852679219)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 963875879816708160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 1062963868517261392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419804)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 882780300131205128) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149)) (lf 3326221)) (node (node (lf 10268893321) (lf 7600923335263932383260) (lf 10268893321) (lf 10268893321)) (node (lf 127008023109831) (lf 1044916484390510612) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 972892978165727252) (lf 16175177957) (lf 16175177957)) (lf 3359063)) (node (node (lf 2214830105) (lf 16644407416) (lf 2214830105) (lf 2214830105)) (node (lf 118211795902611) (lf 1004413779524010034) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 1044926379995136038) (lf 16712114419) (lf 16712114419)) (lf 927831143100301328))) (node (node (node (lf 13355786375) (lf 116561319559252) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 131955757547606) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 134154915053663) (lf 53332555767837) (lf 53332555767837)) (lf 1056887)) (node (node (lf 5570453523) (lf 864785696656195608) (lf 5570453523) (lf 5570453523)) (node (lf 106115557073053) (lf 1099000913752653832) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274567) (lf 1044916484389896204) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 10537361555) (lf 954848889352650780) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 114355585286180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1044928579017981988) (lf 16175194343) (lf 16175194343)) (lf 3440993)) (node (node (lf 319523) (lf 136350985551968) (lf 319523) (lf 319523)) (node (lf 64327672045637) (lf 1004413780731969604) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 1044953873423073340) (lf 7986667575) (lf 7986667575)) (lf 1116999920173121560))) (node (node (node (lf 83572548509828) (lf 774702708455309328) (lf 83572548509828) (lf 83572548509828)) (node (lf 134153036513428) (lf 1080977167783559246) (lf 134153036513428) (lf 134153036513428)) (node (lf 70925010313249) (lf 846751500762972168) (lf 70925010313249) (lf 70925010313249)) (lf 2023647)) (node (node (lf 10182981046451145187332) (lf 117657945423896) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581121) (lf 122609640030220) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 127550328897548) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506491)) (node (node (lf 51129237020685) (lf 95669055127598) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912858300615) (lf 860280998456541222) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 1062957271447273508) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3482023)) (node (node (lf 319525) (lf 864791190456238134) (lf 319525) (lf 319525)) (node (lf 1098997070630109332) (lf 1004413780866187334) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130805) (lf 1098997070428012626) (lf 16712130805) (lf 16712130805)) (lf 107214598930486)))) (node (node (node (node (lf 1204359) (lf 927848737836482614) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 113262583201856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043093) (lf 1062960569982378058) (lf 136903762043093) (lf 136903762043093)) (lf 16846315739)) (node (node (lf 5301739535) (lf 7084333429808762830864) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550600218) (lf 122605479125012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 7674593206973476683784) (lf 1892547) (lf 1892547)) (lf 17248952513)) (node (node (lf 14429642899) (lf 981879287236476956) (lf 14429642899) (lf 14429642899)) (node (lf 15369674949) (lf 882786897200971796) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 7748479269057321205780) (lf 16846250155) (lf 16846250155)) (lf 3260747)) (node (node (lf 1319055) (lf 12886310976) (lf 1319055) (lf 1319055)) (node (lf 14027448465) (lf 1062972118746890278) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 8560136018197622521894) (lf 16846332147) (lf 16846332147)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 14631329882) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 117661569302606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967331868874) (lf 115455097012306) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 114852675792886373586534460)) (node (node (lf 5435957257) (lf 1080943082923098128) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311901) (lf 1004413776705437704) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 10268876937) (lf 113260167282716) (lf 10268876937) (lf 10268876937)) (node (lf 1035941177349128326) (lf 1099000914557960212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 1044916484390486036) (lf 16175177901) (lf 16175177901)) (lf 3539287)) (node (node (lf 4362346521) (lf 1117005968829251662) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056162730178) (lf 1044957721042681906) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 972880885550907442) (lf 139104933028053) (lf 139104933028053)) (lf 1080953530431176720))) (node (node (node (lf 13355901063) (lf 1117010368419266646) (lf 13355901063) (lf 13355901063)) (node (lf 16308986035) (lf 136354072559706) (lf 16308986035) (lf 16308986035)) (node (lf 12839366271999406669852) (lf 129749620613212) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 974959)) (node (node (lf 12013756563) (lf 94568201322520) (lf 12013756563) (lf 12013756563)) (node (lf 16980091053) (lf 14965571596) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 107756703219724) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 12550627475) (lf 963856088607408156) (lf 12550627475) (lf 12550627475)) (node (lf 15906513093) (lf 14497079332) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 118759201587236) (lf 16040943791) (lf 16040943791)) (lf 3539297)) (node (node (lf 1400995) (lf 1135043457082949752) (lf 1400995) (lf 1400995)) (node (lf 119311307530437) (lf 1004418178778546244) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 972892981386952772) (lf 16577880279) (lf 16577880279)) (lf 878304192388087836))) (node (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (node (lf 12282388647) (lf 963886874932985940) (lf 12282388647) (lf 12282388647)) (node (lf 106390194929471084095471648) (lf 1044909887320064008) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1827007)) (node (node (lf 10537345173) (lf 136349643374616) (lf 10537345173) (lf 10537345173)) (node (lf 1153027620231151776) (lf 14966030348) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465828) (lf 945837291111481364) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 837769597792239670) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405532684431) (lf 882810541465698342) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 1044946171204288548) (lf 141303419347177) (lf 141303419347177)) (lf 3342709)) (node (node (lf 860199) (lf 131953610063926) (lf 860199) (lf 860199)) (node (lf 1761367) (lf 122608834805830) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 1099005866923688040) (lf 136905641238745) (lf 136905641238745)) (lf 117660831809622))))) (node (node (node (node (node (lf 548869) (lf 131954482970736) (lf 548869) (lf 548869)) (node (lf 860169) (lf 864793389479493690) (lf 860169) (lf 860169)) (node (lf 12618104422856248573974) (lf 1099000917913403462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712016089)) (node (node (lf 11476885643) (lf 837764098355052560) (lf 11476885643) (lf 11476885643)) (node (lf 1499289) (lf 1135023662652194900) (lf 1499289) (lf 1499289)) (node (lf 942183) (lf 747672307484622856) (lf 942183) (lf 942183)) (lf 8658067521)) (node (node (lf 14295474325) (lf 9150566928849641881624) (lf 14295474325) (lf 14295474325)) (node (lf 680003) (lf 134155384815628) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 6936723450620822208532) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 103364831715482) (lf 100067101638710) (lf 103364831715482) (lf 103364831715482)) (node (lf 8781650092016033906830) (lf 1004413778718703654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 115454895603748) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506553))) (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (node (lf 15839109290) (lf 136352327729216) (lf 15839109290) (lf 15839109290)) (node (lf 1117012018962530456) (lf 1004418179583852624) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 9298289549712696230074)) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109995) (lf 666607518017028104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 7453250292487068925960) (lf 1990851) (lf 1990851)) (lf 3260675)) (node (node (lf 13745439023113) (lf 8855220867485170778140) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687948871) (lf 936830092729516052) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 972885281584218132) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244369)) (node (node (lf 1826971) (lf 1116998272247857216) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 936842187357421610) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 9002893904764476096550) (lf 16846315699) (lf 16846315699)) (lf 878285499884830736))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 7583834159) (lf 119860995244116) (lf 7583834159) (lf 7583834159)) (node (lf 53332555817045) (lf 1099000918718709842) (lf 53332555817045) (lf 53332555817045)) (lf 139104664527037)) (node (node (lf 114358941237384) (lf 8043483061248158040088) (lf 114358941237384) (lf 114358941237384)) (node (lf 12685107373) (lf 122604674056200) (lf 12685107373) (lf 12685107373)) (node (lf 15638241477) (lf 1044909887320719368) (lf 15638241477) (lf 15638241477)) (lf 3490073)) (node (node (lf 14563942553) (lf 131951865233436) (lf 14563942553) (lf 14563942553)) (node (lf 12175328519692063694914) (lf 122608163455012) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298240007368016167084) (lf 936839987327189028) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178845)) (node (node (lf 10805813393) (lf 1117009267364134996) (lf 10805813393) (lf 10805813393)) (node (lf 1744981) (lf 122610043551804) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 882808887232200764) (lf 16980549845) (lf 16980549845)) (lf 107213927677976))) (node (node (node (lf 84122371432583) (lf 131952334995552) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685041813) (lf 136355548954736) (lf 12685041813) (lf 12685041813)) (node (lf 778331) (lf 1062977070374420584) (lf 778331) (lf 778331)) (lf 2105567)) (node (node (lf 15944596496403) (lf 100065759117336) (lf 15944596496403) (lf 15944596496403)) (node (lf 516155) (lf 103360468844556) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 936852081955274764) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 8043618171440365453450) (lf 1134992876326617116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15839346884) (lf 127556167467044) (lf 15839346884) (lf 15839346884)) (node (lf 1974385) (lf 1044938474622779428) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 100617059360903) (lf 11677728814) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704470319253) (lf 1044942872669577284) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 1044942872669552708) (lf 2039929) (lf 2039929)) (lf 981891931620196380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678277678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 136351925076026) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311441649815) (lf 1004418179181199434) (lf 119311441649815) (lf 119311441649815)) (lf 8389615707)) (node (node (lf 1206973497100812292) (lf 954857688666898448) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 2040001) (lf 1117010363385905238) (lf 2040001) (lf 2040001)) (node (lf 1892581) (lf 936823494652755976) (lf 1892581) (lf 1892581)) (lf 8657969249)) (node (node (lf 3691192343) (lf 9298275989428408090648) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 1004393986301149204) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 972868788909555732) (lf 8255266891) (lf 8255266891)) (lf 3293509)) (node (node (lf 778273) (lf 864793394579767354) (lf 778273) (lf 778273)) (node (lf 62127843434513) (lf 1004418176765280294) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011597586640) (lf 127550328897572) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 1116999922454822970) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 954868680561950784) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 122609505894480) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077)) (node (node (lf 11745222791) (lf 117657408552976) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 122604673597448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 8560136001704948105224) (lf 7315726437) (lf 7315726437)) (lf 3178765)) (node (node (lf 1261025489527685128) (lf 837755299040804892) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12027736546106338197510) (lf 122610043224084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 972888580119150612) (lf 16175177963) (lf 16175177963)) (lf 3277139)) (node (node (lf 1826959) (lf 14362706006) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 1062972119015325738) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 9002956955159259398182) (lf 68727597867093) (lf 68727597867093)) (lf 878301992559493136))) (node (node (node (lf 9597689991) (lf 1080977171206242382) (lf 9597689991) (lf 9597689991)) (node (lf 925713) (lf 138552693194836) (lf 925713) (lf 925713)) (node (lf 51133398294557) (lf 127558315868264) (lf 51133398294557) (lf 51133398294557)) (lf 1153060609606910140)) (node (node (lf 3422724115) (lf 783720903363379224) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 1062924286098661384) (lf 12953559213) (lf 12953559213)) (node (lf 1099008067021611204) (lf 846758097832804364) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359007)) (node (node (lf 3959660571) (lf 8043708243428550230044) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 122608834625572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 1062940778772611108) (lf 7449927727) (lf 7449927727)) (lf 3318163)) (node (node (lf 12953329809) (lf 119858310938714) (lf 12953329809) (lf 12953329809)) (node (lf 64327135158341) (lf 1062972120223285308) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 972892980850081852) (lf 8121147479) (lf 8121147479)) (lf 13087473688))) (node (node (node (lf 79174032212100) (lf 1117024662070427760) (lf 79174032212100) (lf 79174032212100)) (node (lf 2007229) (lf 954876377143345230) (lf 2007229) (lf 2007229)) (node (lf 1827031) (lf 1099008066416705644) (lf 1827031) (lf 1827031)) (lf 2056415)) (node (node (lf 83418980732527781374738436) (lf 105563317338136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 114355585286156) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 114355383959564) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 51129505521685) (lf 864786797510000686) (lf 51129505521685) (lf 51129505521685)) (node (lf 61028331806791) (lf 129757338239012) (lf 61028331806791) (lf 61028331806791)) (node (lf 8657969261) (lf 118760409694244) (lf 8657969261) (lf 8657969261)) (lf 3342701)) (node (node (lf 1035923583015338118) (lf 9298239972726016966702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134704470204565) (lf 1098986069003329604) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693419988264583272) (lf 1044953874765250640) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 95669055676462)))) (node (node (node (node (lf 1335429) (lf 963877534318641198) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 1080966172667281466) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571222) (lf 122609103241290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980599019)) (node (node (lf 1171471) (lf 1080958478233501712) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1135039055815114848) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1062924286098178056) (lf 1876131) (lf 1876131)) (lf 17249050817)) (node (node (lf 12282175639) (lf 11544002588) (lf 12282175639) (lf 12282175639)) (node (lf 1459221259480481796) (lf 846758098034458644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 7305757411287486660628) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 1080966176693944378) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1513271052884099088) (lf 122606687322150) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332403) (lf 1099005860212703268) (lf 8255332403) (lf 8255332403)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 13087801408) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1080969471202164800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 1062972121565462608) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419772)) (node (node (lf 1140957193) (lf 136349106503696) (lf 1140957193) (lf 1140957193)) (node (lf 35738222026781) (lf 1004410478170505224) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 9002893888271801679880) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 119307280507017) (lf 7822284264148849655836) (lf 119307280507017) (lf 119307280507017)) (node (lf 118211393151111) (lf 1044957719029415956) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057823917) (lf 118757188665364) (lf 132507057823917) (lf 132507057823917)) (lf 3408215)) (node (node (lf 2214830097) (lf 16912842876) (lf 2214830097) (lf 2214830097)) (node (lf 133605361361107) (lf 936846585403932722) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 8707908129171172032550) (lf 139104664576213) (lf 139104664576213)) (lf 927848735286345744))) (node (node (node (lf 11208351879) (lf 1135023667417153620) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 138552827412566) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 134155385634932) (lf 68725987057693) (lf 68725987057693)) (lf 1056863)) (node (node (lf 14161191059) (lf 11543969816) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472877) (lf 81370235961356) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274535) (lf 91262015537164) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 10537361547) (lf 8855392004271011168284) (lf 10537361547) (lf 10537361547)) (node (lf 14027415749) (lf 122609505796132) (lf 14027415749) (lf 14027415749)) (node (lf 16175194319) (lf 1062942977795899428) (lf 16175194319) (lf 16175194319)) (lf 3473761)) (node (node (lf 352291) (lf 138550008840288) (lf 352291) (lf 352291)) (node (lf 51132995510293) (lf 936856481008582724) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 1098997068951617596) (lf 16712130803) (lf 16712130803)) (lf 1135014318682636312))) (node (node (node (lf 1138699) (lf 83572547584016) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 1117005965339394126) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695248) (lf 882780298318807048) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2023615)) (node (node (lf 10537312403) (lf 119856968712216) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 14496292876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 846758097832935444) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 51131384569877) (lf 1080959579624177710) (lf 51131384569877) (lf 51131384569877)) (node (lf 131405666967751) (lf 860285396503117862) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 1098986069003108388) (lf 132507192107241) (lf 132507192107241)) (lf 3178869)) (node (node (lf 2617548809) (lf 9298023804341949300790) (lf 2617548809) (lf 2617548809)) (node (lf 9002984002601856041108) (lf 1004418178912763974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130793) (lf 9003056058540317540434) (lf 16712130793) (lf 16712130793)) (lf 105564660326464)))) (node (node (node (node (lf 1335431) (lf 963877534855512118) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 116561118134336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441764505) (lf 1062972121162809418) (lf 119311441764505) (lf 119311441764505)) (lf 16846315707)) (node (node (lf 5301723147) (lf 95667175669776) (lf 5301723147) (lf 5301723147)) (node (lf 103916399648939) (lf 127558314950719) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 972868788104249352) (lf 1892515) (lf 1892515)) (lf 1157563659344281792)) (node (node (lf 12282159239) (lf 94568469757980) (lf 12282159239) (lf 12282159239)) (node (lf 14295801989) (lf 1004410478975811604) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 972880883537641492) (lf 15772246187) (lf 15772246187)) (lf 3293515)) (node (node (lf 1564833) (lf 954868685662224448) (lf 1564833) (lf 1564833)) (node (lf 132505178595473) (lf 1098983323579875366) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662547) (lf 9002857875967457067046) (lf 16443662547) (lf 16443662547)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 1335392) (lf 10000343173) (lf 10000343173)) (node (lf 532527) (lf 119860592590926) (lf 532527) (lf 532527)) (node (lf 999919527894007962) (lf 122609640112210) (lf 999919527894007962) (lf 999919527894007962)) (lf 139105067245805)) (node (node (lf 114908697059465) (lf 774704908015468568) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953559227) (lf 936823495659749384) (lf 12953559227) (lf 12953559227)) (node (lf 7852564517) (lf 945830694713180168) (lf 7852564517) (lf 7852564517)) (lf 3326229)) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (node (lf 1035945575395639430) (lf 105014500835364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 9003056024455457079316) (lf 16980484325) (lf 16980484325)) (lf 3359067)) (node (node (lf 6509830169) (lf 1135020367338766414) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 1099000916571226162) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 1044953872751984690) (lf 16980582645) (lf 16980582645)) (lf 1080971122617221136))) (node (node (node (lf 13356032135) (lf 1135024766928781398) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 138553095848026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 129757338239068) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 115457138689183988937637950)) (node (node (lf 14161240211) (lf 1080958478770372632) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 105014500835340) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 14495809548) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 14698111123) (lf 9298122869240100470812) (lf 14698111123) (lf 14698111123)) (node (lf 129756332376260) (lf 14496292900) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040911055) (lf 1044932977064558628) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1466531) (lf 105564793733166) (lf 1466531) (lf 1466531)) (node (lf 134704738771155) (lf 118760409915460) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880247) (lf 8560235113882099269700) (lf 16577880247) (lf 16577880247)) (lf 13087506460))) (node (node (node (lf 5033287691) (lf 7822122127965194256400) (lf 5033287691) (lf 5033287691)) (node (lf 12282290327) (lf 9298122900026426048596) (lf 12282290327) (lf 12282290327)) (node (lf 12987084341976450596896) (lf 666607514057605128) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445859000902036996286)) (node (node (lf 117108525703317) (lf 138548666662936) (lf 117108525703317) (lf 117108525703317)) (node (lf 1597507) (lf 127550328922124) (lf 1597507) (lf 1597507)) (node (lf 131957033582820) (lf 118757188206612) (lf 131957033582820) (lf 131957033582820)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 12215222326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8781650092566125297862) (lf 1004410480183771174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 118761215098916) (lf 132507057856721) (lf 132507057856721)) (lf 3252619)) (node (node (lf 7046750217) (lf 138550679928886) (lf 7046750217) (lf 7046750217)) (node (lf 65426781003847) (lf 1044943972181205062) (lf 65426781003847) (lf 65426781003847)) (lf 16712114409) (lf 119859855065178))))))
set_option maxRecDepth 524288 in
private def p21383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de23a5c7710e951d263bf87488e4f1dfc393471b8efe1c6a392c78d0e4912363c5848c8d431e2c350472b8f161caa32fc7a10cbd1d863cf865e8ebf1e7432f46d58f32197a246c75f09191b4e3b0848c832f1b4c0cb46d18daa065a367c6d1032d1ab63678196801f1ab400746a78d4e003a350c6a1001d3b0e1aa837506d10a6e173829a853b0b9c14e443588ce10d2201c469080510162348404880f11a42034349860a0d221a6c30506990d1e1828346875f0c1c1d74ec188ca11ea23bc46508ed11e623284789b43070c6d04d7185de35c2191c30906453a260ed8e889d2b077474a4d8785de361a72cc4eb1cb13afe0e78e6c9cbb16a472e4e33860238ca75ec4bb1c6d38fe02a8e3e86630c0c1984e5788da395a2c7c2f30b1d383e2638e0e846f0bcc11b423d85e608f21c3c471070d086e0ee821a8433077410c443d88da10f21aac30d06a90e06238838086ff11c41bf438588e20e12141c2f105050ace17782b2855b0bbc15642ab85de0aaa0f8c1db03e107b60ed81ec83e7076c0f9421d83ba08721e2c30f07890efe18783be83d7076c0f5433f86160cfa20dc46f083510662378418882f11bc20b42c385de0b0a12fc1df04bd087e0ee821e867b0c2c19e433986160ce219dc30b06750f0e18783c2882711bc209441588de1052222c46d088911062368440887f11b421f444388da110a1a0c30b06810ef618783bc9cfb077473e42d983920b62716c46f1c59149e0ed85269d7715642c64eb98196015c0f74eb7825a3ad63aa86c58f0a1b1211cc1eb03e2139411c4eb3846a02bc054806a9d6300ec18c473b8eb61cea375c7850dd53abe2ac85869d5b08341554eab8396032a688c5b106321c3c3bd4d099a123442754c1c905f93a9e0e682fc9d4b1af43bd434180be13ac1a04ea3815e02b4014431986020c62750c49d004207ba6d0c4650d2211ea686cd0d07a60f3c6934d0d9a6a0f6c6ee4d099a1234341ed8da09a130f4c1e78d089bbf0bcc054858e8e6f053c0be43a787b60f4c6ef416382c602940d8418d8d1611a474e83a70e7e1d043cd87930ea21cdc23d818d08093a7e26185008d9b1c143664e9d82a6184c1d384349ae3186c1564cfd99fa35b467c83cd1ae111fe232847e864701041914e9b88de108a74cc4e10a013a5e6f18d3907ae37e22aac5550aa612aa641c7550f071e143c14c7b88ca06ec22a847a98e33a5c63d817702f231c263dcc8302e631ea74bcc8118ea05d46564e93819a1c1a6d7c301007603c466483189b4f3a4c4914d119a2236bc1e88da69d2b0c3428f84aa9d27269c15b8998855f0bbc15747638a1601e4246820b0ec61b8e37c86e29d230064010806a9d1f3a1c7444e8d9b0a0f246b74e8b88de109a744c05303e10ef6236846f07793a1e27484e50cfd09560ec825487830c3c06b83c09b0f186c1574cfd9b0e33f41e48d009b0f0f5c1e88d869ca31a547284e85861e0f02741c03f027e01c2740c30b09be0cf273fc1db09c207b2158c2ef056139f628f808b043939ee0e380c884770bcc11d4e79846e39de2b0855d09550c5618083149ceb38643574e73806e0c6e25c831a8e1f1d3c3874e2981a200e41e98e2f1c5203c235ec74f0d7939c618081751c66392c664c7110d7f1be435f4cbf997e33241e78cb29cdf126424d86269c1313ac7044e6d8152032216cc2d91cd71a5c17e4e698d0e0bda733c1cf05f9399618084b9062d390e03c8e429cc7386436b4e618c2a1a4c33f4e5f8bee180c33f46e58102082a066c78b0dc9031e066819d018d2276121824d113937b672f84bf097637b272fcd75096e35da72ec0e1078909e617482789cb700c418b4e5984fa3822364c7930d91185630b8615095507be0ed81ee9c13076c70444fd898a17fc27e443782a210da1c1c47101660e0a72bc61d076e110272ac0a9018d394e38087598eb61d62728c5530cfd393e23682ef0c4a19fa2dec5bd0c993936054818b839e030a0c4c1890332062a71ec48d1c7a14a2725c3db019e03ca198c4d9009a0cc2724c5590b15391e30d867e9c8b18b42944e43805a02e40474e418d461c1a71fc495091e0cf271ec7670f161d7a71dc62d07b216ca71cc0b500d938de0e9803503c138d6385876b8efe1daa354c6a90ef216ca38bc7170f161c1a09dc56d0a4904ce09d8133036138ce25e803b07b60c6a718c57d0aee19fa717c4bf03c138b62f28121082d38ae0dd819708f61b3c3cd87509c531b6c35dc7710d75389e38b878b0d5d389608885cf025e17c4711c6c70eb61e1a710c39b1c3f155c2c5458f8ab208ea295c2e9021e174413d80758be21ba43cd878080e701d400880728a4f138413f805b03e1120e29584830a4d16262c486650b1d387628485289c37131c2658d948707158c1c14e1785e608e2329c4710ac60e1a328c6510cc2194a003c0070006385a38fc47107051b8638f86e08e271e2c38b46a38d461c4a70cc78b0dc11d9608c81b08e5f1aa439746a58d4a1d9270bc5090695385638d877f0e59384e2948e118e2e1c7e3c58766846b0bcc11a46ab8d561c7a707c3eb1c1b0c24191411f838e060a08dc11f023600a217ec2ed05f9382e2c584c30b19382602f81f085870b0c0e482fc9c0f1bc43cd878e9c0b06740d281869c0719a43308159055d3806333866102ca11026ffc1c305ed) (ReplayFast.packedGroup 6 0x3d8e26683229ec316542d84f5f898e0c8a7aec2f105e63d6e02981ea9c770e7c71d46fb85ce184436a46e98dd21bea7aacf55115b22b4520838f116522b61c8838b11593d5645a8a43071a29822d3c1dd03b608da2d1c5a70b453d46308863a9e4300a47518f209e9b071c0c34f4982ca18942204e5b8d0a396a0abc0a5014e00a20aac15702aa3d1e03480670051380616a82fc94d7175408a827a8abb08ec2ae86650585295e15d899682ff115c0bf4a458222173c2024a0f84a616b413a477389e623f23abcccb0402365232ec4c1063115d63aa87570f061dcc2f8865d0ae927ee23f88cb0ddf1bbc3ae48ed94c6291453348eb8716251a465c10f0ba209ea06fc0df1e9a1a6c34e80a90cca08ec3408285051a078c47c8a6314c227ec279852a81bf3afc7268f4d0d361a7428180a90cca08ec02986670cc6073c7a3806107123d1417688cb01b60bec146828500e23a247048013007e037c2478499093623ac7718f5491d70e2410e825f045609d429085cb07be23b420c83b1021a23ac7a48a0f129229ac15d890691d723dc46288eb11fe183c0dd844b1eb523b648388ed128336241018df891db23b4487c17702f2334a476c8c511da3d444a449079ac6080c6ea48cb9d7e0e747268f4d0152073c7a2828d119523b64a0845714ad239e090841a91973d1c332823b00a601c406f801500263d3c34d869d03c6199c330868100c20e2417682fb050a3a2424784991c0214841ac85471df210f40b381b1021a3bac465875508fe11dc0dd88c7119b112446648cb8dd6239c13d86590ba2241c47688cb121e06ec7adc2bb1cd13806115821d06ce38041aa4f59837e04ba7abc5cf0bd92616087811113093d564da88d712fe3d4e0878f4881bf00fc168818881b7037c06d81b09ea304447a44f4f808201c27a6c1cf015239347a382fd057e0b3c14682851e9a08ec0298e890932087400980709e9b02a4119855d1e97004c00d80709e931a2c775c1bf1dd53d1e70b82350ac20a147444f4585a639aa7a1c45106993d060ac82c903013cfe34e8e209e7b198430f86231c1612aa483c90f0892241a522c38b14893cee2b180b307091bce37986fc8a0b146410d45038a06123c28241e7815e079c11d4f2b8ac63caa79cc51d04391b1e36386ec9e6f055407c81829e6b114c0df8e5a9e67048420c4f318232106272dcec11cb618e232fc6ef0cbd39a63428e689e5f3a8c11d4f2d861e0c3421f4f2b816608ea794c3831cfa3a72793c3510cc219942218f25834a1c7a791c4b3062d1b3636686389e43083c70b4f1f834a110a78ec4eb00be0cfa77cc2c11df13a760598e9c9e37396c7604f19834a032a76bc6191dad04c60dd80eb026231ea78bc3ef1c193c5605280c89e2705941574efb8e721d5264eccbd191e07e464e47418e821d4a774cee906313be677d820d05fa06640ce8ef89e231a74733429d829e0a72787c15502ae00a214ec2bb05393c36087812e9cd7073c7354f0b82b6061a784c47f02633ad40984f078bba19fa2d1c5a30cfd3c160e48f038d3a0bf2780c7010eb211fa77fc1b71dfa0a6e15d829a9dfb115c342847c9d4f1a5c7534efb841a198433282b1034a3b8a77ccee30cda0ac277bc14f053b184414e4ef58a320862779c4cd1c191d9623787649de31a742c64eef82b63b5a776c52106cd3bae23f8eb5025d157611a823b0aba0872774c6df0e213b1e17b8ec7025d1e8631284448ba70454203454f8a7a162214dc611029e0b9c22b8685037611943a887530de21b243bc829d053605f40bf863b0c721e8403c850b0b2a033c29287671c320334246820b04aa174c2a786d49dcf072c0614ee581523b8e1068e168d9b1b343cb4ee182a6184c14e4edf843e089a76ec209044d3b6e0ce81a902953b6602981ee9cd339a423e4ed786a2110a0e2c1c501fe060a76ac0ab01913b4e0b2862508853b46075817c9d9f02a470b4ecd81523ab2765ce5308f93b2626285008d871b243614ec78d8e1c02762c0a9041a3ab62ac8e169d3b158c70b4e8f89c23a2273cc4c709be1402738c72f0e1939a631d8e5b8ef21d4a728c0151d09392e0278051036139160cb87609c77155c1c244378c1e10da717c6851c57115c7604e298ab208da6ffc6f70eb91e8631c84b70c751d8e0eb87628f3f1194715423983b608e20c6c5cf03191e761798e788f37076c74747999a1a379223dc68b08f51e4e25b8e3a8f2312dc722478d85de3ab20b1c46d02c51e2e2338e9c8c2f185c72842e585ca39a23c2c1d31c510c6e180831a8eff0c0472d4775807639c2372c5110dc91d6e34e858a886f119c21b474f807238ba382c03b1c9516f634985bc8417075c105434f860a0d3a23ec46508f90cae181832a84f70ba413d434b860a0d2a0f0c1d303c1095e0ec82568e070b946ff42f785ca0bda18bc301062d0c4e1808312875b0c1c1d6432d86060cb2197c303065d0cce181833287530c1c1d443ab860e0eaa368c7050da11be638287028def1c1437b46ef8e0a1bba0cbc75b032d1b2e3ad86ca8d8f1d6c363400f8df2003a36fc6f90dbd1ad637c86b48d671d3c35947318e9e1cc23b9c7750ee51ce63c287388ef31e4c3c847418f261d02379c7930de51b563cd86d48d5b1e6c356473f8f361cfa39ac79b0e691bc63cd86f08dd31e6c37447718ee2)) (q (ReplayFast.packedGroup 6 0x1b7c0f08b6a94fb00cc01b8b3712be2fa253dc1011f6929562368a4692bf132c0218e0d07d6313a3b7c3e51f6903be06880ee81eb00cc0ba83d901e90c1e1838c430ede21fe59b8fb507c2313a3c8c53d1ea91dbe580846f08da0c341838c431cba2ef4238876f18ce145c1ad835517d2316c0118775078a167c635476f960200cc1ff8bad00f211bc236830d060e310c72e8bbd019e142c62d817501261ac435a86bb0ede03bc3c883c71f6e31aa183c30716011ae623689591506112c543430796d61ae463384bb07fe2eb403c850b060e1abc35a8e190ede082c121852487ff11b4238808b8116147c1aa4307806a0ffc59b86b918ce2dec1838be910fe2b3405c8357186521fe463813f189d0c1e183887f0792316a43fc0790a1639cc3838e190482082a35cc46d08e20d6428b835b18660d545f48c5b00ee00dc1e483150e221ad458643ff81a200cc1ff8c6706b62fa462d83d108c305d407786bb0e1a0c521ffc03301a203941ff8c4f12be2fa443f8c6b07a603bc35c874918d6148433c86670342069c2388c5b030618b42308357186628862c288cc90ff03940d781a1034e0fa47b18acd06ae316c0c18c33018a0f3405c887e92bf00cc068830707a2332473943ff82ea316a1b8c40107fe0dcc1b88e44921311bc21240a19f6a310a04fc09f01421a82481c7830be1231e4818c5b08da242446381a1034e257c138818492bf09bc481c95f166e31ac62d846d1212231c083826d1f6a2f3462186310796240a4afcc6b18b611b448488c702d206840d380e507b2061413082d1177a2dac0678595007212fc07686b70d7a03343bd82550b6209dc5b3490d88de11b47d9433b88de11b423883390676126400d83549213316c3378667121224344af864c921b18a4130864704da2ef46358b3716d6033c2ca83d9097e00e40788ea50b6524263378667120b193c1378648918f231c486890508ae2422486c44b08a224324afc46f0b8e16fc2138c4e92bb3e34388495b8a720e8a47ac0c307450b8651088f518b611bc0d081a708da256c5458a7d089e11344ae8a91030e0b844e5495b98b619e4333895f12b614e42c3495f88de11b4224845314f5256e237846d14fe111c54648f5944223d423781a708da3efc52a8539038a316c4ad8a8d0896257a52aca551441256e237846d0892115c4ad4fbf944219e43338fbf0b0d332666480ee9f7f11bc29e89ca9f7b0e842c64a558cf2199c2c34a2191ea11bc52a828d049a11bc51048f588de23d27ddc05300e13ee606b83c49f6b11bc2368fb49f6f167c1de4fb581ae0efa7d9c30f1cb93ec602a833a8c7b1a1431e4faf8892254a7d6c62502ca0ac2475c2bd057623a22cbc5970c22095a23dc46508a616bc23d8c830bd92336475893c918f231c46688c89f570f8c1914e478d2a391a7d4c4ff0a02155c72f4fa789120eba3b6c7910eda1dc42c987928e631cc43734fa58dbe3af2371c51100f20d3439086e30d6a082c120808e9f47186421e4fa1843612640f74f9f85c208aa7cec0b901293e6e113822b058e087a7ccc07b011d3e5e2158f970d3219fa7cbc42b0bb610927c9c07b1f253e5626a8047065d3e4e284834a9f2309f40f84f8f8c36192a7c6c6bf01e13e2e2e2864a9f1317944734e1380f61424709834a98ef18045f0402f806a00bc63b4f879ce20c6232ec03d0cb9166606a85989f0b00f40f04b77807a2dda2ccc599075d065e0cb87609f071b743878789898200f418b407d8df21e22024c1d500fa01240074f818942172a7bfc59504aa3e043734f778b623a940794f758a1614925cdc50b0f212ac603d842f06992aae558820315552b2604780b507452ac65588f5d17362aac1008ac89edb02dc0474f438d663db2555cab11eba2aaa70ec24904a2277a5b3c5e705292aae5cd8b67040e2aaa5cdcab105e20bcc73f4b9585de0bcc5c4c22b0446146410f4b83807e04fc0364b7d9c4604b25bdc079011d2dd628f808b043d2cfe3bb8792832f11ac051819695bf13ac02f81f295632cfc558803515bd2ac670e8b891eea2df45ba8b9b06b62b7c5c1807b15621b743598b0d8176023a558cab11eee2c325bacadf16ea2cfc25d8b9515622c3475e86d90ed614a43c8863316f538767ba8b7d172a2cfc56f80351efe1b5c36e86d90e261acc3b5835d06ae2e6c5c184bb16ea387403d8f4301253dfe59f8adf1eea2df475e835d17353dd65ca8ab1161a3dfc1ea8f749eff2cfc774c03d09822dda5cfc6df03c12dee5bd8273173d2e46260803d1efd2dde77481e0865713541954ab196ee2ac45cf83d917292ac65bb83c7172a0f5c5be84cd06462ac219fc055067d2e36040851106992dde5ca8b3f03a62e445cf874f167e2ddc01c86dd0d7a2e325c8cb9115632ac41008b3e97232cfc01c8b9116fa13047c186dd03c13e0e59f84c100723e0638783189723133419183e917213dfe0f08f7d8dba1c3c18b4f7b80ee024a5c6c0f302ea2b7a5bbc0d1019e2e345bb8f7985de0bc47b5c0e10b52097a707c0431c1d2dd62858f6b16e93dde59f81e1097e3dd61388b9e9ee70bbc1798ef49ee30e840644f6f895e04ea7b6c07901253dae17782f30a0e142410f808b17053c5e0218f169ed305d407943c188120f027b3c59901aa0eb278bc4cd1e2d1b6e0f085b10ee21b6a7b2c0431c19) (q (ReplayFast.packedGroup 6 0x1aae1398049000e21fc53d8959060212cc01b86ab14da303c61183c90b260c643838a73091a074c5a94a7388de11c426b84d5170e0d045fa4a6d800e12cc539820714d929ce01b83c915621c5c18c4a6d800e29ec56086e303fa2e3a355c273009221fc4ac8037000e12cc53d86ab188e0f5418c870d0ee229cc5368ac095071b040974a6d94f6311c2448a6c94e729ec1028b5a8d57001c3558a73157a08145a94a7f87120d82539c0490d56308c139887f12b2001c244803709660f2418c870d0ee229b2355c2730092256401b800709660f2418c87070e56165c3558263177d1aae244827310fe25641e48037000e12cc18c870d0ee216c40a086aa94db16c409f86ab88de03d2006c42f060a2ac438e86ab0e5e1b4c00683ae939f11bc23884d709aa2dfc1a08bd092b3001c4a9c20316950286182859701aa028243fc00710fe07e45b0487f800e2e4c371820715851c16237847117260d045fc46e3807e04f47dd46a588de11c45d18341180d13d6237846d1f7109ce1398c3f14f6312a139c0490dc6001c631887f0e0a2f9425883c706321c2435287110d6a254c2f38c1700f611c41b082730ace2b22139c27309e9254e02486e30e0a0e941f8846f11770504214487f806e2f94382c3eb18951b8e62583e782822422139c46f08e2135c26a8b9706822ff2024c00700921b8c3a2827318962474563820516c909ce1f3807b06ce09cc45d887f0e092476237813f084921fe1e48be11696081455b8c7702923a2a382cfb717ba12cc01b870510fd22ee03d8fb7085e113c5ee84b3006e21fe049876d8d6a1c4418b427386ce0f9c03d8fb704e610bc5ee84b3006e0c6438886b5012605a40bc8451178a191c35c47438a32151a139c46d0342069c3a1827312a51d0e3a1836687cf3edc6078c1717aa12cc01b83c906321c1c3958eed0eda16641f3476d982e3edc60783c9183e292460b81a1034e1124225876d12b209ce13981868edb06840d385450c8e061c48c4745899a3d92193c42f035e0684236847114da2a04615836d071a2fe419388ba8e8711b43828a811382115c2a28a828e0b11b422a8459139e151454a46e39f6e06840d38b33164a060c596842f08da1b8c4e0891d08aa273a371c42f0dc62cec257850915621c4c3b3813a8dc71c140bc8b1b0dc62c2a382c46d12a62584229854512c50126003804916661c1459246e3806a08843718b108e0b01ec1e387050e562c2c25a80350dee1b74359870f01260c640bc8b1f16360f8c1348b2d0b2e2c52382c6d716161bde25a8e368b2f10bc2cc43e784d62ed2024c3e707de0f1c003804916962d945ad8b53096600dc18c842f0e0e1cac2cc826b1689012600383c707de0fb45f08035096a0c6425a87110dbe3e12003c0490b2e313c003846f024a170c21446a7809a13641974597800e04942378425189d01260248be918d6313c5808007024a11bc0d081a708da10941ee83eb18b6310c59b818302ea165c60d842f1285165e003812508de10941f58b3707ba310c62d83ff06b62eb4633850b0ed9028639786a6809331ac02483c701410126024803d16d50c1e0df868b1d82045664185f0809331ac0248593022a12f418c870d0ee21c4435a85b318b611b4238842f08a218b460d8c670a2e0d547bd8b008093045463584bd06321c343b88707019a1c440038a9f08de118c2368c43061e39745de887f0b2a1afc25e83010e0a033c2d985b1036a05442cb825704aa114421a82bb021e1d0c3a286eb0dee1b4446580491ded045663584bd06321c343b887110d7e1c1c0668301000e2a7c237846d060e310c1878e5d177a07642ca8c5b189e29ec59b8705019e16c40da816d04aa045422b85b2822b11bc231846d08e22a2c5398115148a027c39c86ce94f70f847da495d8b2a16ca463c111037e1a1475b8ec0860f31ac25e83190e0e1cac2c983af01a22cdc2cc8263177903d62f38428800f0c1c60d80f50a12001c5f48c5b118e310c21783c912be25746358593075e002c002834d0e2e0c6a4aec8c71886316c1838c1b085e001c5f483c901ea257c2cc8bbd12ba09ac59b495f8a121cb4397871b0e1a0d34001831a92bb001c5f48c5b118e310c1e480f5007603444ae48c798b603d40038be908de11b41878e5d177a231c59b803b07ae033c4aec95d0635231e53d88c681430f6c1e780a1166d0c9e35480c485c318b45414007800e310c4af8c6b060e306c07a85210cde199c2368c5b0c9210bc3168a5e800f03d44af8c6b096e0c241838c1b0a120c1446382e1035611bc0d0846d1cba1dbc5de8b3703b216540678a7f078e0f7462d814b0f261aa43bb877b18021c4c24686bd064e001c0784a7f88de11b453ec3bf077a00542498e0c94ab0f8c7db495f989e1aee1f486b18c023a6a354c46f08e23ec207ac0f516011186354870c81eb319c1838c1b01ea316c3588be908c23edc621842f07922952230c6b117d200dc62d846f08da0f1c35d8c43061e39741f38bbd166e033c23046bb918e040462d8307183610bc46381a7038a11b459b817512851ac635883e9189d1ac662d84c9060e306c7db8c430d623d9459b46b18342069c23680e502ea060c21783cd12a503d662d8c6b060e306c03d8c6714fa257c59b817501261ac435d80f492bf29f4635895f17d212f41ea83190e22) (ReplayFast.packedGroup 6 0x3eaa017c03d005d0f061f083c08f1706ec77e46e5860239ca0ebc1d70dc91d3e0e9874e8e071a443814741815638ea006c00d17311cee0cc81a501911c1611f87f68ddb13041eb8b76841701e4285820a8d77179479946b189b6137433f46ab8392380213cc5d104f11a961d886a182b611022f5c1a30336060a2f4c4e3067916c602c81b08a1f143c294c0bd017631e2287ccbb016e33b2053c1c7014e06c2286c3d507b634f2278c26304c2061226bc471015606c226ac8e702420f7c20c44d388963b02245c7490e5912262328469151d121e16b8e6a8903156c25544798cda1c7a23ac6930c11109e1ce80ab07cf073c06443d38f161d0423c43bd837605f21a6c1af03423dc2197c68b1ead0b8661183ff176109562ca8254827711b452c894308ae297a089c11304062d82089c1130d76254a089c26f022613bc197813b01a20b8401d84b306321c4435f820315ba2d1c0b980f2822712cc23a84ef15ea012401982e106321c4436f86f716b503d639a8780801b13bc2138b9705c200345bf83d309660c6438886bf07ce3da457040d3885e3e9c558400d81ea2e3c1708b9302260ef41f48ba3172e12c42c980d315c20d5c1ae8b87173a142400640d381ea2e3c5cb80e501a606840d384ef17160d345c38ae1030605d433c866708e20d6c5108944877b2e4c23789090522108a07ac2e117260c9c5bf84b307a60c9c5bf846f08da0c3c72e8b7907ce0ef41ef8ba30b2a03d46d743bd864e2dfc23784231f6e0ef42f38ba30b223442213c04915c10f9e237846d01a2033c5c78fb316f10f4e01e8b40877f074c3a78e630dc90b8610182e1077e2d2c1ed8b72877f0efc1e38fb716b50efe17083d116950b8617083c709260ef426683be85c30b841e383e70d620efe1df8c6307a630fa1dfc3d9079a311a170c3c708de11b417083be87cf0f1c1f38fb718960f6462b43e798960f3461d40d387ce034a07ac12501ea3442069c46f08e2034a1f3c427040a0f9a23ac3df1f6d109e3548203169d0dce1ed831886830a1c038411389aa135c26887050682273c1b98b810806044c1f34403829201047dd4113840a044a1a0c4d509ae12241a083c707b60f443528fb708050d0624484d509ae1c142698481090e11bc23884750d4a180424583410d520f9c213826516f1122e244803b0902135426b870508ea1a9430083190e0e0334269848709a22e042458e8907ce109c1328bb2884f00ec18c87070e560334382846f019e36bc12a8125024e09ec21386ed07be1cec20184070759122e13b827d1766033c12a4475891200ec240848708e9122626a84d70e0a120424384ef0276044c53d832f007a100c35283cf08eb13c46884431807203c2201c46f08e22e3c1a08bf687cf11bc2388ab906822aca1b9c46f08e20ce2089c46f08e2044a197c60102820cba1a6c42f0d550cbe1f68e8a84d7080c003413b95b2012602483ff027609ac1ad834d065e2d0a1a6c03716950cbe1ac8b5706b6001c5a5832f1e450d160bc8092865f1c4435a80bb16f509ae09d8b0b065e04ec0248b61000e0ffc5a18b6504d60f9c5a5426b8a1601e42578301006e0d145b98b6114f62d6c1e48e730e0e1c44385872b0d6a1dac13580930a522d142288598868b0c041ea8b9b1c6a39ca197cb6f027700d400384b5009211b423886f70dba1acc387813b0a2e0d641ad8355062e01dc5868bd88277001c37b86d90ed612d402483ff02762c441978b3a82770ffc11386790cce161c00386f70db21dac36e86b3006a12d41a2813b175e2dec05b8ad1123a314a1a2c3ff044e1bdc36c876b0dba1c3c01a84b5078e0ffc0d781a108e20c641a28357019204ec7aa8c36827711b42b6813b0906274c4e8850b08922eaa1a2cbed174a0cbe285813a865305a404942738dbe1bda0b8c5190439044e26b84d501a72d041a08b4e817311bc025c14908510126003846f08e201241398b33164a02e40258b2106821aa458781ff1551012e59e8b33163e0f54258803706321c1c389807b0342069c0c1804b069a143c286848b09120d24182846f08da0dcc0898a5107aa12c401b83190e0e0ca406986a082272cf45998b1f07aa11b41d283f9148d034e08983d5096200dc18c870d0e961dc454e846f08c611b4596830f1cba2c5406981710b9e16c20b8c4050e7a1ce4368875f02e211d422e404b92b20f54258803706321c343b887070d460c1454e846f08c611b42178431165a0c3c72e8b1503b216547b085e90bd6123428683450ec21cec4a68403080a012c197494d88de11c4538844b12992566237847109ae13545878341164102e659e800701722cba43fc9490896298a05cc4b1064e2cb42178593079602e44ac8b2109aa21fa4acc46f08e20ce4268887f801a0d742848b3a817306bc0d0846d16521aac59086a901722aa2355c46d08e20db451f432788de11b41ee8a7c85c300547064273809209cc355887f05c20f9c3b786670cea18242368c3b085e2972170c27300921aac43f876f000e25641708c57096230ec2c9842f078e001c0d781a108da11c451f83270e0a2fe426b86a9001a2b0c2848c5306ba30ac05cc0c5017222c2193c4d506da0034615850906ba314a170cc570cde199c2368c3b079610bc193835d0c920b8462949598bce05041f58e8a90ff304c1f3c3eb07cd)))) (q (q (ReplayFast.packedGroup 6 0x355c4b94e3b9d6a3b0271bc39d0191260e4c389830cb22632535c52b14d538d628985469c3709641574e01836a3b043aa87530d8a1b24586cb0d025912062af84809b6709741574daf8d0616bc2f642c38cca152416182d911a61bec4714d998cda19cc1d985bb0b551ff6187830b0ffa3e243fa4d93861e0c2c2094d91837e32ec6bccc370ea92b460df80eb1d6e31ea295c559136614ac5684d698402362a295c0df0a552d1e0ee81db156119565a3820303ea36ca295c5590a5517ce6fe82031b1917be2f986550bdd14ae2b689b2839b14ac0e68559197914ae146852a9ac30e2423b4d578482223a08ec419023a104a6aac083043514ae0e685590a5632f26a8c3a10b11320e4bd823f135114ae6418f450a5626da6a6c1a30835336e0888b9a99933c6c7a8475f8c221d7a647c429199210aa295c1cd19b614ac4da84f9191d35260878285131534ae10d80830185328e10181f5194534463428eea99db0f7420d452b839a15642958cbd933a31e611f897092a7254c65e465f83ca184432f452b91ae31e40e68cdb0b1213bc3418559050a25c4295897e99b7320c1d081cc99930ec47c44cbd9b0207d46d64a719db23ae24a9c20314e11b0e10381fb0402353232cc1bf08f616bc32c895282571b0c0954b7d96fa17b265dc68b08fd323e29a858892df25bc444823f110525be125824112dd321e09082828a5707942954c83911607342ac824112e131e629a81cc98ef30dc0a786ce98d70b447824c67912a09044ba463d836a1a0c22b8f1b0c79316e43a8241119d313e44c824112f1310e43d82411221303e44d824112f507360e6828d1769073660781cd11bd30de08786c50f0604bc1038094986701947a94c2387220e2c44645658ef218f20e6c565024a0734261897700e6158c60fc3a318373d5454e4c0f8aca15b2535c24312e1197e17485d50cbe29aa26bc1c709ad300622b82bd153d047608e83c297ef062448b4a9d953a081c1018c8e84f3043c13c4bf5888610f40af8e84953b36041008cbc93f71a447658702934b1a2c4d244078b9e101a4d2c1bf13f507660ec8897153a2692156c2ad13652fa601e8318973317245cc4bd9821e3baa5e6c42b076210a255ec68b025e388c2f6407580ea29aa0e6c1cd0acb2ed40e78abd073a124424780df0ac92f160dc8bbd857a0b925dacad113652c06098899e95bb181c28141cd839a2b740fa8203132e0a34147828511be27644c488e713a52b764cb824f03ea080c146828f050a2c0456e888511ce2252586c19102f92b661688ea892ef2c3444b824112ed265e56c8997112d2ec619e80af04691b865b5805f0dc12ebe02d81f0975b38cc0678e9304a92af6248848f1d7e2af40644b9b837a3b1a5ccc31d099d2e1e020806c89ab10ac26a842896ef0a340394b6b80be07ba5b3cc8703fa32521bbcc9103f6352217bc68d037a0dda03ec2f700fa17c2286cd2b0a1a34fa5a3cd8b03fa3522293c52703612cde0388b2980a601441414b1b8d1606fc23f41cd839a26ca586c243049e220a481c243119d1d8e0a4813508311ba60e189028adb093c445437791961ba417b41cd839a09bc1308ad1057e0a3c142828d06ee090c12788cf01be21d21bbc503092212b433686790cca133c58d879b161a15c42b68d811b2e357c6a683771e9e16546bc801b04860c0c26c821d1aaa1d8c6704b0d961a386a58dc4cf163615b42b78c9503f626d4295897e9637386c1038c96961b07f46a74b01849e21d257aceb708fd2b761278898959306a40614abd8156159254fcda11ca61c0a481c6911e021c0a156c99d048e25c20ecc1d90492091c44441d992de094444141cd855a073455e4115822a11fa0e6c1cd03b219b4332864f136d07662628d670c66363a0e6c66d0cca192c0e68adc812b17442f840918ba2240a001c095000602420e6c6651592276c0ec862f153e269417e81cd039e237c44b806500e6326254fc66d153d2b263328ac90c6618bc6c94add8cda19943258add1ad52b8602a8e8095bb2b744db4ac99592093473389a895bb18b46b249bb871a26ea56cc24f049a2222568c24d13392b360548a8c9593093c44d4abd855a2af42628d94957b19b4332864b1b3226dc6b486311b212ac60548234953f092c15e88971242071c0acc159055e098c0c04a9d848a25da543c199034a030a539c1c70301263e02a833c84af165406782568dc3158c2f4437786ee38fa156c66d0cca0ab437081fd1a9e193c2b68a8713b51b8653e82ad8cda19943708f8b092219b433c8665040e263c2b689db03b218bc156827d0f36099464c498f8922123c3328c9700a63b647c88233055a35846ab81d914e60a64126898e951f03cc0058092951b071c06146e1891e35a466d820719163b6411682331aa2142c10586e11edd2a1e3198d4a94fb07f46a04997849626920ecc9db132e076415c8ea913490ab633682ad055e08cc043821a94e70bf475481d9049e073c43d88870576226a538c1fd1a8d295e4b88243136507664908a5713b502860ec80a094db169c7904a21837e3c224e8c66d1e790f4e22383d2939f00dc18b447b8d0611ea4acc02d1f3905fe0dd817e92a71a1479a479b9eba1e6a3d4c2410f51134e0dd84d2929b12cc758491d85de391a484c0370631239e345852a89ab179426a47f7899a) (q (ReplayFast.packedGroup 6 0x158c2714ced84de0fea286c5a700523a8c029823a874f33b41d3850c9c8b076c11e4e43802e007c0374e3f861a0c241b34e3789923e042a34e2b893613ea676cced1bd51fe63fc87fb0051016624d80589c3b123c24c85469c030a1c0f84dff80de013c02a83849bef01540374995833a069453989950206055a6f6c5150a8d352e2e38650945b13e427b86149407044c003498189be13fa49ac93514060aec5164969857225a2497c92f130128ee1198d4a82ab1a3c3428a3a81fb072c07e815503010636223818c993b130464e49918a422642621c61b18850976312825c96d713ac5b5437188d60dc26f4c4711f511b8627286e09bb704041fd4c778aee31da6dac4f314c2296c22589469b5b1a2c7604dab802a00740384d9f9d6a3d626cec4db098e13fa6ccc017003e01c26c0c0550bd135e609a81b09ae337546cd81f91ac535ae6b589e9047e28926b5c243049a277a6a5c0531915351e18c8d4188b61d243854ced9bee0f4469f47699bb6367c0fc8d6a89071c943b4848298ff02a40614b6798fe2d9c10281f71b69332e27281ec93e704444f94caf84ca0a0a105ce431cea082a652cca51b6e36540fb8cca994b32bc64b81f9194932be1028cae9987072c651c8e3029532862e385bf085531ce6398c9299130f541e48cc298ff328464981f9198d31ce64c8c8d18e631fc3ba8c8896cf363c0ff8d4a8d871b0c6518b66999312f46cb4caf9a9e07fc6ca4c9f84fa09d264ec4b90966365264dc4b5097613046f44c8b89ca07ba4bec3e112f931ee63d8caf191607e464d4c7b98f6359c0ff8d4098f707dc1028d9c98ef136c633c4c309fd316e7c48428989f10ac21181190835287614a8261190d241664e890503fe08146a349059b0207dc6d648ab943a24122d4c5a91155264625c8dec91b326444ce41b983722362482c66d0cca24124c8c917056e2642621c2cb0561303e676842891b324ec46c43bd82a2112c1de4a19944628645124a1d8a8a05ea50cc38b143923261a88380832335c40c88d86837324ec0de81b9119124be50c82b9057a24ba50cca19056e259a586c20d058e0892564c78b1bfe0a72381c6f90e0529ae2d784531cb5291e16e822a941314f446949f983ba088a4f6c53d0455278e0838188939b116476849c78d0638aa4cdc1c308fd22f63bc8634822b1a2c2e78114915703841e1407d8ba201f2451c5d111490efe11783be848b228c12282511155228e45188bc913b227470e899a848b28dc12289ec913b227445a48ab8492278a451c8a3048e22aa4dfc57311cd266e4f482451449265616d80f70301264e1d08362931b115c6644987815638da4c2c2db0455260e0df8abc930324e450382bb147125f606b810a925b0ae4496497381560e0203ec68d00f924ee0e181bb037e230a490c44b08aa291a271c4e30671238e0cd8ac8919f1ba446748e1947624ec15d8a0891b7044408789f88197066c06548d991e206d449c48d383ba089a468ca23119f233c530422984520abc10f48cf848e279a02cc05906792216146896e9017146c10d48098186200e05482ac8ec7263c3b1480187423aaa3fac1991e311fce011810a8fdf0ecc21447c7838e1cec0c147c581d611643428e008f03066c3f7475f80c204ba295c7fb0ff212aa0bdc52b197a0a3c0bd47019afe07d46d542c389b613fa0bdc2c3051a05ea37fc201193d197e07581bd057a116417286ff0e021b143658b0c8aab171c326425d84ba3c4a0bdc17b058714ac65e419182c2086a0bdc17b1e8a064447088dd0d1611940e687c714d6237c3e285550a56233c332817b039e0bf42a488e3050a23442e882c318b609846cc88d30cbe236a161c8e111ba1a2c23288d908f636bc0dd8781058622fa0c8c17b03221d7c7a289dc8ebf0644142898b021e275423281cd101629ac4ec88090aaa14ac4bc866502f6073c17e85490d0a1d7c4e38c5b04c236644cc865f13991d7e3428ad118d6248a0c8c17b14d614ac0e6819113a60a147a289870aae26e42358803100215544ba8665039e0bf42a489d70d061d7c62d82611b32265432f89ca819706a4065475f8d06261c2e88549138636bc3c086fb057e26520c8c66502f6073c17e82b514d614ac0e6854908ca06fc3458285110a155c6358f4518b609840c8875f131a24944bd89bf13360ba408780a318ed1d7e34581bf0a5607343af8d791d82115c48b475f8aae244c4b5898112fa1fcc22b82eb0146053c6cc89850f3d064634589830ebe0644492475f8ba20ba434581bf08ca196461b875f13251fce3fa87f30aa9221634581bf13123d1416889db1242115c61b87551d81220e06380c90e763cdc0c1803f02ad1fbe0d480c88c970e84063417b8a5625bc2958c4f0a56319c3328ad902f614ac4b98c43037e1a2c232852b039a25dc2ab828518b6192c4418885110e223472282eb021e053c05186ce8c97073429589770cda19943f78c7b1c7e155460785bb05a614e43254c5b8cca0afc62d819905f9391661b88849c7f1a2c0df84571d821d541208c3712d531ee12087f08fdf09043f74c5b8aa619b415782b103be097410d80250aa925ce2958c5a82f7199456c817a832326344e4810f15a105ee2958c4f1886319c34581bb18b625cc22a8c7b01d604c456887530322043c364817b016e355e142888492e7) (ReplayFast.packedGroup 6 0x216442d846715160ad450a89cb1f5a08547498e4e802f1c2404481ad08c600041bc8731034a0f1c232838906a23b5c1bf830b066a005c1e380010712172c26484c50b0a000426284c908ca298c530837b09e631921bdc001098a13342b5839917cd005e2ed867f0c42005c1af84c9107e12aa1bcc08906fa0e241bd895881131c241c48b5f0e1202241c9840906f22a8a1c9c38911910e1622c86cd1399005e2668e0d002e12aa1a7ce1500610226044870883530c34264834e81130e245af81a906a202220d4c00107120e142cf86731b26156c2af81a90955022600084cd098a0e4c1cc8bd301122f9a1ccc3991e4230645a8856b1d350e6638987070e321c94256878916d10e4e00084c509920e4c63243858ce62d6420b8379088906a6232883e800311ac2328a410e122b2c000839908c611941c48479061e28f41d883bb107e292424081a908220cd430e84ab06a60e0c38f89e7035a02ac33f88b3070a0924530438588c6119430b869914ca16bc53141a989020dfc1c28353035210642554aad8d3219fc721861c88f32ab43844445834606a423c844496bf0d4438f4b59882a104c0d48673070928b62ab8a2d0cfd2b2e2338465159629625a6c37f070219cc59ac1a908352b2e394877f07122564565846908ca10245294acb8e522ab63bf8aa387121fca51ec46908ca294a4acc37f070219b478f47f3887a10fc3368f248f4305943d0461d8c3a1884255477f8e120d44394474781560e12391c46714b11c26233846514b1177600987f28ae313742ee84aa811315ac044404380860f94706452387aa3172288c1750e3a120e3a5845c8727080c5b6434f8a2e12aa18bc03700621c5c18b408188d6119c0408511069d09ce1398720864314247908e110a45024e7908c210729022623584651e420e4c39287188003000404484cb098e0e242c4857308ca2982044c0010732131c5b48aff006a132c632846b08ce11a42328321011205a462c862d08be1d1c3a686a30d6a024c4ac800300122b2c05a832d1bee2ffa044c38915fe11ac2338c5906ca022449e8351128502260bc8175179609b459a400180020e640448be709862fac5f1862d08d611942b88483072502260008203169100061cc8089000112b623584651e010226256846b08ca3b543c4831307aa2d8a042c46b08d228f2018c46b08ce3c62000c399000202242618031095a1dfc5678aad007a3992018c70d0e9600c45678ac507aa0e52018c7070d46124c256846b08d200c4391808507aa0f6c6248c3d16620f040238bfa810b12b40424089895a2b2c62c83d5010b02f479c400187320214256846b08d20004022805501120c4c383870d0d461d2c196839517f502260008055008a0214235846907aa022438386a3065a3ccc5a640898f122d8a000c085000212b4044803f00da04fc55083130e121c32550c3d518911c263a5839518910226042846b08ca02245848e330e121c94791439588ce119479a4089810a15c474d4085800212b41ca803d0e461e2438387110e261b7c3518aa1098631145ac80850e9e2ce2042caa3092e1254235846708c600fc06b802900ee0d2460e8089010a04cc0354b5988d611a40228055065a300a550c3950f121c1c35187110dbe11ac234874f166a2a840228055065a2ffa550c4ad007a1c8c62080d7007e2a843c4870d0e961c1c3898497092a11ac233846308ca00a462c807706923064044808507aa11740998c4d02d225f2391c3cf1ce10e5679e8b68800302d4249846b08d211947a883db079e3bdc77e83950e461c9435187091cca00041968b4d16122d641e08b5e9def02d4256846b08ca3cdc77b83169ea302d42568f389ce30c6473883a988ce11a42c983a89e6f00f479b8f3d89862db279cc46b08ca0e5438583129e6f00dc57f448b88ce11a42c983cb1e6e122c1d44f3788ce119431683cb08b53cce01e846708ca3ccc18d870d0e962fec79ac62d08b53cce1ea8bfa9e4715c41c94f2188d6119c2848346865711ac234832a9e3701040374ed58e121c9476a4b058dee2c1278cc07b06913c4e0ba8f0509161172784c17508b93c16233846901a20eaa636c34918431c4c3a3439987323084636872308d611941ca80bb16093c062b583929dab15cc1c94c6d88d6119c389834900f62c12394c46508d629021ccced518da11ac2328b050e5215c405d83988e531ca436f8ebd16e1011e023832c9dab3b541ad8bee9dfb11ac23287891def1c2c1ca4ed596e211ac23287891d361c24392824f07293a6e23584651d3527ee0e189fa98670e446194ed1873e02a42c78eb780be3ada765c2df0ca13b1e27c84f709553ae60e68e0a9d6f13ac19e44198bc2106275ac2a31e713a962ac858f1d4a08da758c4990922140236dc4bf0db5149e293858e815f08dc70b80af03e102b600d80ad03e2163a755c5a50b4219fa754c5dd0cfe169420d4ea5815a087274dc7890e160e4a703c4e103e11c9e3418611053a381c31c470b8e4e1c2a398c59d0b3619fa1d6c14900e503562ca80d504aa1cc41d64e498d32392250aca91057228521dec2bd07793a4e2ec85d709553a2e14885029d033e647138f92880f04442034e758d1e07041c8847e9ce70e841b24e63873e3b5272ec5db0831394e08181889c8f145c1aa44fb8d6213ea271cf1d0476))) (q (ReplayFast.packedGroup 6 0x1cec72b8ec28b93172474a476d89922a223b3c39d1d6d103602a84ad00e2010401f833d0e1610ac2068f1c8e170a2470445e9873a3afa292c9cf072f1c2c1cb433f867e22d41258a24895f0bcc0e580690362036c043850c895b0cf41438e08867b02ac02a8f2b0bd208ec05483a306790dee53e8d66867f093412788a6867b3d544a940ab815601cc19e833e8687090c44f433f851a227219ec0ab00e60a345b580ab00aa01bc19e896f13da159c19f853d008227344f084af044e1db45ba850709322854292898f00f62b2c3b3433f81560b1c4b7433d89be0cfc57088a9067a02ac72180730d520c2c1a18e9f0afe130c2be8b011192223472f89d1155a144c7558626868702ac570833d00aa01bc1a18f3f12dd0d0e26f8ae1002608ac1138afd1bd2124458c433d81560eb41cc42cd9d560f0a160c58b0b1a137c74f40ab859a109c1bd82cd090e279c02a8b5900e201040158d9901560d0c05a8b6b06160cf424c84ad0582273451688ed12a60d6450a807b011e1ad43888315078e10ac32a48ed91da090c1c589e491db23b43458389039e23ec5348655037e10ac44188cd138e1d541428c3713f90b0611582c10ed90b36166837b0bcb14f46b544e784b20a0a166cb5906860dec05582cd1ad60e7c2c442cd80aa01c41138f4b04562bf4354833d0bd21264273876d05de0b3433f8d510d3d103620483f886f705ec0558b6b081a17941bd8a568bcb3544563440d96d602ac0bd840d197915ae27385e5067d1036176856b09ce0cfc20686548ad7073c3548b5f0ad6123c4c34b5f839e12644c3c987131d15ae2b58a1d0a8d15ae34b856b1cd5279e4f389b0943b0e8477849e7943a279c12184ad14c128765ac8f4b01560d0c5b58a1d0852195250ec2950bca1fcc50e825917112d760a4865496b32d641468d6a96b30e8445480ab1de216242b2c53d197902ae1a180550a06137c5708eb11d3e22a4280839f1c161a7405580c9039601c42b28cbc86870a3c1a14b3388ae06ec7344343868635aa58cc2c70ed92c0627385db067d2bf628e82a3043d2b2e389836b06950d0e1d08342939b2b2c0fa89cc959733941018cd686870d0c37e86991152181c2c6434386861bf61478d6a86870c2c34c88a90b1a162c26f8ae1067e02ac1a185170dfa072c06448a98aae360237ec6991b321e040648ec71152067c2d287248acb1db4163822a8a2b115c5de82bd0aca1bf2289c5130a2a19fa563cac7055926560878f5885fb265417e4ac7932e2a8e0bd84048bab15642ea4a918a8614cc2554a899cee12ac28c8e1683530fec0d483f2950b0b6c0c44a319a6202ec669495792ae28c45428c011511185e74b82030c2e33fa50dc915160223524b4c5130a323b3a498c91f134623744eb865f13852386470896912620af450d4969856e25a24ddc8971376274a545ceb505f619fa53dcd6f1b0a0f4467f44af993632746ba84af1ae5298e1cb84b30e16273a51ec6971f1d28d616b8ea693c327840fe82031a9d27866ca81f51b6d22a62ed841691432284120823f115122864f0824b114107360e68e348a9314642a44a2d945a350c0fe8d72945b080c0fa8da4942b285410181f51b5128566be81fd1a8927360fe8ce0932b067411d45d58d2a16320d4c59f0351174e33186730b1915260b88219010608ea219cd7f0ae6362a202c0a904750d0e0558557073e1c7a192c3430baa174c202832508660e1c2a486d4919304642ed8421082d22b629c858a911b1a4c516485b838232ea08bc117175d2166445806511ad1fce2f28c868f2f06c4060814300e513e627c8e928f1307c473f80571c2d04ce029803f1db23eec03780a902651db60098ede868b01ec1a2439987322d723b5c3d512111ca601b84b91efa3af2392c46f1e0d1c8e14281f08e33126c24985008db32b241c480c88d9b168c12f46a1897e0782310c2e9021e1b4230bcd8907b236322f8c1ff0be1170630f8db28b0b3adc35d456b8c8219fa2adcccb1cfe1632256c2cf1e211226335841a88f30d847238368888b12cc6644003806e1db4001441183ba39120c0cf0f03010eee73e8366873307d455543938d32162a1bec5fd1d9101260248b6484d711bc238818e80932bf41008ac704d62f940248ee884d711c41008ac704d62b845fe804106fa0e4c617835d073239cc03781f500a62e5a1ccc26b098e13fc27081f5172d0e4e57e8c17035e06841c4836d06ca02ec06484711eaa14f4446437d95fa00d41ff835b06ae2eac62f8c2f09763af403c84710dba1b64359876b011e3dd405a88ac809319d423883c706fa318c7db8c3f07a201246258ae10bfa313a1bec3db079e312c5998a7b187d057e0af80e286f71a742c3437996d602cc75b435388ae06ec72d4215932a39ea0c7c4df067102265e48bc107ae2c62000c7290e1200041c48f26800311943918a3d000211941c483510fe60ec452440178c3a12ac1a98442800302242f3801700020e240c7821485cb16742cf86a0842b0f1c234846508ce2a2c1a887f30b3e172c2668360831f005c000838908ce11942348a8b0c320f1c1a88bf50b3e1fca0b2c1650c4a0aba044c017091200041c4846908ca216442d8467151616b432d818f0cae17042df85b5051e2a442408a35011208543cb86f905c9085631b852106a20d92044c46908ca) (q (ReplayFast.packedGroup 6 0xc3418783530c161844307860d087a20ac43187e70fa20afc31e80e71b8e372c6e8895f075d0dc613387fb01ca2a12133c3c704ce0bec08384ad0e46348416d83708e470bec2248a850ffd1a1e45e8752895b0ad40c4437186121ffc224868684cf0f1c13383ed04de0dc21a9c3531cb606fc3e143718d0a0c2c186830f095a346468b8b171a3a348422b84af0f863cb421e81bf029a068c0d2866b0c1619b420d83870fca0dc43f044ad8b5a0c24256851f0d0f34a47748d00895b1a14185830d061e1e84796843d034619ac20d868705761f0c3f584ad0fc91a1e342882f0f9a20a4256c5cf022206fc5be424984a209242564597851a20da256c4b3102d10861cb8814868b183c343863886830c2c187842084cf099c184830f04e20fcc41c433d807a13041a0426784e20c241878267067a0f341eb8ddc84cf0c24186830f1a4e0fcc6978d351a6e10bc1e4826686833e1c2cb426790a60ff417d84ad10ad03c63918cdf0e460c3c6c2830d1af60d0438f80210612006401b807b04ce33fc53d80d1062a1c4435f86b501e2023c0928e3884cf0c343918d7b068200dc1878d850ece0c5438387110e561ad46c483450b2e358c1338d5c8ecf1c8c18783091d1a3622391cb9106830c246b783090e3e008424e801903ea368c1a08e888e3f009c010802500321fe438f8837059e1c7c2598811106e1bfc3d98f110486210a38fc309061a0ddc125824d1d421ecc42187fb1d9a02a47628a8d104e1f7c15b871f0442264a38fcd63040232aa37fc24b048212cc408437786ee07d437f43d19a760f446fa46ef9f122172373c8251f12217a174c2e905d6203223cc3fd004a0c2423c46e1966a0e1a354c39d12e5147e257851f0fd9194e4558ee4896712cc06f88368c2f0a1441b45f3850207c22f4c2850f9513c63d78f890f7112ce3d9883709e212ca2b5c56b10d61a3c437456b8d121a2c434455d994a2d9c3198c7a89e3008424e87230ad600942ae81a50392128c56c82d109e21994701821d046d15ae355866505aa008424e8e050ad512ce25988368ad71c8c11d451f8a3e21b2292c7db1f121f92259c7df1c7e12cc29e87fa896712cc186830906c20e2471f84950946151c77c824f05fe21c43d2882d1dfe21a228fc44b10c912ce71f8539061a0c241b08397074512be257845108ae2182257c7e908921f9a256c4ad08b2115c42a44ad8fc6114c3f444218232105220bc10707f110362e383f087fb0c341878fa2872f158c185830d01660e1a1bcc30b061a155c1c343739be237841e78dfa867b0c241878df11bc20f4469b42fb82b63cb2157c0b30ca509de68c8d21085e347207ac5cf148a03d42f641a983920b440c24133837e271c377827881573824795402b867a22a405582f30d52185c704856b095a04cc33f869904ee39e419e88a90c2e09dc05582f30d5238242b584ad026619fc2c1802b06d104ce45481330a3a06a213bc33d0c2e3adc01586e084ab222c125899c805702ac19e88a9005604ca0d4c8a9026612bc2d382f30d520c2c0d441339c520de470b402b867a22a405582f30d5200ac58086990cfe144c25684af0b4e0c2c09981a986f213ac7048121081a08744e882a90f2d04ce19e80ab005612bc7958ddf15c201cc2108654805702ac19e802b09be13ac6ef85e881ab2454125887a805712b405584af067a22a417986a900aa263c74f836b1e5602cc74e8e090a3209dc090840d043a0abc14f82a1054606c40998797028601cc03880b50056010413780d504aa06a46af8d73175a365a12ac6a901560bcc19e88a9095e12b44c7836b1e56382413b8e9d0a3202cc206821d055e0a7c15182a1026604843cb81b1028601cc05a805500e200ac020826f01aa3a7c0d48d0281ab159c10182fb04aa12c406a8cfb0a4a33e212acd8314c635da06ac56701aa356c6ac83971c6503561fe80cf04aa1b9c38783731ade10247cb8d6d078e03521b9c4b106e50bee66c8ccd19ba338c06784b307b63dfa0d4c33d0d5222a4055898f1e5638242b584ad1d3a146425780b30b4e103410e891d02423a7c179805500c20abc15a829f05420a8c0d881330f2e19fc17d81430e3e1a040398071038e010413781a908120fe47cb41a9840606a44988a1b0be634e46798dbf1bc61dd454f42af895a02ac4c78e9d0a323cac704856b095e02cc19e88a90b4e103410e812106161b8c15784170a3e327a157c98f1e56396445485a706160eb4768873b13a20aba256c33d0a7a0cf430b8eb7073602ac19e8589095a39e41b446f3857229aa370c39b0b11185e19e80ab1e56377c57085e996ba01ca2e4c24b144516de3798bc4895f3c747958fb0895b12b41488072895b3b4429e8e48881b1aa418580131e9610346fb433d81560cf45708f2b1d1e0a24281440d824212bc0a48e2c867b103419e84ad00e6015403880410ece0da2206c5b7061602ac19e81db06f213ac78e8e09024215ac20684170a3e12b402a8071008200fc1fd8617149516de18580ab067a076c1bc84eb1e3a3824090856b081a105c28f84ad00e601540388041007e0fec1268eb70c2e17a450f451f8b3e1db2206c33d1d6e12b403980ab0dc213ac1bc81db05e61aa4185870b0856103428f876d0e6216dc213869e8a3f01cc02a842b00e201047a580ab1d3a0d9c1ba851f0b92) (ReplayFast.packedGroup 6 0x1a2c23b40e98ba217b2048c8ab0b15009e420807f1072211407486830c22129c24a807f0122172c14b8027004a128c184830d0b5e114c09681270966097c10f8dc11b760a6431c879506c21d646b0412d8c22070c379412786160c3c7c4807f021b108c07840e9908e02461fe809081370c2418689928123026c04840a380fe20e204dc5391c7d0246421809101d21ffa048c8410ad6211403f809b0f66028c086854b0a9a2124409818d088e12cc1b78da10eaa15a4048410d80fe20e42b5809b0f6604341c5861308ce0b9c422830b061e063422384770ea21b542e8881b1f1220ea086c0a30c26119c173884500fe21240c6844706de174436a875108ee0e2423c409b82a6184c23382e7108a01fc0e083911cea1d4404d85cf07a6043204dc09b1089043636a854b0a9a1084424409b88ce092473a875d0ea20704185830f024e04bc36a85cd08360434368809b013a04b2097c54b0a9a04b61b78397025d049e73a87510ba21b542a6881104a212ca074c309061a04b203fc845029a21040a8807f0f9e0e2458d87550f060c2c1878f890d160c2440d810f02fa03942e881270bd901fe09980e900fd04ce185830f02a201fc1868133169a11e2099c30b061e05447c488410d1601fc1c4816b106e1a5c09983a3032e1d543c181950b5a06640f9c2d30c990666185830d061e19ac33686e0832f2c6c42d87a6826704cc0b5c38902a22104185830f1f121a2c184899b0eaa1e0c0ca85ad07f203943e781c306160c3c7c4868b02d62bd20cac5ed0ba2206a0bec1bf15e9054603f8309061e10a4206414d80fe0c2418785c702020fe2099c07f1e8a20da036c06d0e3d04b62a2836681d30c24186853906bd039e054880080ff211c42080e9108a01fc07381c30b2d039e03f80e710760bec03f868502020c24187883d08923b043aa8783065e049e2d683f881d31f7c03f88411802165a073c41f068101fe03f884081470c2c18686a8812f0c24186836080ff1f3c423812d024e01fc6008837012e218c22b868503763b043aa87830dd61b141428821119626540ff809481330aec39b409788ae1a140dd8ec10ea61b24184830b061a0c3c3d083f91e5a10f4072814d034619ac0be841b0576231c414407f80fe300441b407f82a2115c34282f5096601fc15a82cf03e6115c34281bb1d821d4c3bc860f0c7614840a882f509661d642328309061a028c3d581991326201a03fc2f50966065c07480e708ae183c34281bb1d821d4439f8151086a10dc3aa873908ca0f1c17f80a304ce0a1417482eb012e065403f809b013a02643d1880d1026003c09983250e663d9a175c1bb08ae1a14760875d08ca188440d426785ea12cc22b868503763b043aa86c50eba119417587ad04ce1884142880c85d7115c34281bb1d821d54362875d08ca0c2c18782eb068a1e7c310810d02220d4c733866308360a1440f436f86160c3c40e8f8910950d4e185830f09e10d163d98267832a025c3af818a81470bd4259881905d6099c051809b10a2109c3e0426783763b043ae846506160c3c3cf862102221bbc411419788ae1a140dd8ec10eaa1b140cb868508ae06ec76087530d920ef430b41f383763b043ae84650fe20bac04d879f0c4204443fe41998fe20bac2a687610b9e17443fe412d824e0c24187812d082e1f0a096c12706120c3c09684170fd504b60df88470d0a049c232830906160c34187812d0d821b1439a875516363b041c483f9020e066425787a11e5a10f44ac87dd034619ac3f086fb08360dbc20387e4825b049c184830b061e04b47c484170fca04447ac806108521c7a096c1bf06120c3c1fc80e5020e04b408787da832f04b40b5c10f1035049e184830d0b5a049c3eb887302d629fc58d416b8eaa1e0c345830b061e17b419785d10dcd049e2d68309061a1a141b88127096605ac60081990bda1e1c3ac8a7f133505ae186830f0fd60af422b83530c16183c21e8862824f099c1b886850b5a0c341878197087a147c0938837127636843aa87530eba1e0c3bc86f902d61fac43182bd068905ae5de81f2824f0c3c186843d078e1a142d68465024e1a740b587d50fa21f0c3e487d30c1e134c175854d0ea21b542e885e882d70c3c186843d06121a140df8ec10ea61de40b588630c1e3bb431a416b837e3b043aa87830bda1744142881a825f0c2c187880d1f12205a093c5ad075e1a1427e81bf1d821d543c184ad0b5a0ebc27e82b50d0a05ac7338e91024e06fc76087550d8a0de43d68065025d0de617581bf1d821d543c185ad1d22049c3cf80970136028c3e087b70bde0de427987be824f0c240938cb31dd2324a27ec2b50a4a1f220cbc5ad0c1619840cb8f2d0a3e0d4c15a84fd0f861f2415e88370a4b399c12087a689fb16b43058353056a198434281bf1d821d543c184ad057a20dc27e88191cce09043e044fd8d0a16b40df8ec10ea61de431a85210eaa1e0c2d685ef09de399c7508e910ab912b63f581f38bda0666185830f0b9e174429241978cda182c335868508ca0c2c186830f029a068c0d2841b070e066422b87c30fd61f643f287e1037e0bac08885cf032d0666185866b061e068c20d81990cc2182c2d6835303e620dc6d082bd0eaa1fac3f28783065d07ce15a8021093a0a140f98e671e063a4427e8b66832f15440cb43af8612))))) (q (q (q (ReplayFast.packedGroup 6 0x30120eac1d5097e009c1e38be90e1a1dc418882e1001a0c0c18d83f9088e0fc218dc46f08e224340c78bb2860712fc4ae42e183aa00e40068027078e0cec21782e1097e0c0c2238b1f07f22fa4486844d0b2a2c52181c303004e129c2c8844f09b22e745bf803d0635113e25f81d3004e0f1c2268be917da16cc3bb848d0a12142c5ea83ff1749113625f846085c3003401c81d506760c0c0e98027078e2e8c59e8c6f17e213644c88be90e0e111c253859105c1111e2378446885f003401c846f089a10bc59e444d801a00e4237862d167610be21784478c0e22ea217c03903aa0cec18181d3004e0f1c2538591085e26443168ba317e213645f4870705c31234284850b05c110be637863104da2f3a19dc02706762cec1f58c528677009c18181d30cce19bc324846d0976111c1f583dd167a2c3c596862d09b2164c52f8b2d085e2c941ff833b1621111e333866f0c92315c181846d0c5a2e4c59784d90ede30ec2c98a5f09560ffc5d4833b8a1638f20eac039004e2dcc5a08b6f161612dc22681d5089e0cec5a984a5060a1b4c387844716960fac5b04447804e0f1c189433b96e62dbc316844d096e111c19d8b4e888f113c0ea84ae807300e45b98b4116de12dc0ea862d089e111c2288b5306762d3c257c30309b238f2228cb73088e07545b784a508a1111e2c98595088e2d6a252c46f08e2134426c8339169d1146182844f16e612dc2468b3e889f14242858b5307fe2d0a01cc039097612fc6374039801a113c5d18451121a2efc0678039004e0f1c0f086dd0d7a03cc0ba8b0688a30394013846f07ea181c214814903ee2b52227c0e5001a009c237844f074a0fd43038429024a1e12227c03903ea2e3c5ce890d16f216543c98b9f0ef906160c2894a889b16442c984f516b5003600381fd0019111e4868b44864f12944a54027864e280c19385ff004e19bc333826f0c9e14e428143278cce19bc01383270c91009e257802708a21ae2013c46d004e113c223844d12cd113e236802712c6114c4b04327895e11b42698327089e13c401384550a722a4a278c46d1285113e223844d089e259c29c8964864f134c2368327089e115452c432789a60c9c25784f107162512278c46d08e22544223894e864f13f42788fb509f20f6419344f9967a30e41eb84f889fb0f2c1e48c3909f30d745f844f1988e309c1ea835d17b9134e25784510d72151426989c288a312bc23684511f5e2552228c46d08ae114454044d388da2484257893e864f2cbc59e83cb07aa2cb41938b1e895f069c0d084af030512ce62b8b6117760f6425f8039019e16547bb44af84da06840d38186895b19bc33385548957304c2178c3a8353041c0d444a9803601ba253c3fb09ea0fc2252c92d1265128e47588c10572230a24ec52f0a6a0dba035c0130036021c03581431af1049e16d8126892f0bb434e8eaa862b00ec18a431b897a0f54316846106350536099824102990d1634a88ac829b04cc0a6823f0689047e0ad811e892b130c2a3405d80ba16c20f9c6970b8e07ca240c1c7081a060a23cce8709c2280a02ac0551e3511de24f84970a0111161d087f4886f107c1548166803300643b6443580322a42213c0191e5d108600c84f8802f006400b441f8032187220bc0190ae1060600c818088230064286440d80323c3a203c0191d2503f600c80fc87fb006424043d38032220a1e8c0191e8d0ef600c8a6c82af00640ab43af803239da1cbc0190f390de600c8e6086e3006430a411b8032046a014c01900510dbe00c84aa86bf08cc113817a86a7165436d434582560b3c3d843418cda16320c6c1bb03190cf63458d90865f0f2419e43258d22266a187c0350d410c3625e876a8617130422241558d220552000c001164d0c260008bd685ff000455f42fb800230c2175c00118590ba60008bb6853300045d3426780022d52124c00115dd08560008c34838700046044199800230920cbc0011851065600c822d02663a8a0c6c685131905661648158825727e4095416b906608fc09941538e0a04ca0a8c1c91e1505363d481328223044434285cf157a3d643188e3a8267203c0ed81dd1562203c099814d0746076c0ee8e28829b203c0ed81dd1c52203c0998b4702a2054c0a687bd071a213a0a9c497093e076c27f895282a3203c5a38867049e1eea0a6c80f026605440a687ba82a3203c0998391071e21320a6c38b0f6904ce0598563082104ae2548497094a127c2954099836a04ac04c412f8032072c0638f151e8d04b60dd89c6824f006410a410d883a3972078c5790b021cc2051ca65128a114452c409b8ce6199430440978bb213b203fcd0d07a21e62036c0190c3e188c7634027889e116422a8a948043339c6e681751a350066010824d003220da012cee3034a1e32010c6ff004a210c3d98021093a07c46ef8019004e20da00cc28f0031009e11f8810804b0a2400cc0190146009c01288430a72026a012c0a30ff6121c3298837048e204200cc07f021a028c184830d012e006429c836680330c2c18780190232106c3398663061a0e8c0cc8387034a0094013c027104d00961d183970146009425182cb1886193c2a2821a803301fc0108019085601b2051c841108e211409680a308a6049c3aa878301e2028c422807f06160c3c62785cd1b5d04b61c48096824f) (q (ReplayFast.packedGroup 6 0x3240e783eb0b86179c39d801f00160f1c0fa826d04c6087c15588d887d7014c280842909ba07d41318b29052907d667f81f51a1d0f4e01180f3009e014c1a9801b07ce35ac189c53d07a63e6c34c83ea821b3d7c263810d062614041ee84dd08350fae2a9858a87a73ac4281853d1f350e7e011805301e60e7c68581f519f50e7e0118f5f01e60fac029870086a7163c6ce823a8677227c11f88a6845314f4113836516ea3d24045421f9bae33a46b18dbd006a0d4a079c35d0046014c027801b098e08a403983a30b06163c10f80f30522140409d822715fa08aa177c41f088503ce1ae801b098e19c414880f3044d087e114807307460a340118053009e163c4b740f38a023ac409d82ef043d0346177806d0095003606881750066003435b80f28453008c00f804100a600741d08d9d084e1bf4281412f81fe1202011cf1b0082008c7af85c304d601c408083e30a060e84038849f039604d413280c90e76038c0ab4023808201c4745826b09c2136c24f8499008201c478d83a11bbe0cec29e812f0b161cec011866106f208a41638ede86f30984115433b9e360104038814904d60a342708ddf07423d7c24f81010902136c0e5833b01920de40ab437d9ac607d46cd437987ea0ee41a28c8301460d3622b844912850d166d881f51b110cee1d08344866306b4064426b808201c4148826a854b131c18d8041054a0d5c1ce8387016201ba18dc55705850c4e20c8e5d04d50c0e0168f6c83cb0e7c70f407583ca01d2180cfad0b510b360e580a900910a963a38dfe84d7131c280423d8986260202dc05b00ae0122105c2a5009107ee30d82c50c99069e2dd8018812b1a2c04a8e23132905be2ac869d05da073c05481a702de3ef20d3cecd1e22156434e82ed0542021c0d38171043a3abc2fb8eb083ef0e8429e83688363172c0d8859b0b3a15ec2c1804a836338ac2e54007800e125a02ec00700b901ae003806a81e3001c07841af800e144a0d5c0070599069e0038a8a8343001c366418f800e3aa20c2c00709f505be003852682db001c755414b800e1cc2053c007014d04ee00386b08253001c7cb4115800e168a06dc00701b5044e0038e4a81df001c74340d3800e1e6a062c0071cbd02860038378809b001c718404b800e19fa024c0070361002e0e383d2800b002c002808e807b001c0ed863f0c8614c4743836e800f001c02440398a5e162a013c4c900710036389872b01a5001e003800d000e009c31480a0801b18a40d081a7030604ea003c03d001a009c33786670cea0134137826d07f60c7402586490a72001c23a809f89c213fa003c04d04da00f4013826f07f6199c337804b0c920b7c29c831d001a3a64003803d08da36d418d404b804e0134136803d04de0fec18e831f04c2012c00683c7165e027c74c800718ae2eec18180cf0ef61af42188205024a3eec561409f807a01341368b2f0bce00f41378261096605a409d404d804e06840d384ad013e013407281770309013601e804d165d0286083813a809b009c083804c813f00f45e3404d895a04ea025cb61007b0034013846f08da00f4025840300a6052437184291b560fe41e2849b051207c2025c04b000e01341018aae809b012c10380068097003401e802708de11b4303833b09c2111c74c8719098e0fe41e2801d1c0100f633e866f0cce11e41be8a02801b11bc00681af007a1804025403d96c20034013803d009a027c1f48b7f03ee2ada04fc04d007a0284003826b001a17fc01381ab08de06842368b9317c22fe456183ef14aa2cbc0a5809f07e212ac47b8a5d0252294408a8a58813f0ffc1ad83571752314c57c8c2b045e082a026c0a1009a001a01ec0a1000e00f4026c18f018900f60508007007a049419d80c4807b044c00680a1000e17fc06280270b5a0fb41ef803d04022aca01ec027078e130418987110d7e1c1c351803d0602074c231846d06621a9c0fb8a9b15522b0407780d1080205a40b6816f013e1b3c3c185ef0099044e050800704d62e045fc818f03ee2ae2077caa901de2b02062c1f517250286089800c809b21fc52e40398a32191c1108546801b003401c804d014203142618027088e129c24d81fa827711b4051813b089611244a541fb869a13fa0eac0350db506be0d78aaf03ea2aca0d7c1fb04022d02062c00d0142111c1bb80b9827a01ca050c04d007200340138679035e068423883fb017202840c7842f07fe08f40628f550a7a0752217c04d001a00e401383fb01720d820eac8850675063e0a4833a8173181c0d781a108e202e42bf88f481432d5c0fa8b8a809b00e41ae835b004e063c1e381d50ede0fac1f88b57184e2bc45c58c0b006a01ec02680a104c62ee21f8c3f106da304a1f8c46d08e212ac51f41d5807206840d7835d03aa03140c7800d0cf20fc419d8e8b051a14f411d896e87e30d741ad81a70342060c2388c2b165e2be4609817506da24f219dc46f05c3181c21441d5807200340ea82e08637009c1fa890d165e2be40ba84b285c30d740d781a1019201ca0eac35d004e06bc23781a108da052414883f50e320f14064801d1e35063e0c78b4f03ea2e020c7c26b001900e6006846f08e20b8401c818f180d00e61708039001a009c0ea831b04d62c841f58bf8863711bc238818f17a10756170800d08de11c40ea862d031e) (ReplayFast.packedGroup 6 0x30405f8048809f0e34025403985760632003c0070072013c03a84e1022e0e840f18aab03961fd422140759bbe001c1468cbc809f013c1438006809f001c01c80e7009e078c5558007039600e422283ba809f1b0c01cc007007204d41438f5d000e01a403381f103d61264766842f059900e6003828d000e00e4048804f050e01d2027c0070292072c731813507da1d8c74f83a1009d01d62778ddf00e902465ae800680730a44003403580b607ba003c3a1012205ec32583a1006a032c21d8369006a001c27080cb1d3d001e1d080cb000e00d421d8368800f00d406580070afa0b04142857d000e0bc40658e9f0276130c0038d9901963ac41a28719087601843c0873b076e0a0c273803904c6189c5398c8f0196377c00386bb03ea0fec08881291ac61bb46e241118372044201ac3a1006905be1038203192103461f08f88806b031c1d08007019616241a085d31de2054c068816f1e96126405a87810e760acc7dd81e909d600fc282874114e60ac401a83d3191e0d5201ac8d900690ace2e980d1005613b20b7cf4b023600fc3c0873b076e07a428287c7056504464978da7080223544d48111134104a62238a9f08dd034677885890682001c7a580d102523b647668969043a1cec70d41298196054c2c480070caa10a43f9825b093903467a580cb1de2054c2c686810ba60d042c48061000e0bc415a8781076e3b647668969043a0a7c137849d0b5604a40688431135e267466d88d681a300ac3a040cb8512001e24b848d01a22674788816f05a639fc24f8377074210ac2148f110d3a09bc23b8eb102f63ae416080cb082e303c003449f891a26c424b84ef00c2235c4da809512fd125e068817b143a2672246c0d1051e2672240cf4b01a6186c0b840918a720242068c2f501a20a52200c23f05ea320c600891081a30e840688ddf18f1034634c81db0ab63b342ac8e4912d23aec70580d1080111e60b0876488eb26dc15e891680eb26d44ce897112fe01d44d740359e9637546b88ce91ac61bdc02980350dba3e843598b7b1b7105760ae83d0821700fc6d5810a88e7078c0f680ef955603ba238c99d0dd226c2237c9d711ba270c32f891e888f268c4d388d5135219644cf40a181423a7a1a6cd55088d028e051834d1296112c52f446d9aca32b41028dd8801b347c6e98dcf19d237241e6800c88c713242e5446188ae24fa228c8e513ee24a43e289f48247044c091411f823e0b8a227c14b0b9510660c7841906dd101e21584290766106a068c40701a10ace17182590565046e7dd811a889b123c24d85ca888f086c09bc087026e3d2a221c2cd14e1046e7a5811b076d10ee21d800a8433147410c40758d1a01d221dce79054910c62c287f2885f021c10e821b02ba156420840ad815a086220fc2a70341024634a80908817055c5464401843a3a9427080ac87ff021c10e43f98d161a0c54b43f1829605b41fb43ed89be10621f5c0fb00510f9e203860887a710ac6078360877f3dac1fc437d88520df4215406b8a0a14646aa806a86a714fc2988344800f1a7417682bf051a09b4215842907f20ec40038352835b051c0a08182833f067c0d680c2868319841a0411f823e189a1ddc05b03d507360bd869f009502be70e81cd015d08a600d8228876f098414142a185420eea116c22d02660bcc025823b068a13a40f8439f9df629121c9c8ef144e288c5148659143d08a60088228871b1c942f0836e86fb102c1fc41298fde04a21a9c40b0c4e012a1a2c5e30bbe0dba19cc6890d16298211bc549046d0cc61ae80c6862726fc4d242e18c82191402542ab8bf218140254293915638d2135c4e90be508a600e8410822b052c08a827480330bcc26480190366151a10fc00b00560a92091c1230091028620380a08367190c0a5414587360ce209bc137028a0122011c0230db903ce0cf8330803f007c445404f8cc619cc2c5402380661af43598a8e801709ac01180f3009e0d4c00581b307ce17940798023009e002c13583530036131c189838d09fd06ce0058073036614f474541b380e603cc005802304d6013c1a984c702860a441b2801b0a023ac428184db06aa162c3348113087608a2086c227054208aa005c02304d6013c1a9800b16ee25ba00fc2931355002e570802300a2043403382e1098e09ac011805100ce013c07980c9039e00e40cf81b31ebe007c1a9801b15c2043400e821f00c2002a01cc5ff0a020a5426e8cae8017002c26382ab01ca13bc1fa80390a02140c14a84dd06fa0d14141825906b614e41308c830726366c6eb8dc91ac60efc6dc43939b4e24bc3158392807317dc301839f09fe00e41b783b70b4a0d540268364873f126c27b813b078a10e430c8ded06c90df628084db09ba1d6c14a828304b2098446c837c8727128c712891b180226821c6c4991f350a4e1c689b084d7014c270826a843f087c0398149043e0e7c0798ae100460144086804f00a60d4c14980b914610a4e45984ef00e622bc44f833b05260a2c1a288b7114a11cc03ac5d100e90aae10d82ab1d61087e01180f300ce2b84028810d009e131c06481cf07d6181c26380f30046006c027805306a60f4c5708051021a019c06481cf07d60aac10f40398aa600e2155c5050436202c24c839309fd087e7af84c70046013c0298ae100a2043403383d301e6))) (q (ReplayFast.packedGroup 6 0x291c4c282c7041201cc6b580a906d20acc07381a388aa114c4a5411180220e84088412180220a3c090802b0016026c1d0818d9e9e08a46b5415987420104093c2ad045201c2090c011051e0e8409040e7871203040c680e7145104861fd811f9496046e1268a1e82230a3c5da40e792661b6450040118006004411580e6821727fc0888a6481cf042c02080e6821705ec6d58f4b0742104452b40e780e60e8412d817b005636ac7a580730742140c008812b00060a541568ac705e2079c767826b0dc609fc13e81e9193e025c03a80e70216046c3308371089d046e0e685b91d2a0d9a085c4910b8a087415481cc81cf04ac5cc85c713c610dc0e6409782f60ab44cb8f3b06c6025c76740cb8ba2043c4c140979cfa059404540118742004404b82cf1ad5025e1d08a570023098413780030742140c0398f4b1b56037c14a80cb00220104267836901ce0b6c16e82270422025c14a83a10a06133c6d58f4b00e61a7c085835f0ca9042e054835505e61014116827f03d210dc03a40e785e62b1c0bd827f1d9e0a8403a40cb9b563d2c1aa84110ce6046a04bc355068a2ca405482f308521a7c3f9812103d228ec03a8437045900961e48df480330b84065824d023d000e0158d9902b200641d08289051e000c2d685fb0c0217fc26485bf0b6a170c137826504e210d40128097075e35aa012c223041200ac03985210742018451d8f5b01a60624012860b02160e240dc82b302aa039c4ff811197b223fa073c0e708a61182085c74704b9000e0398d991b56000c020815700560d74265835b07020064147832302b2049c1e385451f76002c2f383a1021635ac111820d047e16444a989cd14320934470837b03aa1da2085c003008200640ac8fbb051e0e84110838a800700641478dab1e960e84088803f0006130c16184111ad5000e0ac811100e636643718019016a0e840d1810b02d228b44e6830b0005068e131828f1ad61014339866d013615841f085ab0869044600c82891b563d2c0ac83a106a609845ca8223072605641a9828300320984111828f051200ac6d58f4b1b3201cc29083a11ad6083412f8f6b0936175c744840503ee026c212841b034629cc08882128727130c30182c3083e0312141c15906a600641308223051e0a241d08d6b041a0a0a1c5ceb31ad50d4e00c828f051201cc0ac83a101de09d2170c6e901950a8e466894483ef088c28c8b950a821a4c45583e7080a07dc1554281857a280212ec223041a241c470892f049a10cc49a8203071637ba12cca3712ca242c32f8a968427255c1268a33145e24dc01c8a0481c307740708f6b042600a20acc019074205ec039828f055a101476782891d12387434984808193124c2a340a588ea267200cc3a10a06006403980df050a3d6c0e78f4500560a041678e670cc6198433284ed014a3d2c5c4815906ba04ac21a85c104ba068c05184071bc22e446c440a5803201cc06f8f5b059e399c331866509da04ac0e7873b0192029412c8b8885030e8400c807304b7037c52b42598b8210d211fc3af047507de30d8b8882a710e41b040ef8442096a00cc1f7003203bc2a182230a3200ac14a83a10a06135412c411f823e0af411f89ee81df0a540fb826101de1fcc21440ef80320b74163802b052a07dc1d080ee823f08fc49340ef8a66076c34f84290856323c7c483b30c4e03bc21a4019852a0bc403981f707422b1c156817b02a6014c1408969015207a47678019054605ec13682e10e860734249811e85473a0c64f425b84722ac46b542399eba014c7ad80a9047107de1d0850305460d4c1d0825b0a8a1a7c32a8295044609c41d08d6b099204ac1788a3b03ee113a12dc353054614cc14a85430056096609583451e9636ac12c803f04c62ca4014425982560d1464f827504b2096c5c4836f0ac213b21a9c2a3052a09bc16d826d05ba14cc2a18353008236641a2811a86a70e8415a83fb07260b4c1268a9f12ae114c53442a3852a0bc41d082a302560e9c1db83530c8618fc0bd804a876f132414a82f10d3e151c0d782810ca90e9e151829507420e9c14a83a1076e00fc1318b36876f327c56342a3852a0e841368073158e0a0415188ab076d0a8e34f82f1035e151c249817b039a0ab4767811f8546047a1dbc2f105c20e9e1408ac68743001c039403d8a7e00f20c0c12b030103f609580fc8527001c14940e98d1a03a218ac3d7062903d634680f4872f169c213438d86aa0e5a1c2c68907f10a960dd8e2e80170a9400542cd85e60b320fdc69703f5045e24e811702990d565a3814c81df078c077434189d2012a19dc1b507090cbe3448574854f06ec28a41fd85761c9a0fbcc9f046207a40d340918676090412589de8027004c2544007800e0a2404841e59ad23312003c3a1000e153c325843b03ee001a088cd0903fa0e9a06ec0dd00910246325800701220444115409182220244153800b08761a640f242a7800e044411380911d1e377c153411982323cc433b841885a7299447c8a491446197c4a242b394ca251451185b705650ade22782748567251414e8a0a856333041978cb4854f0b1c5ba899285070efc13a41f5854e09d20c6c9fb064e0af4094c2b71421045e5048006822314f4003409187420242073c6850d0e11f2065ca2911de1a146888bd913e502462a7800680eb) (q (ReplayFast.packedGroup 6 0x8608a802080e301c4001828d00e2000c09e8545033a0a1c070826f067e03f411180ef1ad6088c09584c90b5a148420280a9041a15841d781a70b3e04a406e80ea81df000c03380690292050c09e8e891476051c1f9844c81c301c40018287067e03bc038833f0006019c0348287029204f413a822301c20fdc03f811e82fb0f8462d416d83aa0c2c6bb84b11ae5051e7ae81eb0462036c1de405d810e0172096c28d067d016602c8ade814f10a45e681b880b33a7402c8eb7091e2ec2038c071014e0a3c2814071814e01c419f8c77080a35aa038c071014d04560bb817919a1044e31f86430309029e05382cf014e044c0c581a50152073c176828507761b0a089c0a7051a029c1478545014e0454355866102263d54777816d025a14a44f1842a825b22d445c8877116e22c42798449028d044e0b68521025a0704355868108fe044c33281c902560a144f1842b0a1e0d641d181891c0a061c729838701ca103419b817c825b22d443b88b709e60cbc58d41158a8a029c08a812d02db05b4459412d83460e441428a6914ce27f447d8947025a043c0328d9e834721f445a88b910ee22dc22b84f3028f0a144518306822b14842a28115028e05b61278a60828f029c14285450a4204540fb81c108fe051c089816d00ca31c2089c8fb02260cbc47e416d81ca01945104147918a251c4a48c331255045643e88b5117222cc45b81b70f1504460ba81791a4504362368c71040e079a082ca4d09e6292a02dc05b03e103e62b988b4814f35ac08281dd0442029c08880f9018e0e241048521041a151408641119ad6041405380c7071208841048acd041a151409482b308da1ba40d18a1e81f32a1c07c8a72821b04a415986e903e9029e44e80a7021a0a240208c1e821b04343858114814f041410782f3044207742a2869f021a08cc053814700be13ac088410d9e56307a053c5430a8a1a7c082820d05e608840ee823304620434053842a821b04340a3c1151e76306a08ac3a306b20aba086c2f309c613ac0b6810c8223044408a8434814f0a1c1488141028e1a7c05382b6820b08d408280c70712088c15a82dd05b6073416986e9143e28a449987c511dd0736111826d05ba084c13082c705b609bc15a8105018e0e245438521078e07345588ecf09ca150c1ac82ef014608b407941cd839a233c51181e9126508d608288e3150e0b346b5417d91b605f2058c38106fe02c4645422d8406081c63940599d3a3adc1c6805904690416116889c81f303e4082840a845b3a7460f421383b61b0a0cac1951c2d08460ab8ee682530c9c0948281052e0aec193405796d607ac6658057070d07de1c286850d1e2a62068cb6b01a2327a053c0a7034103ae5248a1f01d6293a0fac933145207a601c8a0082ab09d40aa807e83cf34f40b98cf483ab0c2c25f84b51bd5073651489eb048e29a20dccd4d087d00960128372825304a45144159991232c41e58cb6804b00941ea8158804b00946f2416d82da10d20dbc4f3065d06761488002831b19ac3398677009d059e143800282b30f2c6ee415586023daa0a8c01b02e1020e05b8e8080bb01740248083005102f605d80bd18e904de0db88788267131c7b2405b803a016a093c17b0b15048e756896e82430a6c152411d82760dba08dc4e10f11016e00d816700b5044e3b988fa822304241f5410d9c5a3824209841509d22eba064c4a10191042e0bb8cd481e7379c7748d8e81d70a9c49f40e78ab2001c0a6852f022e0d140f484ec81bb33f45c88dc71a2a0f346e140d99392267c15e89188183001c55182ac815704cc1218804809739bc02540a781b2037204dc9b509e626ca04cc4c9035e18fc2a3409785aa0542045c17b1d9e0ab2038c4c3013d01860ce838680a3373467781731a6501060558f3a803333c40b98d3680230b3c115400380060e84030801105120a3c0b580970bf2181430086070136010420180731e9636ac038815700a2022c1c480c1014e19b433d817b1156044c1bc8227041226141ab80190456043415a80eb01ce096412689e108a223c42b7810f0131039e0aa86e908a22f6407340eb92ae093407589e0803305ac1ee831d087a16ac0b3823f058e006446840a78022026c1d0828f0319022e0b580f30e76029c085817b11560de4113851b06ca022c1158f9b056a158c08d895305462864088845505a5046e08d8956811719b41ee831d088216ac1fe808a82232a7c126825912ad042e0798405055a089c0dc822a8137025c008828f00060e8404d826d045605ec15682291d05039e47f88c30db223a200cc41d13c6006204dc3a100220a3c04b80030136089c10482890456291c4c282c701cd03ae2b78a2f11e62f644f840e784560ad41d0807300c235ac05482b302aa0da41c480e70dd2042c22b893281371804147817b055a265c1798ecf01520aac09b851d1d6a07d410e409780220a3c1448003013617ec2fa85b50b8609bc132822b02f605640bd83a1132e0ab476782f300961474054802b012e03047a58dab043a393c154811d0245026e008828f00060e8404d803f04da08ac0bd8126813700ac008828f00060e8409083c70222002c020809b1e9636ac1918fbb072e12447cd82ac81333bac51c8939140e03ac22c80988373012c2028afc822304840888011051e000c1d0822b044e) (ReplayFast.packedGroup 6 0x9409f807280170154005403580d225dc4cb8035050a02ba01ac069132e25dc01a8e1d02f6146424a8041000600ac1148f3b051607c408589528083146424a8069006a2a744cb897702160a140204069805200d670e800d004a067c543806b006a01a4037ce4d176901a615681cf00d100d60bd808b1d9e073c01a406b82f6101452b4029809200a2034c5191a55017e30882bb166501762a28f9e80b70b7c0c4405992ee00ac1574057838e015c0c1826d030d015e0128a8680a31a54262863f0a5a15dc0d9811c809f078c795404b8d161a144ee40298006031a012c049000500760bd8058803317f408840159366222c1c889b0801b00340ac82f305da25ba006c00d0afe0e8c0ac8359047a140c157828f03b100360ac8029001a09c413783ad16ee062400c80d48027005400e806e801b00a41ae800d004a256c0b38073051a004c320864501a63cac4b7401380520d74006895b00e600940098135027a050c13a804b1d3a02cc105817080970d740398885004b14ec038400d82b20094146899707360032012c073005100360ac802906ba0e241d183590b0215e41d68073051a050c09e8ddb0026003401282c9030605c40d28122804b0ad41718ed312de08a40378015035600940c5400d9bb604f4146816704ea0624025822900de00540d08ed30b52009406c800c8097059c0358155114100be3638278805304dc014860102b213240a6802f1942171c321863f051a108c4cb85790a5a013a017c02902b204dc30084c904e209bc01780f10b960f7c0c4852f073601740a6828d1e0610a40cd80dd08363adc361402f8c0209944cb8e3706b20d7414683c707be00ba014c0570af21604361813702b200a41c4835906ba14e41cd8eb700a20ad42388285051a0a3c63582f9057e0df405381290096016a028c6c3026e015c1cd8eb70a6a15e42c0815900a20a1c142828904fe10a40c780e712dd014601481890d8605641c4805100bb03f406a40518312078c146828f00a2216463840578d8605641ac83a300ae0a144cb4051917e247c48989a5124500a609b802906ba0d640a0815904c6265c147842b078e0f84017c09b10b203cc65c8c95056232a2014c5390af216041ae814102b200a4017828f00a203ec084805880a3014407b810300b306544b7405190b226b4028805f0406331a017c14104c609b4215842901f604241f08195005e03443f9402f84da0a5478186c3033601642448472805315e40a0815904c609b41c48029051e0aac0178425020e0294238402f86ba050420e851902da21644d680b100a2035c2d2802f03c20f0c36e81650d66087403b805d0652177202ec20318f900a60a08263029a10ac214810701f6042402e828502fa1fcc0e8802880bb0504214842b07c21464136814d052a3c0c0cd853501ba106c70486c2805300a4207805c803301a4487801880d3347c67481751ba5019e2658070809303fc09a813d00d2019c02481cb03020a1c1468f4105b60302024c1cb009239b40af40498092001c17982ed1ad5012609c80e30396012403a8f5f098e3d946514075827201d402480e30646019c247828703e2195203ac04900ea0d740b080e30e8a04e4003829104da026c32889ad00be37e203ac04902723b9c76d826d06ba08aa024c049010e04d403a828d026a0a1c00380ab02b9021e14681cb02c601260038e8b018602fc09a800700e2234c0e58049027a04e407181250522089c04383d101b608ac137807f020a055a061c007018505860e581391945030e03881390396030c115826d1db505261988070827304e40a482cd02bd05260d281491dcd022e003808a80bf058422a8453124900a60ed805f005105864eb8459123d029646c80a50c3616f20afc28d025f001c6b540e381c6001c0af8071025e08aa0afc28d050e03fc09a800702be04bc09580ff026a05760ae80c0825f03fc09e814901c633b207fc1cb000e0a3463f8d6a813319ac330809881c703fc071873b038903fe07f806901c6019c1ae8007025e234c05540ff81c603fc66180e3150e06b209bc16f03c9038e08081370292031c0b0813707ba052409c8a87063e0d741bc88d301c608420b1c0071011058609b8149000e0a344018ee6826f072c09b8ca282bf0b3415641579be637f469c87851b1504de0348135026e072c1fa828702be04ac0b083b502ae0f4413a8f7908f23daa0b0c13707ea09d47bc816082bf0a1c146813502be0b7416580c181823d6c7448239059a12641ff415f87320a340b58135026e0fd40038e8b1282057c051416183be3ecc0afc1cb0772058c1e84137826e0fbc137818882bb05840ae413784de001c74582650b8e0fa41f183ef026e04d4095839902be028c4a0415f8396058c0af83d0826f0fa41f78cc2821b06d409b40fd81fa04320c6c13d000500e64bd891112da00e44ba415382a60f120c5c99f0dd2270a02dc05b046d06161ae807082b30d740a3c53d00e104a60f68ccb1cde0d0208fc2c5147904560a680071009028663b80a080d73dcc0354111898a06c2085c9bb184622541c789b881fb31c41038111021633aa077c23b046e06946c34051992632641ea8c8c8043008402840eb8a32064477a40e1912a274c12889a281bb198c0c640b182b232fa029c0531e35015e70482af00ad02a61c18b6b0161)))) (q (q (ReplayFast.packedGroup 6 0x10c58e8b490c5a01dc1008ab480ef119c232803f02d2117c0508ebc80870d5c23580431c262c8a021c46b0266010c7098b50808711ac7098c1903f22e14371820515750096004804108d6119c0128beb00860f1c5b68c5d07b22ce41ab8133183a319403d82730691011e03d846b08ce31b40404043801200945f58357183a010c2638c6516da1bdc02386d6808701ec004802517d60104235846706921c74397874b075231140218b3901023172023c713006100960048c51008212f400480251806011c6228077183a148c052407788120dd40424047801201041e783a90e5e1c341868c5c804b0024020846b08ce11a42328c5d061a0f54383870d0d461d2c023832d08ba2b3c0228175004a2e0c59c406d86ae3052028c35b0062070a004c0af001201040368ae900621c8436f830f169100260368041097a0c5c059806d00a2029c0208ad700120f5457d400995f60924235846708d2119405887070e1a1a8c389872b0e960d241a383a908b600242428af30c520ccc03b8aea816701b4057804117be12f455080a515ed02c632e8ada80db0144057806d014e01045768bd31646305418687070d4602c45f98047031a2aea058c0ab07aa0c34383872b0752303431481c3182201de1e08409093605140644051815e01b4053804108ce119403b805117a60f6c05b40518082029c03680af00ee014425880b1018201442588077016202e2040c46708ca3c2203bc46b08ce11945748aed07b638cc57d87070e1a0334389874b01020d241a3845d15c601dc2838177043a2b9c14b829f04ae2b92028c0b3018602fc5748aed15fe130c2bf8e3315f61c1c38687130e9602040288ae30c521d0a05fc0c308ce119405f8bd3016f38cc60a80b70e19030e1ed80c187b22f8a05fc0b9097a029205cc46708ca00c42888be2816f05d424140b38492070c18484bd01630f6c05240af80da01041ae84cb0492070c175846708ca00c438e872f0e9602bc00083d91e1102be7b283e5078e0ea40cc406d814e01041ac824900da0d6c184406d80da0bec175830d0e221b7c37b826680db145c2338465015e125400582eb00da0c341ea87070e1a1cac3a583a908ba06640ba843900020f844e040af8c520bac055c46708ca0c341ea8d40814f01040a3835d04920d6c0e180a705fe01ec0188e270605029e265846708ca0c8c1e3803105d61c74397874b075211740cc817507ca0002052c0310e2e2422051ce410655028636f874c80a3119c232845a808301045b8404788d611a4023404184022b4c0128ad3014231a410f8bef18c2315402086ed00a102860508bef03f2014c5d040a19f062c1203cc2d11e99015603c807b00a9004e323812b002500be0178f58813f028426b40138142004a036c0a100d9006605080188133028404c4075814206ba039c0a1029501a61f48ef280b306f4786404d84f2283c074403d80e6093c1a1402b8d862d7400140218056348c01e8d150042087c640403d802a3494667872919ed00ae1018cf68043080467b4015802a01a40508015199e00ac691821f1902132c0958389018e00841b5835b1a3201d403d83030d5e1c4c1a583490a0e09dc1b785a10b4a0134633402187121e44010402b802a00f40158ccf190202dc04f805900d30d7468d4059871201a201ecd17199e0d741ad8d1b1a3202ec2b9836d013e290c4b988b4802b005429e80151a4226c429c89b708ae2fda00acd21007a016468d8f55014a0d440c480150a8a028a052c36100b300f469083590746333c0c48d1906d601ec038891700b20d2422589b080b3346403d87210d6a0c0c02c8c80807b028468a8d21016a006c689802906b2333c0c48d19006e2dec35786b51c321c4c38881d7171a0c34117842d04ee0144683859f007a028a050c2f305da01ba02ec05d05b2265a031c6bf0d6a03b400780630119027e003853d111502460548f54811706ec08640678a6e019a00dc007003501fe1638a00804f009c115406f825e024202fc05f1592148476e40358b1a00342c3401b804a00d400d8137004e3dcc3a182930a06031404f807e806b009c29f8034804f0094045401b804e1514012806f0035009e012801b1caa061401a401b8a32009c0508f73069a146410d801b1c3a12540f786c2814301c41ae8028804f15140138ef503f60ab204dc04900062a32013c0250116009c26487431ee616e413288ab007a03bc075408b82b2031a043c51903ba130c29d85771ee6028403684e100ff186c11b821880eb157c1bf84eb09be00ac3614073916a09044f4406b9e5613ac79d40519a0a0804101805080d3031c07c4051990a34fc682821f172234b2010c189003e008448b401389920144089400b8a7a01d4003806900e6040403a857f000e01a4039801300d614bc036800b0afa15dc261814d07e2045c26f811902a60fca03ac069033a15fc003806900e6004c035852f0a72002c2be85770986053438c82c1089e046474289ad017201fa034c069022e13841bb406980d614bc03685770e32187c0348075046d01a638c800700d101b62be84c3000e0534026813b08421402005c53d000e002c261806d1d320dda036c007001601ac2bb814d018a01b41bb80758512381c0a8811a80d70bcc176856480d30a3c4b740559aa608040128ca6807f00fc09f897c8083) (q (ReplayFast.packedGroup 6 0x641468001002a002e44a800b1aad0056000824100321a740bd8035050a0064147817b003e3ac400a8ea512ea0cf44b5401589c2005408d400180320a34045828f113226644de8065013a053c1738d4900010076142896a80030004541401b800e274c003804911be00641478003018e0e241428989067a276200cc255000e2ed200bc06b003d0056056821c8027235c4da897f134a26c2007c00f04e2016a000c0010d59003e02d80f702063b2c2a28013001e0b6402e80870039004e7658545001e003416c89970baa25ba007c2df1c0a026a005c68b10ea06fc087800b001e1d546d6801311360b6448b8ad10896223c449861903e5004e6d685d108f60a94224888f122e224c0ad81a8801f1744087868b0d8a1bac3c1800f1eb1002e2e8810f0d16222400586c50dd61e0c02c800f8be209ea005c889001e226c3aa83250712002c34a8539024d003e2e881bf08f630044478917020e003c4498449153e368415a87550dd61e0c026400f9802245c0df85d108f6223c0ad801308821a9400783a511220e7c6d04013821e1a2c0df8625110e0ae45cd807d03fe0bda007cc01122e056c22086a5074a224407a8a450c621c0c39e400b912e0764085804f062500260bd8ef10016049a002c4c500e60dba000c46708ca29640008311000a11ac010839b08ca26e429e8080800b005402480b5001e00842358465073a254453a89b91202005c012800514f2121c1268a2a800b11ac232800f12a200b404280190026000401b8311001216b432d84670326195c234833b016229bc3728f4907e61c1c3888a13083a1cac35a8a77000a2dec0fe83ab02ea2caa00bc46b08ca003c010839d12a200b40248901137202d400c8013000200dc00485ad0cb6064c32b83590036151402a8a79011e0cec35780b10e2600c400b4015801e00840008311001211a4232802307460d441b384c90066245c4e58099005a10f400a859f0762191c23185470bb61a6c03a403380020c4401083a306a20d9c011800f08ca0b3c00a802d1289005600c80010622004c5e180150112011c5e4402d8032004c0b981791661008e232802301c1009600c80250025008e010802306a20e8a012cb3902ea3172011c00f0042000418880090b5a196c32b846506ce3b4c2908545074624bc012802d152e008c50b402d9da6093400485ad0cb6195c2328a071472008e31b878f0de20a741048022804b1194440896504a224e2007c019001d008e74e8244804300045c88266802f119c2328c1516463c4c60640018046000458e8013002e00ec5f140178046003e2f5846b08ce119452c8a4102b6027c0c188b303921722000c00100460024235846708d21194266800f06ae29645208a53107e0b940ad801707fa060c19a8060801f004c235835d06ae00fc016800f006605d462e80831829003e1ab835d08d62cc459c8b2300621c743a58025004200cc00780a708b22c2425d8e12801f00241e383e31656003c020403f86ae0024233803f154e2cc45918f630fee00c401983c716561c740bc872f00421664020c269162500fe1ab8009007e3d8c01d8ac4807f00241e383e3006605d461e8c15069e3c12007c4670b321cb438d835700622c8a000c02300260c24000800f05d600ee0ba803388ca2512007c16900260004019800903122a1413482c904ce0ba40e980cf007601441ad872103861afc35a830500f603b4007808d00c6049402280b5170e0bfa01dc013042a0d9475e8e7d0dba3d0c14c402588ce11940bc863308bd008e0118025031a2ad2012c02304022d22011cf170011004e0098ad7003309c4004401380322ba400983c715f600242338465062a1c343a5845d02ee09bc573401980260f1c00483e315e63c14396871b00322bb41248f2106ba2c0a00cc3570491004e124800915f62bdc0118aff003217f4314801316060094574835715b62bb421584bb0642159c745402588ce11941eb803b0972351a011cafb004a2bac01f8ae907ae008a01fc249001211ac7b18aa506ba0d5c7ca8b0315da1c5438d8f20804b2bdc57d8009014e0f341eb8af315d2167c2048e5100d1008e051894c8013008c57d8023007e2b5c0048b03014a009402083d901260d5c576403f804600fc5798009160601042458afa807f0294011800916060094020846708ca2b6c0218aa506ae2bec576862d1e422bdc38e803f0e9605a422f4043804602941f28133040a2bfa012c249004700240208025042a0bac133804300020f640ba80230e9d010e02181990c5a02ac18481971c1e01dc17d820505fd010e24582ea804b01b4021804101420092053c4651491028601b84b706321c343a583950e221b7c75e8b62808701b40128041014e02bc1ab804301ca0282021c0a7015e0d5c60a80b316460f940218c1081432d4460a8b23072a02843a740b3814e01b40128041016630341d4872d0e920e5460a40b386ae02be0208025015e029c5e9806d0e120d44058c46b08ca02141d88a6e815f2f6c2458be2814f01b4020802508d63e4c38e874b072a2d8c2358f931f4a1c82036c06d014b0024040c77f06cd01b6040802508d62d8c75e86d70e263e4c0364081878e010401284b708d618b41ea83cb07b202040218bdb06ae384c606408187aa18b425b846b17be0d5c7098c1080870094020862d096e) (ReplayFast.packedGroup 4 0x4c19f8add0011001600080670712004c0a3853d06b63d5405480050055004e00380490002000c0a44005847a0012004c28f002e0034009853d0011004e1468001028e0d6c0ac80170006140c009402193da000200fc2070406325a004c69d0011007600b8b7680370004001853d009204b200cc53d0001005e0008015859e009a009c02b01222a72005c8b91166229c600887c800b0c6c1bf400180320a3c000856d0092000400c80df120600140f1824312ea25e4189801c800b00042b385030055000608a80011366006414688d700321a74003828f02f6002c44c89d50482019414282bf12f2262c17e8015021e00d4270811b042e3a7c0028eeb023e012a005c019051a001c00580190d3a001c0bd824100ca004c4ba828512d602542778034802700641478013002b006434e800702f60e24093858d002e3a7a009c019051e0064142817b0d3a0afc17e81e3051a004a000c0190002245c63580190002245c00a889700360a3c4ec828d050a237c4c480650ba2043c4c189d28037003c4ed828f13b216b42d789c5020e0a3414282d111be262413a8065021e274c129802e802b01240018019150e01e2000c019051a235c00d89b30002006434e8169002a09041cd8e211e52148429c8038802b0064147828d00162262000c01b1366))) (q (ReplayFast.packedGroup 3 0x18bc0654003801228944d9803d1df22834104828f14ce22d400a86f50eb2000c05d8012802b0a747708947012e296a001c009144a0a3c53387590d96000c009c28d14c22c6c47d4003801228944d9803d1df2283445a8013128e0b5414680030179004e0a7817f14c1002617a833e800f0004003826f004d001e003800905ba0002004c007000a1942003c009002600041678a29002a015c00082cf000e0e2402f8932802b0004167807e80270ad400383890dd1001e0008015144609340038a60801b007c3ab4009804e0002002c00d00260064000815900e20014004805315390036009800d0036001448280098032) (q (ReplayFast.packedGroup 2 0x4845144003867e000c147824f0a0622dc01584f303c60a14452828d10ee239c4594003801226cc5128003059e00141124003801228944d9828f14ce22d40018a69001e28d416b89470672298447d80650262292c0028d4a800722d40048a25000a0a3c2818a6700062984146801d050a23ec4fe800d00ca) (ReplayFast.packedGroup 1 0x1000e00a2000c00500020044001802100020b6c00082dd00de00040028b0d0006159c005824b106220d451189331402))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21383 : (runProg 6 (evenMask 217) (s21383,get4 s21383 0) p21383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h22 h24 h36 h44 h70 h82 h88 h90 h92 h100 h102 h110 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4298 u22 22) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z5653 u36 36) u100 100),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨Z2204,Z6592,Z2204,Z2204⟩,(R u92 Z3113 92)⟩,⟨⟨(R u1 Z213 1),(R Z4764 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1376 92),(R Z5843 u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2509 49),Z6737,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3264⟩,⟨⟨(R u90 Z501 90),(R Z5032 u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6092 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7049 u82 82) u110 110),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3618⟩,⟨⟨(R Z718 u70 70),(R Z5344 u22 22),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z2025,Z6260,Z2025,Z2025⟩,⟨Z2899,(R Z7275 u82 82),Z2899,Z2899⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R (R Z5711 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2278,Z6627,Z2278,Z2278⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z318 15),Z4806,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1481,Z5943,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6775 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3317⟩,⟨⟨(R u79 Z557 79),(R Z5085 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1757 102),Z6136,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2753,(R Z7124 u110 110),Z2753,Z2753⟩,Z3670⟩,⟨⟨(R u79 Z746 79),(R Z5367 u22 22),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z2072 102),Z6291,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2952 113),Z7356,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R Z2344 u110 110),Z6663,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3212⟩,⟨⟨Z397,Z4909,Z397,Z397⟩,⟨Z1528,Z6008,Z1528,Z1528⟩,⟨(R u49 Z2551 49),Z6871,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3432⟩,⟨⟨(R u92 Z607 92),(R (R Z5151 u36 36) u100 100),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1817,(R Z6172 u82 82),Z1817,Z1817⟩,⟨Z2797,(R Z7177 u82 82),Z2797,Z2797⟩,Z3735⟩,⟨⟨(R u15 Z767 15),(R Z5398 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2133,Z6495,Z2133,Z2133⟩,⟨(R u90 Z3006 90),(R Z7629 u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4044⟩⟩,⟨⟨⟨Z141,(R Z4696 u112 112),Z141,Z141⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2374 u38 38),(R Z6699 u110 110),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z452 65),(R Z4950 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1546,(R Z6040 u70 70),Z1546,Z1546⟩,⟨(R u113 Z2624 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R u79 Z658 79),(R Z5183 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R Z6216 u44 44) u82 82),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u127 Z2850 127),(R Z7225 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5457,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2166,(R Z6552 u44 44),Z2166,Z2166⟩,⟨(R u127 Z3061 127),(R (R Z7759 u44 44) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4306 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5660,Z1023,Z1023⟩,⟨Z2217,Z6603,Z2217,Z2217⟩,Z3118⟩,⟨⟨(R u65 Z238 65),(R Z4788 u22 22),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5851,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2518 49),(R Z6751 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u90 Z505 90),Z5050,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6103 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7058,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5349 u22 22),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z2030,Z6266,Z2030,Z2030⟩,⟨(R Z2908 u88 88),(R (R (R Z7283 u44 44) u82 82) u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4492,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5716 u36 36) u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6635 u44 44),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3177⟩,⟨⟨(R u79 Z334 79),Z4852,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1493,Z5960,Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z6815,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3324⟩,⟨⟨Z576,Z5116,Z576,Z576⟩,⟨Z1783,Z6144,Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7133 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3696⟩,⟨⟨(R u79 Z751 79),(R Z5372 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2104,(R Z6332 u44 44),Z2104,Z2104⟩,⟨(R u113 Z2958 113),Z7374,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3986 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4624,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1192 24),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2351,(R (R Z6675 u44 44) u110 110),Z2351,Z2351⟩,(R Z3224 u110 110)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4917 u112 112),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u90 Z1532 90),Z6018,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2572 113),(R Z6880 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3452⟩,⟨⟨(R u92 Z611 92),(R (R Z5155 u36 36) u100 100),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1893 u38 38),(R Z6195 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R (R Z7183 u44 44) u82 82),Z2806,Z2806⟩,Z3745⟩,⟨⟨(R u79 Z787 79),(R Z5402 u22 22),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2141,(R Z6519 u110 110),Z2141,Z2141⟩,⟨(R u90 Z3011 90),(R Z7707 u44 44),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4064⟩⟩,⟨⟨⟨Z178,(R Z4712 u112 112),Z178,Z178⟩,⟨(R u90 Z1321 90),(R (R Z5787 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6707,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨Z470,Z4991,Z470,Z470⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6987 u44 44) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z6223 u82 82),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u24 Z2866 24),(R Z7246 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3811⟩,⟨⟨Z961,(R (R Z5470 u36 36) u100 100),Z961,Z961⟩,⟨Z2176,Z6560,Z2176,Z2176⟩,⟨Z3073,Z7766,Z3073,Z3073⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4332 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R (R Z5671 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2229,(R Z6611 u44 44),Z2229,Z2229⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4793 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5859 u112 112),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2526 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z519 15),(R Z5073 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z7067,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2050,(R Z6274 u44 44),Z2050,Z2050⟩,⟨Z2912,(R (R Z7288 u82 82) u110 110),Z2912,Z2912⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4513 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5735,Z1167,Z1167⟩,⟨Z2303,Z6643,Z2303,Z2303⟩,Z3196⟩,⟨⟨(R u79 Z344 79),(R (R Z4863 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,Z5966,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6842,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3376⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5135,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1789 u36 36),(R Z6155 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2787 102),(R Z7153 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3704⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2110,Z6348,Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R (R Z7388 u44 44) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1202 24),(R (R Z5774 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2358,(R Z6683 u44 44),Z2358,Z2358⟩,(R Z3228 u110 110)⟩,⟨⟨(R u1 Z415 1),(R Z4939 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1538 90),Z6024,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2594,(R Z6894 u70 70),Z2594,Z2594⟩,Z3463⟩,⟨⟨(R u15 Z622 15),(R Z5168 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1899 102),(R Z6203 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R Z7191 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩,⟨⟨(R Z810 u112 112),(R Z5409 u22 22),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R Z7719 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4728,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5824 u112 112),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6713 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z483 u26 26),(R Z5008 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6076 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2656 20),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3589⟩,⟨⟨Z686,(R (R (R Z5317 u22 22) u36 36) u100 100),Z686,Z686⟩,⟨Z1989,(R Z6231 u82 82),Z1989,Z1989⟩,⟨(R u24 Z2875 24),(R (R Z7253 u82 82) u110 110),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3823⟩,⟨⟨(R Z967 u84 84),Z5601,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2183 u110 110),Z6568,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7833 u44 44) u110 110),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,(R Z5704 u112 112),Z1071,Z1071⟩,⟨Z2240,Z6619,Z2240,Z2240⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z305 15),(R Z4797 u22 22),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1452,Z5872,Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6763 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z545 79),(R Z5081 u22 22),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1736 u36 36),Z6127,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),Z7120,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨(R u79 Z742 79),(R Z5361 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2054 u38 38),Z6284,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7292 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4564 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),(R Z5749 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6652,Z2338,Z2338⟩,Z3200⟩,⟨⟨Z366,(R (R Z4867 u36 36) u100 100),Z366,Z366⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6860,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3415⟩,⟨⟨(R u92 Z601 92),(R Z5144 u112 112),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R Z1812 u100 100),Z6163,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2793 102),(R Z7164 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3719⟩,⟨⟨(R u15 Z761 15),(R (R Z5393 u22 22) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2116,Z6424,Z2116,Z2116⟩,⟨(R u90 Z2998 90),(R Z7439 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4678 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1262 90),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,(R Z6691 u110 110),Z2367,Z2367⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z446 65),(R Z4945 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1542,(R Z6032 u70 70),Z1542,Z1542⟩,⟨(R u49 Z2610 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),Z5177,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1953 102),(R Z6211 u82 82),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2841 127),(R Z7217 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5415 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2155,Z6544,Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z7727 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4747 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1364 u28 28),(R Z5834 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2476 u44 44),(R (R Z6726 u44 44) u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3260 127)⟩,⟨⟨Z492,(R (R (R Z5017 u36 36) u100 100) u112 112),Z492,Z492⟩,⟨(R u92 Z1644 92),(R (R Z6084 u44 44) u70 70),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2684,(R Z7043 u82 82),Z2684,Z2684⟩,Z3613⟩,⟨⟨Z691,(R Z5325 u22 22),Z691,Z691⟩,⟨Z2015,Z6244,Z2015,Z2015⟩,⟨Z2888,(R Z7262 u82 82),Z2888,Z2888⟩,Z3847⟩,⟨⟨(R u20 Z974 20),(R (R Z5611 u36 36) u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2187 u110 110),(R Z6584 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3107 92),(R (R Z7843 u44 44) u110 110),(R u92 Z3107 92),(R u92 Z3107 92)⟩,(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4300 u22 22) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z983 20) 24),Z5655,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z2210 u44 44),Z6595,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u65 Z232 65),(R Z4784 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z6744 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u90 Z502 90),Z5041,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6095 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7050 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3619⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5345 u22 22),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2027,Z6262,Z2027,Z2027⟩,⟨Z2902,(R Z7277 u82 82),Z2902,Z2902⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5713 u36 36) u100 100) u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6628,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z320 15),(R Z4809 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1482,Z5947,Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6776,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3318⟩,⟨⟨Z562,(R Z5086 u22 22),Z562,Z562⟩,⟨(R Z1762 u100 100),Z6139,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2774 u38 38),Z7125,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3689⟩,⟨⟨(R u79 Z747 79),(R (R Z5369 u22 22) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6292,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2953 113),(R Z7357 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4580 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R (R Z5765 u36 36) u100 100),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R Z2345 u110 110),Z6664,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3214⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4910,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1529,(R Z6012 u44 44),Z1529,Z1529⟩,⟨(R u113 Z2568 113),Z6873,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3433⟩,⟨⟨(R u92 Z608 92),(R (R Z5152 u36 36) u100 100),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1871,(R Z6176 u82 82),Z1871,Z1871⟩,⟨(R u102 Z2798 102),(R Z7178 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3737⟩,⟨⟨(R u15 Z768 15),(R (R Z5399 u22 22) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2134,Z6503,Z2134,Z2134⟩,⟨(R u90 Z3007 90),Z7691,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4052⟩⟩,⟨⟨⟨Z146,Z4704,Z146,Z146⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2401,(R Z6700 u110 110),Z2401,Z2401⟩,(R u127 Z3249 127)⟩,⟨⟨Z455,(R Z4951 u22 22),Z455,Z455⟩,⟨Z1550,(R Z6043 u70 70),Z1550,Z1550⟩,⟨(R u113 Z2632 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨(R u79 Z659 79),Z5186,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z6219 u82 82) u110 110),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2852 127),(R (R Z7243 u44 44) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩,⟨⟨Z917,(R Z5460 u112 112),Z917,Z917⟩,⟨Z2170,(R Z6555 u110 110),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R Z7760 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4308 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2218,Z6604,Z2218,Z2218⟩,Z3124⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1426 92),(R Z5853 u112 112),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2520 49),(R Z6753 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z507,(R Z5051 u112 112),Z507,Z507⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6104 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7061,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z5350 u22 22),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z2038,Z6268,Z2038,Z2038⟩,⟨(R Z2909 u88 88),(R (R Z7284 u44 44) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4496,Z35,Z35⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5728 u112 112),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6636 u44 44),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3193⟩,⟨⟨(R u79 Z335 79),(R Z4855 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1494,(R Z5962 u82 82),Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6834 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3326⟩,⟨⟨(R Z586 u28 28),(R (R Z5117 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1786 u36 36),Z6147,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7134,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2105,(R Z6336 u110 110),Z2105,Z2105⟩,⟨Z2961,(R Z7378 u44 44),Z2961,Z2961⟩,(R Z3988 u22 22)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4628,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1199 20) 24),(R (R Z5771 u36 36) u100 100),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2352,(R (R Z6676 u44 44) u110 110),Z2352,Z2352⟩,Z3225⟩,⟨⟨(R Z404 u88 88),Z4919,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1533 90),Z6019,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2573 113),Z6881,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩,⟨⟨Z613,(R (R Z5156 u36 36) u100 100),Z613,Z613⟩,⟨(R Z1894 u38 38),(R Z6196 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7184 u82 82) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨(R u79 Z789 79),(R (R Z5404 u22 22) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2142,Z6523,Z2142,Z2142⟩,⟨Z3012,(R Z7708 u110 110),Z3012,Z3012⟩,Z4072⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4716 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1324 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6708,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨Z472,(R (R Z4992 u36 36) u100 100),Z472,Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6989 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨Z677,(R Z5314 u22 22),Z677,Z677⟩,⟨Z1977,(R Z6224 u82 82),Z1977,Z1977⟩,⟨Z2871,(R Z7247 u82 82),Z2871,Z2871⟩,Z3813⟩,⟨⟨(R Z964 u84 84),(R (R Z5472 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2177,Z6563,Z2177,Z2177⟩,⟨Z3082,Z7767,Z3082,Z3082⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,(R Z5683 u112 112),Z1057,Z1057⟩,⟨Z2236,(R Z6612 u44 44),Z2236,Z2236⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4794 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u92 Z1439 92),(R Z5863 u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2527 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z525 15),(R Z5075 u22 22),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6119,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z7071,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3642⟩,⟨⟨(R u15 Z734 15),(R Z5356 u22 22),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6276 u44 44),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4514 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,Z5737,Z1168,Z1168⟩,⟨Z2312,Z6644,Z2312,Z2312⟩,Z3197⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,Z5968,Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z6844 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3378⟩,⟨⟨Z593,(R (R Z5138 u36 36) u100 100),Z593,Z593⟩,⟨Z1791,(R Z6156 u110 110),Z1791,Z1791⟩,⟨(R u102 Z2789 102),(R Z7154 u110 110),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3706⟩,⟨⟨Z758,(R (R (R Z5379 u22 22) u36 36) u100 100),Z758,Z758⟩,⟨Z2112,Z6416,Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R Z7389 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1235,Z1235⟩,⟨Z2360,(R Z6684 u44 44),Z2360,Z2360⟩,(R Z3229 u110 110)⟩,⟨⟨(R u1 Z423 1),(R Z4940 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1539 90),Z6027,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2596 49),(R (R Z6896 u44 44) u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3465⟩,⟨⟨(R u15 Z634 15),Z5173,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R Z6204 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z7194 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5412 u22 22) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,Z6539,Z2146,Z2146⟩,⟨(R u63 Z3036 63),(R (R Z7723 u44 44) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4112⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4732,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u90 Z1333 90),(R Z5828 u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2468,(R (R Z6714 u70 70) u82 82),Z2468,Z2468⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z5014 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2665 20),(R (R Z7028 u44 44) u70 70),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3591⟩,⟨⟨Z688,(R Z5320 u22 22),Z688,Z688⟩,⟨Z1990,(R Z6232 u82 82),Z1990,Z1990⟩,⟨(R u24 Z2878 24),(R Z7254 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3829⟩,⟨⟨Z969,Z5602,Z969,Z969⟩,⟨(R Z2184 u110 110),Z6571,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7834 u44 44),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4262 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4432 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,Z5706,Z1072,Z1072⟩,⟨Z2241,Z6620,Z2241,Z2241⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z308 15),(R Z4798 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,Z5874,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6768,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z550 79),(R Z5082 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1737 u38 38),Z6128,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),Z7121,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨(R u79 Z743 79),(R Z5362 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z2059 102),Z6286,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2940 113),(R Z7348 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4568 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),Z5751,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z6656 u44 44),Z2339,Z2339⟩,Z3201⟩,⟨⟨(R u24 Z369 24),Z4884,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1510,Z5999,Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z6864 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3417⟩,⟨⟨Z602,Z5145,Z602,Z602⟩,⟨(R Z1813 u100 100),Z6164,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2794,(R Z7166 u44 44),Z2794,Z2794⟩,Z3722⟩,⟨⟨(R u15 Z762 15),(R Z5394 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2121,(R Z6432 u44 44),Z2121,Z2121⟩,⟨(R u90 Z3001 90),(R Z7485 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4680 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1265 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2369 u38 38),(R Z6692 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z447 65),(R Z4946 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1543 90),(R (R Z6035 u70 70) u82 82),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2621 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R u79 Z648 79),Z5178,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1956 102),(R Z6212 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2846 127),(R Z7220 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5416 u22 22),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2156,Z6547,Z2156,Z2156⟩,⟨(R u127 Z3050 127),Z7731,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4752 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1366 u28 28),Z5838,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2477 u44 44),(R (R Z6727 u70 70) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u90 Z495 90),(R (R Z5018 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1645 92),(R (R Z6087 u70 70) u110 110),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2694 u100 100),(R Z7046 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3614⟩,⟨⟨Z693,(R Z5326 u22 22),Z693,Z693⟩,⟨Z2019,Z6250,Z2019,Z2019⟩,⟨Z2891,(R (R Z7267 u44 44) u82 82),Z2891,Z2891⟩,Z3848⟩,⟨⟨(R u24 (R u20 Z976 20) 24),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R Z2188 u110 110),(R Z6587 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u92 Z3110 92),(R (R Z7845 u44 44) u110 110),(R u92 Z3110 92),(R u92 Z3110 92)⟩,(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4302 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z986 20),Z5656,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2212 u44 44),Z6596,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u92 Z3116 92)⟩,⟨⟨(R u65 Z233 65),(R Z4786 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5847 u112 112),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2514 49),Z6747,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z503,(R Z5047 u112 112),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6099 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7052 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3620⟩,⟨⟨(R Z720 u110 110),(R Z5346 u22 22),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2028,Z6263,Z2028,Z2028⟩,⟨Z2906,(R (R Z7278 u44 44) u82 82),Z2906,Z2906⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4468,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5714 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6631,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4828 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,(R Z5955 u70 70),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6777,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3320⟩,⟨⟨Z565,(R Z5087 u22 22),Z565,Z565⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z7126,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3690⟩,⟨⟨(R u79 Z748 79),(R Z5370 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2083,Z6312,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z7359,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3962⟩⟩,⟨⟨⟨Z88,(R (R Z4584 u36 36) u100 100),Z88,Z88⟩,⟨(R u24 Z1190 24),(R (R Z5766 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2347,Z6667,Z2347,Z2347⟩,Z3218⟩,⟨⟨(R Z401 u70 70),(R (R Z4911 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1530,(R Z6015 u110 110),Z1530,Z1530⟩,⟨(R u113 Z2569 113),(R Z6875 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3434⟩,⟨⟨Z609,(R (R (R Z5153 u36 36) u100 100) u112 112),Z609,Z609⟩,⟨Z1885,(R Z6184 u82 82),Z1885,Z1885⟩,⟨(R u102 Z2799 102),(R Z7180 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3741⟩,⟨⟨(R u79 Z785 79),(R Z5400 u22 22),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2135,Z6512,Z2135,Z2135⟩,⟨(R u90 Z3009 90),(R Z7692 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4058 u22 22)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4708,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6703,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6051 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6929 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨(R u79 Z660 79),(R Z5187 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R Z6220 u82 82) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2855,(R (R Z7244 u82 82) u110 110),Z2855,Z2855⟩,Z3794⟩,⟨⟨(R u20 Z922 20),(R (R Z5465 u36 36) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2171,(R Z6556 u110 110),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R Z7762 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R (R Z5669 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2223,Z6607,Z2223,Z2223⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z269 u38 38),(R Z4791 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5856,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2524 49),(R Z6754 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z512,(R Z5053 u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z7062,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3637⟩,⟨⟨(R u15 Z727 15),(R Z5351 u22 22),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2039,Z6270,Z2039,Z2039⟩,⟨(R Z2910 u88 88),(R (R Z7286 u44 44) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4504,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5731,Z1129,Z1129⟩,⟨Z2295,(R Z6639 u110 110),Z2295,Z2295⟩,Z3194⟩,⟨⟨(R u79 Z340 79),(R (R Z4860 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,(R Z5963 u82 82),Z1495,Z1495⟩,⟨Z2541,(R Z6835 u110 110),Z2541,Z2541⟩,Z3327⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5128 u36 36) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1787 u36 36),Z6148,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,Z7136,Z2781,Z2781⟩,Z3701⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5375 u22 22) u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2107,Z6340,Z2107,Z2107⟩,⟨Z2965,Z7380,Z2965,Z2965⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4634 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1200 20) 24),(R (R Z5772 u36 36) u100 100),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2354,(R Z6679 u44 44),Z2354,Z2354⟩,(R Z3226 u110 110)⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4920,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1535,Z6020,Z1535,Z1535⟩,⟨(R u113 Z2575 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨Z618,Z5166,Z618,Z618⟩,⟨(R Z1896 u38 38),(R Z6199 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R Z7185 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3749⟩,⟨⟨(R u79 Z790 79),(R Z5406 u22 22),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2143,Z6524,Z2143,Z2143⟩,⟨Z3018,(R Z7714 u110 110),Z3018,Z3018⟩,Z4076⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4720 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5818,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6711,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z480 u26 26),Z5000,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6071 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,(R (R Z7017 u44 44) u70 70),Z2645,Z2645⟩,Z3578⟩,⟨⟨Z678,(R Z5315 u22 22),Z678,Z678⟩,⟨Z1978,(R Z6227 u82 82),Z1978,Z1978⟩,⟨(R u24 Z2872 24),(R Z7251 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3814⟩,⟨⟨(R Z965 u84 84),(R Z5503 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2178,Z6564,Z2178,Z2178⟩,⟨(R (R Z3094 u28 28) u44 44),Z7768,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R Z5694 u112 112),Z1058,Z1058⟩,⟨Z2237,(R Z6615 u110 110),Z2237,Z2237⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4795 u22 22) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u92 (R Z1445 u84 84) 92),(R Z5865 u112 112),(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R u113 Z2528 113),(R Z6761 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z531 15),(R Z5077 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6120,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z7118,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3645⟩,⟨⟨(R u15 Z735 15),(R (R Z5359 u22 22) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6278 u110 110),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7290 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4515 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1176 u88 88),(R Z5739 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6647,Z2318,Z2318⟩,Z3198⟩,⟨⟨Z353,(R (R Z4865 u36 36) u100 100),Z353,Z353⟩,⟨Z1500,Z5991,Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6845,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3380⟩,⟨⟨(R u92 Z599 92),Z5140,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1808,Z6159,Z1808,Z1808⟩,⟨(R u102 Z2791 102),(R Z7158 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5380 u22 22) u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2113,Z6420,Z2113,Z2113⟩,⟨(R u90 Z2995 90),(R Z7392 u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4660 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1259 u26 26),(R (R Z5776 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,(R Z6687 u44 44),Z2361,Z2361⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z426 1),(R Z4941 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1540,Z6028,Z1540,Z1540⟩,⟨(R u49 Z2597 49),(R Z6898 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R u79 Z645 79),(R Z5174 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R Z6207 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z7199 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5413 u22 22) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2153,Z6540,Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R Z7724 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4735 u22 22),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5832 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2470,(R Z6720 u70 70),Z2470,Z2470⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z485 u26 26),(R (R Z5015 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1606,(R Z6080 u70 70),Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R (R Z7031 u70 70) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3595⟩,⟨⟨Z689,(R (R Z5323 u22 22) u112 112),Z689,Z689⟩,⟨Z2004,Z6234,Z2004,Z2004⟩,⟨Z2880,(R Z7255 u82 82),Z2880,Z2880⟩,Z3830⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R Z5604 u112 112),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z2185 u110 110),Z6572,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u92 Z3101 92),(R Z7836 u44 44),(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R Z4264 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4440,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,(R (R Z5709 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2271,Z6623,Z2271,Z2271⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z309 15),Z4802,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1471,Z5882,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6772,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z551 79),(R Z5083 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1755 102),Z6131,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2744 113),Z7122,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3666⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z2060 102),Z6288,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2943 113),Z7350,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4572 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R (R Z5762 u36 36) u100 100),Z1181,Z1181⟩,⟨(R Z2342 u110 110),(R Z6659 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3203⟩,⟨⟨(R u24 Z372 24),(R Z4898 u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1516,Z6000,Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6866,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩,⟨⟨(R u92 Z605 92),(R (R Z5149 u36 36) u100 100),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1814 u100 100),Z6168,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2795 102),(R Z7167 u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3724⟩,⟨⟨(R u15 Z764 15),(R Z5395 u22 22),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2130,Z6440,Z2130,Z2130⟩,⟨Z3003,(R Z7583 u44 44),Z3003,Z3003⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1268 90),(R (R Z5781 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2370 u38 38),(R Z6695 u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4948 u22 22) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1544 90),(R (R Z6036 u70 70) u82 82),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2622 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u79 Z656 79),(R Z5179 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1962 102),(R (R Z6214 u44 44) u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2847 127),(R (R Z7222 u44 44) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5417 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2164,Z6548,Z2164,Z2164⟩,⟨(R u127 Z3056 127),(R Z7754 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4758 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1369 92),(R Z5839 u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2478,(R Z6728 u70 70),Z2478,Z2478⟩,(R u127 Z3262 127)⟩,⟨⟨(R u90 Z497 90),(R (R Z5019 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1656 u88 88),(R (R Z6088 u70 70) u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2695 u84 84),(R Z7047 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3615⟩,⟨⟨Z694,(R Z5340 u22 22),Z694,Z694⟩,⟨Z2022,Z6254,Z2022,Z2022⟩,⟨Z2896,(R Z7269 u82 82),Z2896,Z2896⟩,Z3849⟩,⟨⟨(R u24 (R u20 Z977 20) 24),(R (R Z5614 u36 36) u100 100),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z2189,(R Z6588 u110 110),Z2189,Z2189⟩,⟨Z3111,(R Z7847 u44 44),Z3111,Z3111⟩,(R Z4292 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4304 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z5659 u112 112),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R Z2214 u44 44),Z6600,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u92 Z3117 92)⟩,⟨⟨(R u65 Z237 65),(R Z4787 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5849 u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2515 49),(R Z6748 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u90 Z504 90),Z5049,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6100 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z7057,Z2700,Z2700⟩,Z3632⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5348 u22 22) u112 112),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z2029,Z6264,Z2029,Z2029⟩,⟨(R Z2907 u88 88),(R (R Z7279 u82 82) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4476 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5715 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2291 u112 112),Z6632,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3175⟩,⟨⟨(R u79 Z331 79),(R (R Z4849 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1491,Z5959,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6785,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3323⟩,⟨⟨Z567,Z5099,Z567,Z567⟩,⟨Z1782,Z6143,Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7132 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3691⟩,⟨⟨(R u79 Z750 79),(R Z5371 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,Z6323,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z7361,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4588 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1191 24),(R (R Z5769 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2349,Z6672,Z2349,Z2349⟩,Z3221⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4916,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u90 Z1531 90),(R Z6016 u110 110),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2570 113),(R Z6878 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3437⟩,⟨⟨(R u92 Z610 92),(R (R Z5154 u36 36) u100 100),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1892 u38 38),(R Z6192 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2801,(R Z7181 u82 82),Z2801,Z2801⟩,Z3742⟩,⟨⟨(R u79 Z786 79),(R Z5401 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2136,(R Z6516 u44 44),Z2136,Z2136⟩,⟨(R u90 Z3010 90),(R Z7693 u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4060 u22 22)⟩⟩,⟨⟨⟨Z172,(R Z4710 u112 112),Z172,Z172⟩,⟨(R u90 Z1320 90),(R (R Z5786 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6704,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨Z460,(R (R Z4981 u36 36) u100 100),Z460,Z460⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6059 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6985 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨Z669,(R Z5189 u112 112),Z669,Z669⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6222 u82 82),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2859,(R Z7245 u82 82),Z2859,Z2859⟩,Z3810⟩,⟨⟨Z960,(R (R (R Z5469 u36 36) u100 100) u112 112),Z960,Z960⟩,⟨Z2172,Z6559,Z2172,Z2172⟩,⟨Z3071,(R Z7763 u110 110),Z3071,Z3071⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4330 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,(R (R Z5670 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2224,Z6608,Z2224,Z2224⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4792 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5858 u112 112),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2525 113),(R Z6757 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z518 15),Z5056,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6108,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),(R Z7063 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3639⟩,⟨⟨(R u15 Z730 15),(R Z5352 u22 22),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2040,Z6272,Z2040,Z2040⟩,⟨(R Z2911 u88 88),(R (R Z7287 u82 82) u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1130 24),(R Z5734 u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2300,(R Z6640 u110 110),Z2300,Z2300⟩,Z3195⟩,⟨⟨(R u79 Z343 79),(R (R Z4862 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1496,(R Z5964 u82 82),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6836,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3372⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5134 u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1788 u36 36),(R Z6152 u44 44),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2782 102),(R Z7147 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3703⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,Z6344,Z2108,Z2108⟩,⟨Z2977,Z7387,Z2977,Z2977⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4638,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),(R (R Z5773 u36 36) u100 100),(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2355,(R Z6680 u44 44),Z2355,Z2355⟩,(R Z3227 u110 110)⟩,⟨⟨(R u1 Z414 1),(R Z4937 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1537 90),Z6023,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R Z2593 u82 82),(R Z6890 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3460⟩,⟨⟨(R u15 Z621 15),Z5167,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,(R Z6200 u82 82),Z1897,Z1897⟩,⟨(R u63 Z2824 63),(R Z7186 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩,⟨⟨(R u79 Z792 79),(R (R Z5408 u22 22) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2144,Z6528,Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z7718 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4084 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4724,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5819 u112 112),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6712,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨Z481,(R (R Z5002 u36 36) u100 100),Z481,Z481⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6075 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R (R Z7018 u70 70) u110 110),Z2647,Z2647⟩,Z3579⟩,⟨⟨Z684,(R Z5316 u22 22),Z684,Z684⟩,⟨Z1983,(R Z6228 u82 82),Z1983,Z1983⟩,⟨(R u24 Z2874 24),(R (R Z7252 u44 44) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3817⟩,⟨⟨(R Z966 u84 84),Z5507,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2182,Z6567,Z2182,Z2182⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7824 u44 44),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4348,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5702 u112 112),Z1064,Z1064⟩,⟨Z2238,(R Z6616 u110 110),Z2238,Z2238⟩,(R u127 Z3152 127)⟩,⟨⟨Z300,(R Z4796 u22 22),Z300,Z300⟩,⟨Z1447,(R Z5870 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6762 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6125,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z7119,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),(R Z5360 u22 22),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6280 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),(R Z7291 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4516 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),(R Z5747 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6648,Z2319,Z2319⟩,Z3199⟩,⟨⟨(R u24 Z365 24),(R (R Z4866 u36 36) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1503,Z5992,Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6847,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3412⟩,⟨⟨Z600,Z5141,Z600,Z600⟩,⟨Z1809,Z6160,Z1809,Z1809⟩,⟨Z2792,(R (R Z7163 u44 44) u110 110),Z2792,Z2792⟩,Z3718⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2115,Z6423,Z2115,Z2115⟩,⟨Z2997,Z7395,Z2997,Z2997⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),(R (R Z5778 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R Z6688 u44 44),Z2364,Z2364⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1541,(R Z6031 u70 70),Z1541,Z1541⟩,⟨(R u49 Z2598 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),Z5175,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1951 102),(R Z6208 u82 82),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2840 127),(R Z7200 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5414 u22 22) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2154,Z6543,Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R Z7726 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4120⟩⟩,⟨⟨⟨Z194,(R (R Z4741 u36 36) u100 100),Z194,Z194⟩,⟨Z1341,(R Z5833 u112 112),Z1341,Z1341⟩,⟨(R Z2475 u44 44),(R Z6721 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u90 Z491 90),(R (R Z5016 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1629 u28 28),(R (R Z6083 u44 44) u70 70),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2678,(R Z7042 u82 82),Z2678,Z2678⟩,Z3596⟩,⟨⟨Z690,(R Z5324 u22 22),Z690,Z690⟩,⟨Z2009,Z6242,Z2009,Z2009⟩,⟨Z2886,(R Z7256 u82 82),Z2886,Z2886⟩,Z3842⟩,⟨⟨(R u20 Z973 20),Z5607,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2186,Z6580,Z2186,Z2186⟩,⟨(R u92 Z3106 92),Z7841,(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4270 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4448,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R (R Z5710 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2272,Z6624,Z2272,Z2272⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z4803 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1478,Z5942,Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R Z6774 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R Z5084 u22 22) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1756 102),Z6132,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2745 113),(R Z7123 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩,⟨⟨(R u79 Z745 79),(R Z5366 u22 22),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2066,Z6290,Z2066,Z2066⟩,⟨(R u113 Z2946 113),Z7352,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R (R Z5763 u36 36) u100 100),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R Z2343 u110 110),(R Z6660 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3208⟩,⟨⟨Z386,(R Z4905 u22 22),Z386,Z386⟩,⟨(R u90 Z1527 90),Z6003,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2550 49),(R Z6870 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3420⟩,⟨⟨Z606,(R (R Z5150 u36 36) u100 100),Z606,Z606⟩,⟨(R Z1815 u100 100),(R Z6170 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2796 102),Z7171,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3733⟩,⟨⟨(R u15 Z765 15),(R Z5396 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,Z6448,Z2131,Z2131⟩,⟨(R u90 Z3004 90),(R Z7624 u44 44),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1287,(R (R Z5782 u36 36) u100 100),Z1287,Z1287⟩,⟨(R Z2372 u38 38),(R Z6696 u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z450 65),(R Z4949 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1545 90),(R Z6038 u70 70),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2623 113),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),Z5182,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6215 u44 44) u82 82),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u127 Z2849 127),(R Z7224 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5454 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2165,(R Z6551 u44 44),Z2165,Z2165⟩,⟨(R u127 Z3057 127),Z7756,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4761,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1375 92),Z5842,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2479 u44 44),(R Z6731 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3263 127)⟩,⟨⟨Z498,(R (R Z5020 u36 36) u100 100),Z498,Z498⟩,⟨Z1659,(R Z6091 u70 70),Z1659,Z1659⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7048 u44 44) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3616⟩,⟨⟨Z695,(R (R (R Z5342 u22 22) u36 36) u100 100),Z695,Z695⟩,⟨Z2024,Z6256,Z2024,Z2024⟩,⟨Z2897,(R (R Z7273 u44 44) u82 82),Z2897,Z2897⟩,Z3854⟩,⟨⟨(R u20 Z980 20),(R (R Z5616 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2203,Z6591,Z2203,Z2203⟩,(R u92 Z3112 92),(R Z4296 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21383 ok21383)
