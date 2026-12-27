import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 64327135043605) (lf 1099000915631702052) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 13288128580) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9739988966106397196292) (lf 1080953530431176720) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 9297978751853001097240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398294557) (lf 6567671468958578475016) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 1099008059235991620) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170764) (lf 981891932693938220) (lf 87970662170764) (lf 87970662170764)) (node (lf 16845856923) (lf 7084369473998944649260) (lf 16845856923) (lf 16845856923)) (node (lf 7449927751) (lf 1098955282677530636) (lf 7449927751) (lf 7449927751)) (lf 17248952513)) (node (node (lf 10268876937) (lf 1080969474624847936) (lf 10268876937) (lf 10268876937)) (node (lf 15772278987) (lf 8855401031261475225664) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 1062939679261229092) (lf 16980484325) (lf 16980484325)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3342709) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7896044212248988041232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1540295949585891398) (lf 93462716678186) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9298276040563618513108) (lf 14764703824) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11476770955) (lf 878307490654584856) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9150548914451132366872) (lf 16308953267) (lf 16308953267)) (node (lf 193522637176864) (lf 7453232278088559411208) (lf 193522637176864) (lf 193522637176864)) (node (lf 16980599021) (lf 9003056058540317540434) (lf 16980599021) (lf 16980599021))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 8855392013067104190508) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 108861583835156) (lf 8121098345) (lf 8121098345)) (lf 3326221)) (node (node (lf 85837127537679366701088780) (lf 963886874261880899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15839494284) (lf 9150666041026793046100) (lf 15839494284) (lf 15839494284)) (node (lf 16040943823) (lf 120957419880486) (lf 16040943823) (lf 16040943823)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 9150539902853831098384) (lf 58827831894059) (lf 58827831894059)) (node (lf 2040021) (lf 14966997074) (lf 2040021) (lf 2040021)) (node (lf 16577781943) (lf 990889780730855474) (lf 16577781943) (lf 16577781943))) (node (node (lf 11610988683) (lf 95668450738204) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 1116987273641295900) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 74771354550280) (lf 1990887) (lf 1990887)) (lf 974959)) (node (node (lf 10268876933) (lf 864791194952532022) (lf 10268876933) (lf 10268876933)) (node (lf 1630403) (lf 8043735274921919152174) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 8117513229723985657876) (lf 8255266891) (lf 8255266891)) (lf 3473693)) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 7583965263) (lf 122604673859592) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 11408965674) (lf 132507192107241) (lf 132507192107241)) (lf 3490127))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439131) (lf 134155384815672) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018101) (lf 1099008059235991608) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222795) (lf 136352529055772) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 981897974504865820) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 765688906225369100) (lf 7315693637) (lf 7315693637)) (lf 2105473)) (node (node (lf 14429642899) (lf 963872585778118714) (lf 14429642899) (lf 14429642899)) (node (lf 15503843527) (lf 9150539923744552026166) (lf 15503843527) (lf 15503843527)) (node (lf 62129722662957) (lf 115459727441956) (lf 62129722662957) (lf 62129722662957)) (lf 3309867)) (node (node (lf 4362346513) (lf 783705503086903312) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 122605479165972) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 11945934898) (lf 16846332147) (lf 16846332147)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 7600842263873569800208) (lf 15369281669) (lf 15369281669)) (node (lf 14832804051) (lf 1004400584578973734) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028083) (lf 14764703812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268778629) (lf 1134996725959720976) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971407) (lf 7600923333064909127704) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389369885) (lf 81372987424776) (lf 8389369885) (lf 8389369885)) (node (lf 9298289549712696230074) (lf 9002956972751445442630) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 1543675923) (lf 1543675923)) (node (lf 12953542829) (lf 9297978762848117375020) (lf 12953542829) (lf 12953542829)) (node (lf 15638257831) (lf 738671707312914452) (lf 15638257831) (lf 15638257831)) (lf 3219847)) (node (node (lf 3959660571) (lf 1135014321366990912) (lf 3959660571) (lf 3959660571)) (node (lf 15772246155) (lf 9298239982621621616704) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 9002956954059747770404) (lf 1957999) (lf 1957999)) (lf 3473723))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3825524745) (lf 7822284257551779889168) (lf 3825524745) (lf 3825524745)) (node (lf 14430134471) (lf 11945893938) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 120960372670546) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 963859940656201752) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 9150666008041444212760) (lf 133602945163411) (lf 133602945163411)) (node (lf 876645) (lf 765686707202113544) (lf 876645) (lf 876645)) (lf 17249050869)) (node (node (lf 1220629) (lf 954870335063883822) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 8855419034664868462636) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 120956211920916) (lf 16712016103) (lf 16712016103)) (lf 3522833)) (node (node (lf 270359) (lf 1080980469741125716) (lf 270359) (lf 270359)) (node (lf 44535523106831) (lf 9298239996915272777818) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 801731996895559718) (lf 16040714415) (lf 16040714415)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 94568939282476) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 9298122862643030704144) (lf 129204361732267) (lf 129204361732267)) (node (lf 136353804877976) (lf 15571083368) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528440393785) (lf 891810588123512882) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 774698310208405636) (lf 102265520603164) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633159703) (lf 1080959575597105180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925315) (lf 945830694042075144) (lf 1925315) (lf 1925315)) (lf 2105583)) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 1459212463387459588) (lf 8855401021365870575662) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726091) (lf 6567788577942053109796) (lf 15906726091) (lf 15906726091)) (lf 3408159)) (node (node (lf 1826967) (lf 1135043456478969976) (lf 1826967) (lf 1826967)) (node (lf 1513271052884099088) (lf 1004384090159480844) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507124990184) (lf 11409162282) (lf 132507124990184) (lf 132507124990184)) (lf 3293521))) (node (node (node (lf 10134560903) (lf 837759150552727568) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 138003407855819) (lf 1004418178912763974) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 111056043720772) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 819749701120606252) (lf 13892968591) (lf 13892968591)) (node (lf 4362543129) (lf 1117009263874179100) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 9395896332) (lf 6778560549) (lf 6778560549)) (lf 8658067521)) (node (node (lf 7896026202252887867526) (lf 1080971125435793466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1908935) (lf 9150449853951027707962) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314407980) (lf 134151425392676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359023)) (node (node (lf 12953329817) (lf 963849490866077712) (lf 12953329817) (lf 12953329817)) (node (lf 8929206032956583854226) (lf 1004393987374891044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 127555295051826) (lf 16577880243) (lf 16577880243)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 9150368766067990708240) (lf 56628540137479) (lf 56628540137479)) (node (lf 121510330785941) (lf 1004413778718703654) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662549) (lf 13288210502) (lf 16443662549) (lf 16443662549))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 9298023787849274884120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980353243) (lf 90169080578056) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 8117513259410799607882) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3422740499) (lf 1135014320024813612) (lf 3422740499) (lf 3422740499)) (node (lf 16980074669) (lf 7896071249239915102252) (lf 16980074669) (lf 16980074669)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927)) (lf 3293443)) (node (node (lf 14698111123) (lf 981897979403911246) (lf 14698111123) (lf 14698111123)) (node (lf 14832722061) (lf 9298113889528636407886) (lf 14832722061) (lf 14832722061)) (node (lf 7449927759) (lf 93469628776486) (lf 7449927759) (lf 7449927759)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 7046897701) (lf 9150449830861283524624) (lf 7046897701) (lf 7046897701)) (node (lf 14430036119) (lf 1564728) (lf 14430036119) (lf 14430036119)) (node (lf 7986798647) (lf 127558113624156) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 1080971123154092056) (lf 1155085) (lf 1155085)) (node (lf 2007219) (lf 819749693805658140) (lf 2007219) (lf 2007219)) (node (lf 942187) (lf 108860778528776) (lf 942187) (lf 942187)) (lf 16980549853)) (node (node (lf 10182728842672787832836) (lf 1080959579020197934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705568800) (lf 9298276000423524368428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081641) (lf 81368424316948) (lf 16712081641) (lf 16712081641)) (lf 3326229)) (node (node (lf 188431) (lf 1135023667417153620) (lf 188431) (lf 188431)) (node (lf 12322920480632667160590) (lf 1826879) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856946257) (lf 8707664934791293583398) (lf 62129856946257) (lf 62129856946257)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 116561319460899) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 774702701744455704) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 67626072694859) (lf 122607492333618) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 945853783786258482) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301739535) (lf 113260637044764) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 927847081589604380) (lf 135801968320663) (lf 135801968320663)) (node (lf 1597603) (lf 9003001974662858768392) (lf 1597603) (lf 1597603)) (lf 2056431)) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 93469494558756) (lf 16846250187) (lf 16846250187)) (lf 3178789)) (node (node (lf 1318945) (lf 6715299469142098378768) (lf 1318945) (lf 1318945)) (node (lf 63228026200147) (lf 122604942295052) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 129753781469226) (lf 1990771) (lf 1990771)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 7822203197156533583896) (lf 11611185293) (lf 11611185293)) (node (lf 9224371956933029675162) (lf 122609640030288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 115454224498756) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035172900632860393480) (lf 864785697394393132) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 1117012562409111580) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413)) (lf 1056881)) (node (node (lf 10330320810210796666888) (lf 927847087293972544) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15570878600) (lf 8855365002464456196160) (lf 15570878600) (lf 15570878600)) (node (lf 16175177963) (lf 8117369123332002562084) (lf 16175177963) (lf 16175177963)) (lf 3522863)) (node (node (lf 303139) (lf 6420241635954756255760) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 14966620196) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 13288128568) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 9297978747454954586128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 134705007206549) (lf 1044957720237375526) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114389) (lf 13556645962) (lf 16712114389) (lf 16712114389))) (node (node (lf 2885902347) (lf 878301993096364056) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 8043735262827291246616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 8707601867903835865096) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227553884) (lf 1062964968028782672) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013707411) (lf 878304193596047406) (lf 12013707411) (lf 12013707411)) (node (lf 2072749) (lf 7822347323339725979692) (lf 2072749) (lf 2072749)) (node (lf 7584161895) (lf 93468420816916) (lf 7584161895) (lf 7584161895)) (lf 3326217)) (node (node (lf 15944730714125) (lf 1117005970372755534) (lf 15944730714125) (lf 15944730714125)) (node (lf 14765605004) (lf 9298122900026426048596) (lf 14765605004) (lf 14765605004)) (node (lf 16175194347) (lf 11140628518) (lf 16175194347) (lf 16175194347)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 1333122668064702472) (lf 9150512881256066826256) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 16711868629) (lf 14966898758) (lf 16711868629) (lf 16711868629)) (node (lf 16712130743) (lf 134155988795496) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 94560953065500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 2007189) (lf 954857684640038940) (lf 2007189) (lf 2007189)) (node (lf 1990885) (lf 120955406614536) (lf 1990885) (lf 1990885)) (lf 1056887)) (node (node (lf 10182981046450943836164) (lf 1135002774548742190) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 565315) (lf 8855301942174068244526) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1044916484390289428) (lf 7315742795) (lf 7315742795)) (lf 3490073)) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1319063) (lf 1319063)) (node (lf 999912930287337614) (lf 12818907144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991999184976) (lf 945847186716393510) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244363))) (node (node (node (lf 1543577607) (lf 89619861569552) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 981868287690506264) (lf 1417261) (lf 1417261)) (node (lf 12765696388745191374874) (lf 14965833784) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 115454224400440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956875) (lf 119857706909724) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220062870) (lf 1116998268757737500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852597349) (lf 738667309266403340) (lf 7852597349) (lf 7852597349)) (lf 2023615)) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 12027664488512300269574) (lf 9150449851752004452406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 11006410788) (lf 1941613) (lf 1941613)) (lf 3326245)) (node (node (lf 270365) (lf 8855121781696298680336) (lf 270365) (lf 270365)) (node (lf 102158438002440724053245970) (lf 1004393986301149204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1062942977796014122) (lf 7852679219) (lf 7852679219)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 7600878297068635340824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241869909) (lf 1099008066416705644) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 1098993765584617540) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 954870334929666092) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824107) (lf 1135043453861691420) (lf 12550824107) (lf 12550824107)) (node (lf 1892455) (lf 945832893065134092) (lf 1892455) (lf 1892455)) (lf 17249050865)) (node (node (lf 10330428900450345582600) (lf 954870336271843392) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12175256455500754599946) (lf 8043735284817523802176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 1098968476816965668) (lf 16175177957) (lf 16175177957)) (lf 3326259)) (node (node (lf 1351843) (lf 7600833256674315042832) (lf 1351843) (lf 1351843)) (node (lf 64327135158293) (lf 1004411579561197604) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 14764703800) (lf 68727329415253) (lf 68727329415253)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 9150359758868735950864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12544308438262509879364) (lf 1004396186532397094) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724918087124272316500) (lf 13556596804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731907719) (lf 1080943082922860560) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 7084387477402337886232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605853) (lf 630578718380752904) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 945864778902536262) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170760) (lf 1080958476085461027) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001260109979) (lf 7822239236948668891180) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 9002956940865608237068) (lf 6912794663) (lf 6912794663)) (lf 1157563659344281792)) (node (node (lf 10805780617) (lf 1080971125838446656) (lf 10805780617) (lf 10805780617)) (node (lf 13893197963) (lf 8855419045659984740416) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 1098968476817063972) (lf 15906676909) (lf 15906676909)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 3825524773) (lf 8855274904083629555728) (lf 3825524773) (lf 3825524773)) (node (lf 1540278906820018198) (lf 122606955462698) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2023543) (lf 15570108496) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 927848735823216664) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 8855419023669752184856) (lf 12550824083) (lf 12550824083)) (node (lf 1585337443753263136) (lf 747672310303211528) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 16980599005) (lf 9003074085033454960744) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161240211) (lf 954858784151683107) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 9150539918246993887276) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 111060607123476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375377)) (node (node (lf 10478164982626875818004) (lf 963886881576763476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 127554489745446) (lf 16040943791) (lf 16040943791)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9298113855443775946768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745049) (lf 14764703807) (lf 1745049) (lf 1745049)) (node (lf 16577650871) (lf 1044932977064607794) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940485) (lf 107214061027356) (lf 9731940485) (lf 9731940485)) (node (lf 65424767508531) (lf 1135001672419213340) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892547) (lf 1062924286098341896) (lf 1892547) (lf 1892547)) (lf 14093889000144529899582)) (node (node (lf 14295441557) (lf 878307492667850806) (lf 14295441557) (lf 14295441557)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 8560235087493820203028) (lf 7181262891) (lf 7181262891)) (lf 3490077)) (node (node (lf 1269903) (lf 1117024662070427760) (lf 1269903) (lf 1269903)) (node (lf 5436465169) (lf 1004411577682149384) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 11409063978) (lf 141303419347177) (lf 141303419347177)) (lf 3539279))) (node (node (node (lf 4764917767) (lf 878297594512916496) (lf 4764917767) (lf 4764917767)) (node (lf 1351139264859291660) (lf 6862963498122637312024) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003542139083) (lf 122608834625604) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114409) (lf 108857020432452) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706443) (lf 138549404860444) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 1080977167783411740) (lf 3825655833) (lf 3825655833)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605)) (lf 8658067577)) (node (node (lf 12282159239) (lf 963877535123947578) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 9150666024534118629430) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930605) (lf 120957285662756) (lf 68727060930605) (lf 68727060930605)) (lf 3326251)) (node (node (lf 270353) (lf 864770297587531792) (lf 270353) (lf 270353)) (node (lf 8929206034056162730178) (lf 1004411578487455764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 11946033202) (lf 16443662547) (lf 16443662547)) (lf 3539291)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 7822203192758487072784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16443416787) (lf 122606687027238) (lf 16443416787) (lf 16443416787)) (node (lf 16712114419) (lf 15570108484) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268844169) (lf 1135014318145765392) (lf 10268844169) (lf 10268844169)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 666607516205088776) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9003002008747719229510) (lf 2072701) (lf 2072701))) (node (node (lf 1812111379) (lf 1116987276527599660) (lf 1812111379) (lf 1812111379)) (node (lf 16980123835) (lf 8855274919476792344620) (lf 16980123835) (lf 16980123835)) (node (lf 16040911047) (lf 7748371182666264117268) (lf 16040911047) (lf 16040911047)) (lf 3227907)) (node (node (lf 6107144219) (lf 954876376337989699) (lf 6107144219) (lf 6107144219)) (node (lf 129206509461643) (lf 8043735292514105196622) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 8707908128071660404772) (lf 7584211023) (lf 7584211023)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 7046897703) (lf 7896071233846752313360) (lf 7046897703) (lf 7046897703)) (node (lf 16577650899) (lf 12819251250) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 127557442535506) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 963877532842246168) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 9298239960631389061144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 97865662087176) (lf 942181) (lf 942181)) (lf 17249050861)) (node (node (lf 15944596496403) (lf 963877534318641198) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564847) (lf 9298140892434703007788) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 127553281785876) (lf 136905372803301) (lf 136905372803301)) (lf 3178773)) (node (node (lf 270351) (lf 1080980466318344259) (lf 270351) (lf 270351)) (node (lf 61028197556295) (lf 9298276025712291807322) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 7453286337776762372134) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 107214866432035) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 15839518828) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 8560181060790966075442) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 107214866432028) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 864791188308672540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 1044909887320621064) (lf 1925283) (lf 1925283)) (lf 2105567)) (node (node (lf 1677910035) (lf 981884785264377910) (lf 1677910035) (lf 1677910035)) (node (lf 1459221259480481796) (lf 9150666020136072118318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 747687702660694052) (lf 15906726059) (lf 15906726059)) (lf 3440927)) (node (node (lf 1564815) (lf 1135043458626453624) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 1004393985764278284) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 115460130095146) (lf 140753663541484) (lf 140753663541484)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 878304191582781456) (lf 11208302727) (lf 11208302727)) (node (lf 11611234445) (lf 8855211858086892765208) (lf 11611234445) (lf 11611234445)) (node (lf 120410684874907) (lf 1099000917913403462) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 945866977925742660) (lf 8389615731) (lf 8389615731))) (node (node (lf 7600842263877932630150) (lf 878301994438541356) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120705081) (lf 1135023662652096540) (lf 8120705081) (lf 8120705081)) (node (lf 15906709733) (lf 115458116829196) (lf 15906709733) (lf 15906709733)) (lf 8658034801)) (node (node (lf 1253401) (lf 1116999922454822970) (lf 1253401) (lf 1253401)) (node (lf 1630345) (lf 8043735281518988918842) (lf 1630345) (lf 1630345)) (node (lf 13429788191944845590572) (lf 801730897383931940) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408175)) (node (node (lf 12953329809) (lf 981863889643995152) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056095482002) (lf 1004396186398179364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 129754318340146) (lf 16846315731) (lf 16846315731)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 7084369458605781860368) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443482325) (lf 122606687223846) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028069) (lf 120959567364166) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 878296495538143256) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 7822347312344609701912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353237) (lf 738665110243147784) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 9002956974950468698186) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 5570453523) (lf 5570453523)) (node (lf 1581229) (lf 8855301941074556616748) (lf 1581229) (lf 1581229)) (node (lf 15503777959) (lf 747678905762365460) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 14698111115) (lf 1080977167783411747) (lf 14698111115) (lf 14698111115)) (node (lf 15906463885) (lf 9150666037728258162766) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 765703199876530214) (lf 7449927727) (lf 7449927727)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 7046733833) (lf 9298023783451228373008) (lf 7046733833) (lf 7046733833)) (node (lf 16577650839) (lf 1826872) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 129757136912476) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 1116999920173121560) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443138213) (lf 837764092583575580) (lf 16443138213) (lf 16443138213)) (node (lf 106994141370981130044981282) (lf 111059801817096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 16980484317)) (node (node (lf 83418980732527781374738436) (lf 1080971124630487086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1441222253865320480) (lf 7822239238048180518958) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117024664621465828) (lf 945837291111645204) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375385)) (node (node (lf 516111) (lf 1080981571400237142) (lf 516111) (lf 516111)) (node (lf 131405532717255) (lf 1004384089891045384) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913489) (lf 91264028966950) (lf 62129856913489) (lf 62129856913489)) (lf 3293511))) (node (node (node (lf 738671712145571973) (lf 117660831105059) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8633859947400709554314) (lf 819738698689249304) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626072694811) (lf 1004411580500721714) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872496543863466164280) (lf 8560235103986494619698) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301723147) (lf 113262784528412) (lf 5301723147) (lf 5301723147)) (node (lf 855784546461073558) (lf 954868679756480540) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8929278100447367282850) (lf 81373255860236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056415)) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 5838659603) (lf 5838659603)) (node (lf 56630687948871) (lf 7600923349557583544374) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 765702100364902436) (lf 16846250155) (lf 16846250155)) (lf 3227941)) (node (node (lf 2214830105) (lf 7084234350616960499728) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 1004418175020449804) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986913395) (lf 134151828045866) (lf 7986913395) (lf 7986913395)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 8855220865286147522584) (lf 15906218149) (lf 15906218149)) (node (lf 9224371956933029609626) (lf 134155384815696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 134148203872324) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035389081661512728588) (lf 878307491996762156) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 67623924949035) (lf 1135026961187029020) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (lf 8657969217)) (node (node (lf 10330428900450345598996) (lf 927848738507571264) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663051) (lf 9150512907644345892928) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 90164517339172) (lf 132507057873069) (lf 132507057873069)) (lf 3162419)) (node (node (lf 319523) (lf 6715389541134645952528) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 1004400584444756004) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 13556596792) (lf 2007157) (lf 2007157)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3228021) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 7084387473004291375120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1098999269653364884) (lf 1062972118746890278) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 129755928952906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5033517067) (lf 837759151089598488) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 8855392002071987912728) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1098993765584617552) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 138551351525548) (lf 8855364991469339918380) (lf 138551351525548) (lf 138551351525548)) (node (lf 8121032807) (lf 97866467393556) (lf 8121032807) (lf 8121032807)) (lf 3178765)) (node (node (lf 51129237069845) (lf 1135020366734786638) (lf 51129237069845) (lf 51129237069845)) (node (lf 15839346828) (lf 8855419056655101018196) (lf 15839346828) (lf 15839346828)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 9298086833846011674640) (lf 1400875) (lf 1400875)) (node (lf 2040023) (lf 14966931530) (lf 2040023) (lf 2040023)) (node (lf 16577880279) (lf 134156257230956) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 94568939094044) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443023509) (lf 963864884028997660) (lf 16443023509) (lf 16443023509)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (lf 1056879)) (node (node (lf 10182981046451145187332) (lf 1135014320159031342) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 9002902902068126203924) (lf 7315742763) (lf 7315742763)) (lf 3522841)) (node (node (lf 1319055) (lf 1080983770423492698) (lf 1319055) (lf 1319055)) (node (lf 1071978770998050958) (lf 14966390792) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 1044926379995037734) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 107212047613968) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 1080947480969052184) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765696388745191309338) (lf 122608834625592) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130805) (lf 129749620391992) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956871) (lf 119859854393372) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 1135012667535654940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 7453223273088327909388) (lf 7047258181) (lf 7047258181)) (lf 1958111)) (node (node (lf 10268893319) (lf 927843788759089210) (lf 10268893319) (lf 10268893319)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 108862657576996) (lf 68727060930667) (lf 68727060930667)) (lf 3424553)) (node (node (lf 2214797329) (lf 9150269686876188377104) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 12819005460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 1098971775351849002) (lf 8255332435) (lf 8255332435)) (lf 3490135))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7822239225953552613400) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 5460866824533992112136) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 1098999263142838340) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 963864889196724268) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16845856947) (lf 7084333445201925619756) (lf 16845856947) (lf 16845856947)) (node (lf 7449944167) (lf 1062926485121597452) (lf 7449944167) (lf 7449944167)) (lf 17249050817)) (node (node (lf 10268893333) (lf 963877535526600768) (lf 10268893333) (lf 10268893333)) (node (lf 12175328513094792527882) (lf 8855392024062220468288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 945846087204765732) (lf 16980517101) (lf 16980517101)) (lf 3359031)) (node (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 64327672045637) (lf 1004413778584485924) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 15570108472) (lf 68727597867109) (lf 68727597867109)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 9297933711458680799248) (lf 11611185285) (lf 11611185285)) (node (lf 12544200348022960848916) (lf 12819152934) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101522781798484) (lf 655428) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268778631) (lf 1080971122617221136) (lf 10268778631) (lf 10268778631)) (node (lf 96218744414351) (lf 7822257240352062128152) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389369941) (lf 630578719186059272) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 1098987168514834502) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970662154376) (lf 1080958479508570156) (lf 87970662154376) (lf 87970662154376)) (node (lf 9224227823600260169882) (lf 8855256905078282829868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463)) (lf 3162371)) (node (node (lf 720660063086346376) (lf 1116999922857476160) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15772377291) (lf 9298140903429819285568) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 1044925280483409956) (lf 16980484269) (lf 16980484269)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 9297996761853464100880) (lf 2617548809) (lf 2617548809)) (node (lf 1540295949585891350) (lf 1004418177033715754) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121147507) (lf 15838576720) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 954852741401444376) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 9150566928849641881624) (lf 102816619585683) (lf 102816619585683)) (node (lf 193522637078560) (lf 8707610875103090622472) (lf 193522637078560) (lf 193522637078560)) (lf 141304224719085)) (node (node (lf 14161436819) (lf 954858789453594670) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 9298113870836938735660) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 9932767252) (lf 136905372803303) (lf 136905372803303)) (lf 3457297)) (node (node (lf 10478164982626875817996) (lf 981901280086278228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535523139655) (lf 9298276022413756923988) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 129753513033766) (lf 16040911055) (lf 16040911055)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 8043744265628499492880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711852185) (lf 14967079004) (lf 16711852185) (lf 16711852185)) (node (lf 9150697582724241866934) (lf 1062947375842525234) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11611021453) (lf 100066497314844) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 864786790262095900) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 945830694041976840) (lf 1892515) (lf 1892515)) (lf 2105595)) (node (node (lf 14295408773) (lf 927848737836482614) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 9150539919346505515054) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 9003056024455457079316) (lf 16040960235) (lf 16040960235)) (lf 3522845)) (node (node (lf 1826971) (lf 1135039058432458864) (lf 1826971) (lf 1826971)) (node (lf 62127843434513) (lf 1004418174752014344) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 108863060230186) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211601))) (node (node (node (lf 4765048839) (lf 819744752043212816) (lf 4765048839) (lf 4765048839)) (node (lf 11611234469) (lf 7084324427007554584600) (lf 11611234469) (lf 11611234469)) (node (lf 121510733373595) (lf 122609640030276) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 990900775847247940) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222791) (lf 138551552344092) (lf 11745222791) (lf 11745222791)) (node (lf 8120639543) (lf 981901273039798300) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 9395699724) (lf 7852564549) (lf 7852564549)) (lf 8658067569)) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 14430036103) (lf 9298239977124063477814) (lf 14430036103) (lf 14430036103)) (node (lf 13429788193594314408036) (lf 127554355527716) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375405)) (node (node (lf 532513) (lf 927820693310242832) (lf 532513) (lf 532513)) (node (lf 8043744303020015894674) (lf 1062972117538930708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 115460666966066) (lf 16443662515) (lf 16443662515)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 14295916693) (lf 122606687125542) (lf 14295916693) (lf 14295916693)) (node (lf 139104664576213) (lf 15838576708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 684626317392527492) (lf 89620398440472) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 8855301930079440338968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853205) (lf 7748299118475156291592) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 945866977925791818) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3422724115) (lf 1116999921515298860) (lf 3422724115) (lf 3422724115)) (node (lf 1532077) (lf 7600923344060025405484) (lf 1532077) (lf 1532077)) (node (lf 16040911015) (lf 8117306064141126238228) (lf 16040911015) (lf 16040911015)) (lf 3260675)) (node (node (lf 6107389979) (lf 954876383787122766) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478159274122) (lf 8855392031758801862734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 9003056033251550101540) (lf 7584210991) (lf 7584210991)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 8043645186436697161744) (lf 7046750217) (lf 7046750217)) (node (lf 14430134423) (lf 14966734898) (lf 14430134423) (lf 14430134423)) (node (lf 7986896983) (lf 129756465823826) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624500363) (lf 981891931351760920) (lf 13624500363) (lf 13624500363)) (node (lf 1466533) (lf 9298275989428408090648) (lf 1466533) (lf 1466533)) (node (lf 876647) (lf 9127264264) (lf 876647) (lf 876647)) (lf 17249050845)) (node (node (lf 15944596496389) (lf 981880387217866798) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581121) (lf 9150666019036560490540) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 129752305074196) (lf 16175145189) (lf 16175145189)) (lf 3277077)) (node (node (lf 221207) (lf 1080980471888609364) (lf 221207) (lf 221207)) (node (lf 12322920481182758551566) (lf 9298276037806919712880) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 801731998506172454) (lf 1974385) (lf 1974385)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 107215269134371) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 16376127604) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 8707755013380910923826) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 105564055535644) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 1080963973643681820) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 8117513223126915891208) (lf 1990851) (lf 1990851)) (lf 2105535)) (node (node (lf 1677910023) (lf 981891933365026870) (lf 1677910023) (lf 1677910023)) (node (lf 11953940565910645915652) (lf 8043618185729653817398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 747687703466000420) (lf 16040943819) (lf 16040943819)) (lf 3490079)) (node (node (lf 1826959) (lf 684626310076760080) (lf 1826959) (lf 1826959)) (node (lf 50033618231379) (lf 14966423564) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 120957688315946) (lf 140753663541480) (lf 140753663541480)) (lf 3227987))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 9150359763266782461976) (lf 15906218155) (lf 15906218155)) (node (lf 9224371956933029675210) (lf 1004418179181199434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 990902974870536260) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 837764099630121004) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 1080981565829988380) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 120955675049996) (lf 16443580645) (lf 16443580645)) (lf 1056889)) (node (node (lf 31337759285257) (lf 1135009371618508858) (lf 31337759285257) (lf 31337759285257)) (node (lf 15637995657) (lf 8855392020763685584954) (lf 15637995657) (lf 15637995657)) (node (lf 13429788193594314358828) (lf 7305712384087305895972) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457327)) (node (node (lf 105563922038928) (lf 1080943082922541072) (lf 105563922038928) (lf 105563922038928)) (node (lf 1744981) (lf 11006369828) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 134152364916786) (lf 16846315699) (lf 16846315699)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 7822239221555506102288) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832803989) (lf 1004418176765280294) (lf 14832803989) (lf 14832803989)) (node (lf 16980582645) (lf 129755660517446) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033271307) (lf 783715955561054232) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 8855364980474223640600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138553297944788) (lf 7453223270889304653832) (lf 138553297944788) (lf 138553297944788)) (node (lf 14020102025499227619436) (lf 9003002010946742485066) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 10134659219) (lf 10134659219)) (node (lf 2072769) (lf 9150449846254446313516) (lf 2072769) (lf 2072769)) (node (lf 9076870068535266164902) (lf 747678906567671828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211)) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 14698373275) (lf 14698373275)) (node (lf 15906611341) (lf 9298239990318203011150) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 97867675353126) (lf 7449731119) (lf 7449731119)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 7046897673) (lf 7822347307946563190800) (lf 7046897673) (lf 7046897673)) (node (lf 9076798001593970114710) (lf 1564740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 134155183489116) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 1134996726496591896) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351829) (lf 864785690750451740) (lf 1351829) (lf 1351829)) (node (lf 1892581) (lf 9127460872) (lf 1892581) (lf 1892581)) (lf 9445872513900345131228)) (node (node (lf 10182981046451145187346) (lf 1116988376039227438) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 140750441922720) (lf 7822257252446690033710) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925227) (lf 990873288056438804) (lf 1925227) (lf 1925227)) (lf 3408153)) (node (node (lf 10551816850932691550222) (lf 1117010368419266646) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 113813078204559) (lf 1004392885984198664) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 1062940778772758566) (lf 62129722695761) (lf 62129722695761)) (lf 3162443))) (node (node (node (lf 1105927) (lf 136352529055779) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 864774695634042904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12765696388745191374922) (lf 1062972119552196658) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872528070710259417144) (lf 8560280139982768406578) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723143) (lf 116561319460892) (lf 5301723143) (lf 5301723143)) (node (lf 1107989974220161190) (lf 981890277923356700) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069)) (lf 2023663)) (node (node (lf 5838659591) (lf 1135014320695902262) (lf 5838659591) (lf 5838659591)) (node (lf 47834057990151) (lf 7822284278442500816950) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 97867541135396) (lf 15772246187) (lf 15772246187)) (lf 3260709)) (node (node (lf 2214830097) (lf 7600743184681767469072) (lf 2214830097) (lf 2214830097)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 801734195918815274) (lf 8255348851) (lf 8255348851)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 9150368770466037219352) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956382669815962) (lf 1062972121699680338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 990907372917112900) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512728584) (lf 927836092177694764) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11585104751532957909018) (lf 1117024657037197340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547813) (lf 801717703244398604) (lf 16443547813) (lf 16443547813)) (lf 1056833)) (node (node (lf 10330428896601853558792) (lf 954868679756480547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 58829979639883) (lf 9298086860234290741312) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 945846087204667428) (lf 16980484331) (lf 16980484331)) (lf 3277107)) (node (node (lf 352291) (lf 6862963493724590800912) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 122606552809508) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 655416) (lf 68727597867123) (lf 68727597867123)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 7600896307069098344464) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 1099000915765919782) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 134153975529546) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 878304192119652376) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 9150539907251877609496) (lf 12550856883) (lf 12550856883)) (node (lf 193522637176912) (lf 747672309497905160) (lf 193522637176912) (lf 193522637176912)) (node (lf 139105067245789) (lf 1098999263142838352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 9298086849239174463532) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 9932570644) (lf 66528037642341) (lf 66528037642341)) (lf 3244301)) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 129757137682572) (lf 9150566961834990714964) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 111061815083046) (lf 16175194319) (lf 16175194319)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 8043735258429244735504) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761433) (lf 655423) (lf 1761433) (lf 1761433)) (node (lf 16577880247) (lf 97861098733618) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997285959254020) (lf 94562496643100) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134152365310100) (lf 981879282806915100) (lf 134152365310100) (lf 134152365310100)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 1007735)) (node (node (lf 10268876947) (lf 837769597188259894) (lf 10268876947) (lf 10268876947)) (node (lf 614467) (lf 7822347324439237607470) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 9002920916466635718676) (lf 7449960523) (lf 7449960523)) (lf 3375389)) (node (node (lf 1564833) (lf 1117012567442522202) (lf 1564833) (lf 1564833)) (node (lf 1071978770998018190) (lf 1004400582565707784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 1098969576328790054) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 1116976278524887064) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 122609640030264) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 134148203774008) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745239183) (lf 131952334995484) (lf 11745239183) (lf 11745239183)) (node (lf 4362543159) (lf 954876376337989660) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 91268860657676) (lf 7047258149) (lf 7047258149)) (lf 1958079)) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 12027736550504384708614) (lf 9150512902146787754038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712109) (lf 111061680865316) (lf 62129722712109) (lf 62129722712109)) (lf 3522857)) (node (node (lf 4362346521) (lf 9297843639466133225488) (lf 4362346521) (lf 4362346521)) (node (lf 133605361361107) (lf 14966489108) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 9002956957358282653738) (lf 7718199347) (lf 7718199347)) (lf 3359067))) (node (node (node (lf 1140924421) (lf 981874338628845584) (lf 1140924421) (lf 1140924421)) (node (lf 61026049777679) (lf 8855256894083166552088) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869853) (lf 6051162634893771505672) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 1062977062656868420) (lf 16980598971) (lf 16980598971))) (node (node (lf 720655664502898824) (lf 963877534184423468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550758555) (lf 7822203208151649861676) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 1098955282677432332) (lf 7047274567) (lf 7047274567)) (lf 17249018097)) (node (node (lf 10268893321) (lf 981890282822516800) (lf 10268893321) (lf 10268893321)) (node (lf 12175328519691862294538) (lf 9150539929242110165056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091565) (lf 990882084149559332) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)) (node (node (lf 1400995) (lf 7895981161854204739600) (lf 1400995) (lf 1400995)) (node (lf 51132995510293) (lf 1004418176631062564) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 15838576696) (lf 68727597867093) (lf 68727597867093)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 15369347237) (lf 7084333429808762830864) (lf 15369347237) (lf 15369347237)) (node (lf 12544308438262509879316) (lf 14966636582) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250566740) (lf 14093533252) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731907717) (lf 1116999919636250640) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 9150422813661565763608) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820701) (lf 9002641686692668473352) (lf 6241820701) (lf 6241820701)) (node (lf 16846119099) (lf 8117513257211776352326) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 1204243) (lf 1204243)) (node (lf 1581243) (lf 9150404810258172526636) (lf 1581243) (lf 1581243)) (node (lf 16577798375) (lf 738671706507608084) (lf 16577798375) (lf 16577798375)) (lf 3187075)) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 14698504331) (lf 9150666030031676768320) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 8117513238520078680100) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440955))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 7600923328666862616592) (lf 7046750245) (lf 7046750245)) (node (lf 1540295949585793046) (lf 1099000916034355242) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8121147495) (lf 16375513168) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624270987) (lf 954870333587488792) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 9298140881439586730008) (lf 133603213631667) (lf 133603213631667)) (node (lf 843877) (lf 93467615510536) (lf 843877) (lf 843877)) (lf 141304224719069)) (node (node (lf 7748434236364146507923) (lf 954858784151855150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 8855401020266358947884) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 115458653700116) (lf 16175145191) (lf 16175145191)) (lf 3490065)) (node (node (lf 270363) (lf 1080980466318344227) (lf 270363) (lf 270363)) (node (lf 61028331806791) (lf 9298140915524447191126) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 134151559610406) (lf 16040911023) (lf 16040911023)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 8855401004873196158992) (lf 96218878664843) (lf 96218878664843)) (node (lf 2039961) (lf 15570821224) (lf 2039961) (lf 2039961)) (node (lf 2039929) (lf 7453376416366379712562) (lf 2039929) (lf 2039929))) (node (node (lf 11610988677) (lf 107214597963804) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258023) (lf 954858784151683100) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 1098953083654275080) (lf 1990891) (lf 1990891)) (lf 2105591)) (node (node (lf 954846693886673028) (lf 954870335600754742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1459221260487139394) (lf 9298113871936450363438) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846266603) (lf 91270471270436) (lf 16846266603) (lf 16846266603)) (lf 3359007)) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1237135) (lf 1237135)) (node (lf 7583965201) (lf 1099000913752653832) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 111062083518506) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3244369))) (node (node (node (lf 9597689991) (lf 878301992559493136) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 7600833261072361553944) (lf 95119232770189) (lf 95119232770189)) (node (lf 138003542139035) (lf 134155384815684) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284712) (lf 1098987168514752580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892706439) (lf 783720904101576748) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 1080980466318344220) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 9395798028) (lf 7852564517) (lf 7852564517)) (lf 1056893)) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 9298276005921082507318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 129753378816036) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457325)) (node (node (lf 10805780625) (lf 954842291477118992) (lf 10805780625) (lf 10805780625)) (node (lf 8929188018558074372242) (lf 1099000914557960212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 120958225186866) (lf 16577880275) (lf 16577880275)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 8855220860888101011472) (lf 3691372583) (lf 3691372583)) (node (lf 134705007206611) (lf 1004411579695415334) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549875) (lf 16375513156) (lf 16980549875) (lf 16980549875))) (node (node (lf 1138699) (lf 107212584484888) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 9150449835259330035736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053766869) (lf 9002677715489687502856) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 1098989367538090058) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5570207763) (lf 1135001675037114412) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 7822284272944942678060) (lf 2072763) (lf 2072763)) (node (lf 16577781959) (lf 9002749779680795328532) (lf 16577781959) (lf 16577781959)) (lf 3285391)) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 15906611403) (lf 9150539936938691559502) (lf 15906611403) (lf 15906611403)) (node (lf 7449960527) (lf 9003074047650059616292) (lf 7449960527) (lf 7449960527)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 8855301925681393827856) (lf 3825508361) (lf 3825508361)) (node (lf 16577650887) (lf 516152) (lf 16577650887) (lf 16577650887)) (node (lf 7986896951) (lf 134154512400466) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 1080953530968047640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466517) (lf 783720896249823260) (lf 1466517) (lf 1466517)) (node (lf 942183) (lf 9127362568) (lf 942183) (lf 942183)) (lf 16980549869)) (node (node (lf 46731190542357) (lf 981891932828155950) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047669792) (lf 9298239971626505338924) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16712016101) (lf 134150351650836) (lf 16712016101) (lf 16712016101)) (lf 3293461)) (node (node (lf 221199) (lf 1117009268907638868) (lf 221199) (lf 221199)) (node (lf 12322920481182758518798) (lf 122606552866852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946281) (lf 8560090982201348735014) (lf 62129856946281) (lf 62129856946281)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 105564055560256) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9298239956233342550032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 67626206978131) (lf 16376389748) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515496) (lf 8560199075189475590194) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 107215269134364) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 1116992771199516700) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 9002956938666584981512) (lf 1990819) (lf 1990819)) (lf 2056439)) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 11953940565910645915652) (lf 8855274924974350483510) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 8707610890496253411364) (lf 16040943787) (lf 16040943787)) (lf 3522847)) (node (node (lf 8191210140627507527822) (lf 6346364587667236257808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834460741651) (lf 122604942196748) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663525096) (lf 127554758180906) (lf 140753663525096) (lf 140753663525096)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 864770297789153296) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 9297933715856727310360) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191345281055680184474) (lf 1099000918181838922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 1098989367538040900) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 878304193461829676) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 1080983764853276700) (lf 8120639513) (lf 8120639513)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445)) (lf 8658034753)) (node (node (lf 84626873552489231146975240) (lf 1135014320964337722) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1908873) (lf 7822347334334842257472) (lf 1908873) (lf 1908873)) (node (lf 139104396091627) (lf 7748434241857140441124) (lf 139104396091627) (lf 139104396091627)) (lf 3506479)) (node (node (lf 1335331) (lf 1134986279256293392) (lf 1335331) (lf 1335331)) (node (lf 51132995625029) (lf 12819136548) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 557112) (lf 16309182643) (lf 16309182643)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 9150404794865009737744) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443416725) (lf 1004423674323501094) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 134153707094086) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885804043) (lf 878297595049787416) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 9150512885654113337368) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 738665111048454152) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227619420) (lf 990907372917112912) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 10403094675) (lf 10403094675)) (node (lf 16980123821) (lf 9298023798844391161900) (lf 16980123821) (lf 16980123821)) (node (lf 1908841) (lf 7748380189865518874644) (lf 1908841) (lf 1908841)) (lf 3211529)) (node (node (lf 981886983751221386) (lf 1080977173353726030) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15839494346) (lf 8855401042256591503444) (lf 15839494346) (lf 15839494346)) (node (lf 110620845065368920025317422) (lf 11140530214) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 1333122668064718884) (lf 7896134284241535614992) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1761493) (lf 1826884) (lf 1761493) (lf 1761493)) (node (lf 16712130791) (lf 129757942218856) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740957921293) (lf 1135014318682636312) (lf 24740957921293) (lf 24740957921293)) (node (lf 2007205) (lf 927836086473162780) (lf 2007205) (lf 2007205)) (node (lf 1925349) (lf 115457848393736) (lf 1925349) (lf 1925349)) (lf 1056891)) (node (node (lf 10182981044251920580612) (lf 1116999921649516590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 1098959680723943444) (lf 7449976939) (lf 7449976939)) (lf 3424537)) (node (node (lf 1319067) (lf 1135024764781297750) (lf 1319067) (lf 1319067)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186193) (lf 1098969576328593446) (lf 70926084186193) (lf 70926084186193)) (lf 3195211))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 954846689523630104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765561280206010400794) (lf 1099000916571226162) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872528070710125199416) (lf 8707908135768241799218) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301985295) (lf 117660831105052) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161174) (lf 1080969471201902620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315726437) (lf 738667308461096972) (lf 7315726437) (lf 7315726437)) (lf 2023647)) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504854511682) (lf 8855301946572114755638) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 11006312484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861)) (node (node (lf 4362346525) (lf 7822104113566684741648) (lf 4362346525) (lf 4362346525)) (node (lf 63227757748243) (lf 1004392886789505044) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 93463052222506) (lf 7852679251) (lf 7852679251)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 7084369463003828371480) (lf 15906218125) (lf 15906218125)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1044950569250865220) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 927848737165393964) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957843482) (lf 1135039055815114780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099008067021611172) (lf 76970377805836) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 17249050873)) (node (node (lf 10330428900450345598984) (lf 954868679756505152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12175328519692063694914) (lf 7896161332227578953792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726061) (lf 1062939679261130788) (lf 15906726061) (lf 15906726061)) (lf 3309875)) (node (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 122606552907812) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 14093533240) (lf 66528306159701) (lf 66528306159701)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 7822257235954015617040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426780905495) (lf 14966669354) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 14093533264) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403029131) (lf 864780748853870616) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 9298113859841822457880) (lf 12282388627) (lf 12282388627)) (node (lf 193520221159456) (lf 7305658325498614562824) (lf 193520221159456) (lf 193520221159456)) (node (lf 16980599029) (lf 9003002015344788996178) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161207443) (lf 927837191689322542) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 7896161321232462676012) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 9932668948) (lf 8121032805) (lf 8121032805)) (lf 3293453)) (node (node (lf 10477894764999764770828) (lf 963886874261880867) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129757137682572) (lf 9298140914424935563348) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 11140726822) (lf 16175194287) (lf 16175194287)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488267) (lf 8855391997673941401616) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711868569) (lf 1826896) (lf 16711868569) (lf 16711868569)) (node (lf 16577781975) (lf 945853783786061874) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940491) (lf 107213926793244) (lf 9731940491) (lf 9731940491)) (node (lf 1499191) (lf 1080958476085461020) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (lf 1007727)) (node (node (lf 14295408787) (lf 878304194132918326) (lf 14295408787) (lf 14295408787)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 1098959680724140052) (lf 7449960491) (lf 7449960491)) (lf 3391773)) (node (node (lf 1826977) (lf 1135026963804553306) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 122604673761288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 97867943788586) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 878296495001272336) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 1134990677302804504) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139091) (lf 129757338239032) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 1098993765584617528) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892722831) (lf 131954482479132) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558553) (lf 963883575726948380) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 93467883945996) (lf 7852630117) (lf 7852630117)) (lf 9445859000902036996286)) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 14430101703) (lf 8855392018564662329398) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930661) (lf 11006509092) (lf 68727060930661) (lf 68727060930661)) (lf 3162411)) (node (node (lf 270361) (lf 774698303697944592) (lf 270361) (lf 270361)) (node (lf 133605361377491) (lf 122605479067668) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 11945836594) (lf 16577896691) (lf 16577896691)) (lf 3391835))) (node (node (node (lf 1677860873) (lf 981891930814890000) (lf 1677860873) (lf 1677860873)) (node (lf 11142112669538808283150) (lf 9150404799263056248856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725718605909) (lf 76974940848136) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 1099005860212703300) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724123619464) (lf 981879287706239020) (lf 79724123619464) (lf 79724123619464)) (node (lf 16845856939) (lf 8855220876281263800364) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 945832893065232396) (lf 7047274535) (lf 7047274535)) (lf 17249018049)) (node (node (lf 10805780629) (lf 981891934036115520) (lf 10805780629) (lf 10805780629)) (node (lf 14698537163) (lf 9298113881832055013440) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 1044925280483311652) (lf 16175177901) (lf 16175177901)) (lf 3506487)) (node (node (lf 1466531) (lf 8043555114444149587984) (lf 1466531) (lf 1466531)) (node (lf 64327672045589) (lf 1062972118612672548) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 16375513144) (lf 66528306045013) (lf 66528306045013)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p30285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c624b847088df125c2374473892e11ca7c1c3411f9509d627982749edb0d147b64f6583fa3d92268c4d11f053b7e1948ede9fe3167c2e64fef82063fb6037821c9fd7011c0464fe982e63f9e3f5873790521cda148c219043e143414847498e9206d27f2c4851f113f8e021834c9fc304e47efccd106991d6e414875a8fb71fc43ed477d90521df27eec59f0b8d3f6e03f8cac9fb303747ebc1e702053f56301834d1fa71e9c40f4fd1821a2d627e7c72f103d3f360378fc904390a2e36f828b039d3f2e03b851306cd3f2607280e1005d0d3619c834c9f8f006c25d820a9f8b130c011821c9f870ca431c815d05ad36e637a84a09a2f1bd4243812f1f3a3c9c7dc43e7868a0f9a68acd151a2e10046dc4d1587f20fd468a4fc1890e3e227dfc32b01ba3b227dec1f900963dbc25a820a9f7707e42848f390026087a7dcc1d71f6f06240d14fb588020fe473b4fb38dda3eb41e687dd0fbe20fc41b87e70fae12840d484249f631bb42438f9d1f5f07643f981a30e8b1e743a24f8983ca3e227d6c18d0cea3eae1e684589f53022c6bec1e7030934366868d7b1a120fcc6be4fa78b3616642694fa5865205741694fa383b2121c7d0c6ed0942193c7cfc7eb104f20a44134f9d83b2121c2504a7785de0b941758a769f370bbc17588a09f332dec5c083cd17053e5e28485329f2b01ac024808c9f2704143cf4f918d8e1b3c35a4b598672010c09b8cd106990f9e2f783e694ff2d6453f4be797ce31dc1fb8c669f1f383c69783f71c5d0f9e09283e69f1b1be47818f6b09a53e2e4c282e911653e2637a84a11e1a3ac27c3c18b079a115a7c2c3430aaa134a13ac04f04ea082a7c1c4c30046087a7c0c1b7038206127bfc04b00d602323b1c53b012612cc12187fb0f1e1d8a5acc2e905c62d627bec1bf0392061253fca7f05ba2a3a7bdc11b07d13de600d802301193dde7b58f6e9eeb01240a38f73803e02327b8c49908913dbe035821e9edb125c24c83e29ed7144428686de853307dc14c4d87868a046c1f34d0d9b0e342c1f78d0c9b0f0ff41fb8d869e071be47814f69868a0f9a70bce171c3a0e947134e679cce39bc1d28e728f6f07ec284821a8ed31edc3b44f67819e0a0a7b2c555015a0952149c32b05253d8e1478f618b4e168c269434986720d227afca5d13b602dc5364ebd995a03bc6724245867a150c75e82449ebb00fc1a7424583ea026c122434f89c20d3a3d3c7e50f4d1cbe3f2872e9eb70bbc3014f598672067476e8f0119a31ea4398c78f0e61333666683ff07e6333a666cccd07f233427abc4bf09821a2275bc5131d6d3d562c68323019e0a027a9c0dd02010cce373831d03ca0cca7a8c58d0ac616f27a7c6e906613d3637883c709453d2e19c84e106953bd60498ef49e931d7c3a84f47820a1caa7a2c6770dee1b7a7a1c341093612641b34f419bde08bc6ac47738136090a082c82f0ee503fe08281bb01fd352e7a0822f0452352a7a0cdb3044a35ca79fcf3f09ce138c7404f3f9b02137c6c14f3d824a0faa79dc0390696020438bc7170f413ce6277820a9d4b0c747524f3780720d2a79ac34100e203a41b342a9805e056c15482d69e6713bc798c2671e5f013c1054f2d8f223cae41f87689e53128c0d08f278fd21cfe41b873e9e4b1edc3de46778cf219dc2694f2383d603740814f219abe3c7e6cf822519693c762a685aa841707e4105421d83f6087275bc1fb1d6d0cd619286ff06693c6e19283349e330d040f5810300e2037c1b34f178316116a78ac58d0b7d0eee24d80e907753c4e33f83dd08e13c4606e80fe9e1f128c786c7990fdf1fc43f74f0b86420b747524f09809a045c0174f078cea063417a4f05864e1a14781c5990dbd3bbe2598eef0ad53c06200810d02713bfe281806506b91c5e41887169dfb167c2e54efb8df21ad277cc8010ea53bde3ea883f0e653bd601980ef01753bce383879e9de312cc777c7ff105e1fd2770c1f1007a3b82776c5b51dd714e42b34ee98a76097c2b34ee7869615ac772c7a31003208c4004ee381f20322387c70f103a1812770c26104053b7e321816705ad1ed63da882f0f3d3b76272804308020d3a76dc5c30b821b7a76cc3f9021e04e276bc4e704053b560ec81b509421d1c41f87e68e5b202c3964ed3817a1ed4417871a8cb3196432f86de9da3054431481770caa3b3e39c87f110553b362ce85ca9d97152c269802904a93b262cf82929d8f0c840a7862b0596173e32a877b107e20922b6c0a1019115a632e86650dbd12a62b684a90ad117262e486c90b9d045e08b8115039d3b163b9882f10310eee2d483ba9d870cac1484ec1893616a41df480d89360eea3d9c7e50f651ede41f880c8f5720bc3da47078e0e1eaa3afc82f0ebd1eb63d687b69d7f14ec75f47cf8e1e1f3a3fec4fd06b51c2638487fc8eeb1c3c3ba47ad8e121eb275fc7ff0ad53af61bd87618e261d823ddc56b0f6a20bc3ff428d86560a32389c7130f751c963f6816590261c920b0c16102ca00ba0adc16302be00ba0acc15b02b200ba75dc0cf01e93ae62e584eb0b993ade03b821e9d6b125c1bf83ba836706cc0d7866f05ee1a64759c783107e20ca758c31d06653abe05b80f09ba3337c1308dd09d5b33546b3825f1aa13aae1308cf29d531b2c364834106860efa753c06f00e6073a752c1e50661) (ReplayFast.packedGroup 6 0x3f9e7f38178a187163406787e70fda3cac0b288111eaa430c07950cba16e3d32864c63b0dbd431e2ca83ac8bd317a436f50c58b2a0a02861c25f0b7943063cc87ef094942fe3748eb0a17b075412190b8a177033c07950b989121b9c25150b78fda20440b287e71e56033c2c68f15107a08b407a50b5831219bc17b50b38a960942858c6e9215942be38085cca15b3ac434c90ab903a1e4a854c23d05ed429e81a85bca14b1294851cfe702ed405e37890171e99428614682930b46095284fc7590f51427639284a48e473cac391509b838e061284cc331206605da84bc15b05b14136244904ca12b1a1c23a504d83b20f1c05b8f4d209a1fb40d7816501e51d7e3198157084d164e2bf85c8848719bc0c4831f09121b9c0ec87e70fd21e0c39f881d05ee0bd40d181a50d321a5c78180930a76176408685670ffe1d7c08287f504860a6431885930fed424e1e38f0ea123057416b50458b164112847c0cf20a73ac482980f2a11b036c081508b8b1a415c40b85bca113065423950878e7e1d22842c69921071d1441d508181be040a83fc22501e141f60c6845aa0f7057416c507981163f5a83bc36109a541d6035821ca0e709746c85071a02e128a837c509043941b60a88176a0d7162c1d65069838603f2833c18b09064196336845aa0c70dfc239506189c609847708ef90ad541360ec904ca0bf0dfc1dd41b38cde1a640d988331e560a0240ac8150b7d41761bf905b832a1a1c239505986be0ee23f1c12f03451cee39d87e2a0af075c82ac6f31d61414e3938798a0a30374761504f8dea3ac230dc5810c361ad2826cf4d20973c9c0d250498af63b32823c0dd204d3c3e37a8f0f1d61411606883aca08720442df50418312069281fcfd30c0d40f633d8472a0771adc75848178f36205a81cc73f0e6940de174832ea06b40a425250338e721e62818c2e91d4940be0c5866d1f5540b62c585bea057128c814c7ef1029409e2cf8ec2a04b16a476150238b2a0a0a810c1650e81407e3e787a4a03b19b422c501b8fb2109280cc4a1202f1a6480ac81d0fd1404e7a690118e4a03d2807c22d1ac940362eb8d609e170544785500b869640263d3874ca00f1fdc3f350058e2a1f9a801c06700d2073a800c4eb0a653ffe0f48f1a9ffb06d43fd47298e52205a7fdc59d07793fe602380c91fef00740464ff589ca3f52259c80b09653fce2758f969f9b16742e24fb381a203d27cdc59d0b993e366ac84e51ad13e2e3738f77891212827b3c3f51a3d3d8e63f8cbd04be329a7acc1511da93d462bf8efc9e9f010c7ea4f3b902216f279bc59f051d3ca63c687f29e171cdc0bb4f038d2e137c34c4f0183f63e32145c32b05153bd602680c88ec707d43b142a986520aa2773c3391dcd0a460fd82909dc718a47d94ed786563d8a765c1fb1eed3b1e0ec8f289d5f0ce479d4a7f83f63f3253bc6ed0941211e3728f50908b07f4765484385ce3b1a420c1d51d5d19e633c8f02848b026c122483f9f363e2a41ec3231ecd20de53b8a7e906b0c747a7434f86720d3a418c3391e6d20be0218f588ee7150c3b9482984be3bd2411c7010b951ff619d87fc9027010476b47f18dea3c2a3f2c0471dc51f860218f0085030c8c140424383ea090a3cec1e11d750d5e19d835686bb0cec1ae42cb86420b2a141c323050509fe191827e86f70cf41bd420383e2080a14dc1f705350cc618e8330865f0c74197434b86720d2a1a3c339068d0f6619f83d886b30cec1ac435b86760d6a3a5c79d0e951e6e3ce879a8f1b1e743c647818f3a1e023b8c79d0ee11d763ce875c8e771e7439d47298f3a1ca20dac7f103691d0e3f887428f831fc43e0478f8fe21f82393c7f10e4d1ce63f8873880231e3c00847598f1e1d62390c78f0e411c663c787188ef31e3c3bc47118fca1c423e4c7e50f911c7e3f2871e9023204c40847bf90261efa3b6c8130ed91d9e40987668fa720a43e947d990521f6240ec83710691f7e41b87de8f0b20dc3c247f7907e1fda38ac83f0e291f7641f87dc8fab20fc3ea47bd907e1ef23c1c83f0f051dee41f877a9017202c40e47c790461f1a3dcc8230f711c76411871c8b2f20c42cb47c590621f123fac82f0fe91c1641787048f9720bc3e546c3908e1b0a404c8410d851fee42286c28ff3210c36147f7907a1b0a2cbc8090b2d12ce3fb84b28feb1fd4259474f8ff612ca3a6c7f9096506d63a681b48e971d3c0da47478e9606d238ac7470369004638a80108e231c44008470d8e1a0042385c70b00211c16382801085eb0c7c17a42f7863e0bda1bcc33d06f10df619e837c86ef0cf41bb43db867e0f6a6dcc1e51b713dbe0fd8f6e9f0b07f47c24f7b868a3dea7a6c1e31e993f2e37a8ea49ea707ac7a94f3d8bde3cf276ec3391db93b862718ee09e0f0c7c7834eff86763bfa789c4971e253b261958ec8851f0cac147429586560a521dfc49b077d093e0fe824e84a707f4129425183fa0942236c49708d90e361a1838c8773126c1dc43b789360eda1dec49b07790b5619482d485b30ca416c42db86520b6a1f1c34507c50c161938304843f07ec10f421b83f6086a110c1fb044109560fe825487d70d141f543e5868a0f9210cc1fb043110d624c843485a70ca416942d786520b5a155c1ff0555095e0fe825686cf0d041b343e9868a0fa223ac49708e9)) (q (ReplayFast.packedGroup 6 0x1ac424a520f8e5a1e941a4520d803a032206ac0d301aa1c12905c499092e47e27e7c1371f9e181252cca59154f11f42448aa6a41313945ac50c581ae4312903d0290945448e06b85952245410e8218330a40b1bc41e38f4d205340a42df5043a0861e5a855d0ab0d2d480e24c849723f948061fa8bd2a3ff178c7b651fd82360f928fdc731027147e61a28f3ca3ef1acc24a51f58b0e15241cc51f395d62b9623d8ae4a15b1ba433690aca37314e427091b8a27312142fe8a771f3e194252cd13914b13d1e08685d9026e3d1c14d51f1823e102c7b45069836e41a28f7c2f104a947b62ed85dd05e947ae17c8f64a3d319ec23651e782d611228f2c0950a720dea3d8c3db0f621ff28f1c731026d44ee321913a8f77025429c87bb06f5478601e80371909407e80f834ca29701148a551dfa36e2fba8eed1c90ca1476e85f87150f2147660eb90d2a3a3044c8e851d789d2011410151d584ba474e2748775808a1dd28e8c5dd07b5473e8ce87faa39b13a4022834aa39714ec2b551c98f3620b2401c80b10051d3e14d87790e9d471e0ee833080bf20b43cd8330802307cc04b805f0021471625b91c3898e18828e0c44d07b546fe8db82ad17dd46f60b68b58a37714ec2b351b7a36e30128dcc34d1dca159a8dbc223186146d61fa8602a3671934301473b8e7605da8d8c09b0a860e941bd51ad8f5a0dea8ccc837186130166029173180a46b48cc8370a35f178c7b451ad8652301419587b6a32313b435891908f671ecc3a651ab8026082a5b0c2dd16c146a64058602a34f11741f151a588023f428cfc32706520cac10c821b003e467a12bc555015a095a8d1c53b0fe946862a1837aa33f130415547b18f9e1ec28cec0d70369466e4e882e113a54666194832b232f144c03b8220a32713a40229192a1a343440d147758eea080a8cac09b0a860df28c9d18304054646331918f8bc618828c6c6e3108546168c280baa3172e1c1738b56a3130c9c195917ea1670c9c19590b29eb71764086918905321ddc082872f10323d6c09b518985c60b948c3c1371f9e180a8c2c71d0ea5460e3ab91818f4e0d2a8bfc0a1049d45f60ce8138a2f713f41aec05d06b945e62ee811307b145de101860310161d528bac5d90c0545ce194832b22e301ac10c516f8b1a16f28b6c31f0cde1fda829c1e120a545ae0fe81fb051d45a63808ffe8bd317b42f451678cde1a6287ac02f1f9243d28b2c72b026d458e2ac839aa18f035c86340a7814e02741cd511383c6034488984a48e2f1c5c1a4516186a2457e28b8370a2bb06543438470a21b1b9c886515b81b2036c0175159831219bc17a51578dce11ec25150cf83c60f0c86751558c66055c165515383d60cd2898c23d21693d4e0f580dd1ea644c28a8c4890349453e0a886290849299e1e08a66a29b08bc6b2514b89d20d328a3cd67046238da8a2ccad1bf608cc6ab4f5383d603747a980a1228e0a1c0fe914501ca3c6c36383070626095426480c32293056c017829f05ad451e1838313214145167a980a101ba0c1c18990a104aa12fc7b78f229e1302840fe8f08a28707640c5847d2097412c250507783b241da8a0c2e7029e18ac165513f99de09846b2513d99ca09846ab4b2ba27a2cac23e8ac2a27b11ec2448abca05b1484816513b82ce10d289cc47b14bd44de3369070a26b077c0bb4eab9ad23aac71d51338c52194208fc123023e073a852c1df214944c6761912f8d923c6a651c0e70b3a328a896c6c50d021a1475c84d2a2572e3c1e18a40a2531bc42b1866d08f61a62827c1e50f22413a5c9d129149a0f0c5c95129878e0f0451c51278b5203a41de47658eca2cb2892c7850f251d9e05082628ecb0f1c50142638a96094a0d5c58d047a098c3b287671e561e5c14081ab20a9448e7968280a2430794827507d8cea41f235dc23d04c61d943b38f2b0f2e0a0435d8eb0a1fb02dc66a5077831219d423e82f721fa069230dc4930cf60dfc831861b08da0e5c0e183dd0aea41dc1dc50cb8dca078c1e384852195447e0ea83c70de2121c865511d81a207541e1911ba1721c9639280f281cb03941098292a13b078c84e80f4a233011c064500582a2401425251098b52442288bc55304a9445633686988e731ce43bf5113875a1efe3df87eca22305440da510f890a077c886c4a1202b405434b47818f021b0a0d9c23d036541c63739070a2170d141a1846ea21303a41495107836203d2882c3bb1eca4092881c387032611ca880c37f220143ee87d81768f871d2c3e151018d8a1b2487fc47303862032841d083034943f63a1878aa10b06243379085034943ee39b87469e77158c1e386e71e9a405c3f686bf1e7543e626d834aa1ef08d42df50f5848e3b0a879c31f0f061c5417a8149052e0b5a878c18b08b143be0e18472a04b03a481250ed817643ae39087a8a1d3400c04650e7a02a1282872c37f0731438e0e18102a1c31cdc3ca8330a0c719ec83150df8afa172a1b1c36307713f9e0ec812f1fce3e7286ec73f03493c3e0f28f0ea113094c12785552111332e3ec87ea99470d8c1de4c979996325c1138ca2a1b73d941cb50d9825e068286bc7df0fd143561e68454a1a73ac40d290d18e861e62867c0d101e51dd684f834c8e1b1be42be8efc829b1f543f384a4829705340a582990eea1c32866c14f02ed) (ReplayFast.packedGroup 6 0x76485c50638922418a7aec3391eb91dce0fa8772a4af012c79c476784de1d9a920c12915ed48ee06f8ffa9833002c60c522f836e070c080520183f2355a8ffc4db10611dd627483fd0ee947be272834ca383428412751bd8706038c1dc51818a0a141c36f50178912405a8bec0a1013a3b0a3dfc4a30f7e0eba8b0c6d50da217c47d3514d8a9a0e32869c54509d6134a038c071039d3f5611a914c9efb30141128bb89edb126c06f81ce9e9307740b948ab88fa1282454c8a91156134a79ec5a109a51c9606783c70e4a3d32634c1d90dea434a629c5e50c41309e0508254983f1b2436886b4983b1bfc7ff4aed8b16481256fcadf07822bb2523c18b182928de51b83c1148d306e7d690d7093d305e0ec81a2982b07640d24c1383ae4102608c0d101aa1c6c05d4bd1a4022f42606c6ed2265302e6379215184d30262ec82989807043c8e04be780122d625e5c41309292e7608785dd16b20b8c14c48138faa20923fec2b723462fc23bbc6ed22850dde5c683c3147d002e0058af717d208c4605400b8eee307400581c5181a136c5f3849716b205ac1bb8f71173a305a1bbc77706ee30723bbc00b038a303440984db069a1e944058c69182a2f9c2eb8b590c0605ac629400b8016306c0e28c07181a204c26d834d0f3e3cf460b8c69182a104c60e85d7183e30443d581050db607341ca8bcb182602541d2837b0a6a150c601826d0eee0a4c128477797ce0bc417c829b1811002e6348c15038a301c606881309b60d343cf8f3d182e104c60e85d7183e3044383833b094e14e43fa800b0eee1ff260fcc070676129c90a838f1806307c60d4f3d98d204a423b841b06ef07146038c0d1026136c1a6879f0f961eac6348c1517ce3cf4608844d07b612c43bb83769e7b07146348c15181a204c60384db069a1e7c3d487311e7a0cec25392150726300c60d8c1f0bba0ac46044f3d97ce45f45e54c69981a12645f381c509b6204c63491ff1eda30742e88fd516b2191c8f34c69869a1e9440587a90e62126424b83451e7a3024204840b182e30742ec8c6897cf126424b810f021a30548fc8c089027010c0228af717d11dde1d28c1289a307c44098f490ee507161f684d123fe07143bb83f7046231723bbc1c504623162268cc37038a010426e83ed0252126424b840117ce30741a28f3d07ca3db462b8107003e13042e884d105320afc10f44d1a3021dda0e2c51722c207141f681290392126436b84971efa30342688c649efb0fb409481c909321b5c24b840117ce3074268c3451e7a3db47be82d709823dba0e2d16107da04a436d81c9038a1b5c8ff8bfd182a07e427a84d118ba08d45e251618252301c1fb83f917ee3034633916109ea07e41e586db0392071436b84d1809601ac159820b05ae049c26890f504313df636584990dae3df433384489e8700941c64c698fc2318e244860498b7126424b922e98a7191c7b84c079872126c24c8f83180d303e3cf834c978704140fb87f5053614d48f74bb780860d343cf8105021a0a648a08b58973b185424a44a789fe13f462d84a7176e482c5ce8bc3181e314c631810f07ee46f2629c499093630547c18c68981f49645ee4b9d976e482c27f84fd18b6129c257836b18d249645ce8c0f18a63d0c91d864d1faa318a7a1cbb709fa13fc62d82b324ad314e1fb8c62981f010c6314bb789fe13f462d9259173a2edc60781c90dae0b5c27c8f6f24b22e7427e84ff18b62edc629810d17863d0c25383ed237a318a7a1d25924ba490492d86cb0dae145c7b882b70ccd2ede27f84a709f2126424b849b1f063d0c1b58c09176e007c086816d18c62d641fb83ed07ca305292ec4ff09fa08c462d525b83921b5c16b84fd09fe13e47be836b1ede303a5e1c49909362f0c7c18bb6a4b313fc27e8c5b02522bdc92bc231248149560228fd498b7126424d8c5b1f06302a920c49909364902929c0a104a5491e62491a3846230ca3e7c1810f9d307e0fa84d723452bde15a8bdc8ea71d4c57b4ba9881647fa20cc41924992c761e18b1c8ea711f45d44419883248543a9825b183d1d4e01e8c4909ba1d4c3d4834b186d1d4e6248759246d106690b8bdd249a494c01e8c4909ba07c461d8c4b04c23b8429c92430ea60fb420c9246a4a7105424b91f6a4a30e94032524f857631e2926cbdd24970ad45f85233a4661e82924c41517b9491e19e87510eae1e9c1a68c6518ce318c2eb87f48ea7125c3a988010ad61a2c24a52458a960952921c4112405490627f84fd17d23e0c5fc4be383ca1bd41988bd99e1a36e25cec499093613fc27e8bd91f062f8a3e1cb9d08fa2ba21d6c7c3075948fe1e180d12139318e24c849b09fe13f46068f8318c548f61a88370a477126424d8c1d1f0631aa91cc54b0b0d429e37890a6a46f137401e8202a46b11348e852338e12148a8fdc34923f61ea2918c8270ff10196032850306b548be1f28f6d003e13047a1522d83be48ae37684a124533e7c32a52278bae3fd2768c5d90c091f3e20a8f708f9b0bbc76840038a721f343e787b90f4a0df4001834ea44b12dc12a522380da3d0a910c4e1068d487e3cf83469da73b4c1be41338e6204ca90ec70f0f49486e0868136a4330f045cd520fa41e04da90bc0b107312bae24b8aeb08fa2e7a773c4e11dcd485624b849b242702b42aa838ca423))) (q (q (ReplayFast.packedGroup 6 0x4eb62708f3ea757375c12e8d72a7531b4436492718c3e49c29d3cd5f04c233a2268c25d09a113de30e84f6a74b35946e7825d1c6d4e8e6e1825d1ab137166ad825d1b894e863789028a73f06248ec478985ce2d4a3b6c7890eda4312329c6ef0ca60cc29cec23d21894cae18790a092a34cac4a84b85951a2e1456b539b831611f460b539988fa3e229b6c6d10daa4cb2995d36d05da4caa5a6c18b03122d329cbc6f30b793d9e7b38d26a72b1434269480f901e16ea9c9c1e527231bd42528f0d22414e3e37985baa71b1b2436a938b8c2a199a9c4c37f07714e1e37985bb102e41529c2d3670be14a8e1b892a308914a9e05f92a6a7070d441e593818c5210829bfc0c507354df6336818b09061162794d0b91e5242d24a8c95111654a8e28592a2a5bf061c96f537b891e1ad28e4c5fd090a4432329d1c90ca54a7e2bf8278a00b062c802513382a24a7c899537988fa292a3f1c48b0fc53dde3718f76a6774cec85a53778ab242129bac1dd03a6278a56ac47b15a949be376862924dd4dce09283e8a6e318ac1709286a3374dc48cd82ed05ce284a9b8ca3113b60b7c50b536f854217c29b6d32b05c222624a8c98505be2542873c48921cd4dae3798330a6d3131426585aaa6130d0498453678236051a9b2d2b915554d8e2148370a6c3142c1b3530986864c249afc0df07714a1e3779286a6bb036c03c52bd94fa0b84546518ba57a462a9adc1e503b2077c52a5359805a134a07dc1b901f54d5e06d816300f14d4e25a9352970b04bc5bd4adb95b611f45c2530b83724c2a13cc1fd03f209e29aac0c501fd4d4e25b85aaa613130c984409f813e02740e7535180260054075534f8a9e094a9a6c371087a0d9a9a5c0a9039d4d262438be2a63f056498f802ea0371fac1e5901aa68f0ab4182534582ae4cda9a1c04d01fd4d060128146a1c706dc871533f83fa07fc4be928b12ad4c460dc9310a67b0dbc2e4533b9d66459a93ad27511554ce61c880fea6630654998533788fa062c76a5335868a45744e052c589124b148a853338a9e0942998c48d1e254cbe027856ca65b183c2f84fb1825e3ec2995c8a105ce250a994cf7906e14c9e36a8167264e44ec1a08f6103f607fc16d53278b46169c36a834525de3d840fd82daa64b0a8498947398e724552991c20f22a91ce639c9134a643456c7eb531f827a0612987c6d10d924c3a98ec1e307861292987c477261d4c6e0eb883523924bda98cc3950b914c5e26084c70b554a760e983310f2a1e6439b874325394c56797820b009603fa989c2d705aa058c10e5311838e0402987c57b0d694c362bd85c8a617071c0815309899216aa89cc1df22714c1e2a28586a60b142c1b8530383f607fc16a53018a9e494a7cfcf9f0ca54bfe0e984a10fd61fa439b873f253b4a740b952fda2da19bc4198696a5f7141429952f98d9249da79ec5a51e794bde37185fd0ca14bd60ca831aa5e701340a352f1872a03fa977c1ff068a17bc26948919122224c26952ed9216243426952eb85420b5a974c2e124d94b9e15090909fd3077c0978fe91f39195e0fe81fb24d5194e32b86b90ca54b960ec89e2a5c7124423952e1811603fa83bc23d20ed4b7e1e58474a5bb02941294ef79dee44d296dc2ed106948f603d923ca1cf439c8b352d98a5a4b4296bc52d0b913fbe83a8feea5ab0f3474d503983be44e42fe86bd221d05be81c816ea5a71bb425252d18af21722967c29d1dbd4b360b382daa59741d49448370a593055c2124faf9f5e128a963c3c7078227e2962cf2709414b0e36486d50ccd1e0619086330f024552960c6e7090a128295fcfe715ad4af617682df16c54aee77b8176a57312245f152b7829e429295ac1d920814ace239846d03223da2958c629084d4abe37884a4896712cc30252ad9f060dc2955c04506994aa608b8168a54f030c0ad52a58c560b9c32a45b98de216e425252a386be16aa950c121039d4a7e7678176a107059c16c45cf8b9e45520d4c18b210644520bcc2f9057905d60bc81a902e94a760d681a29e6b10048e9428d9f063cd4146529b85ca2d5a94cc2ef15194a5e039821ea52b0c1c12a529383ba4262948c09f01914a3e24886b4a51b1a2c302528b832a0c12944c07704392dc61e18b70a50f0cc48e48654a50b18ac0a78ffca5071bb40ef84a4a41b004c90652819dca0d3a93fc0391dcd43060f290c0a4fb00d4649527b85fa095293cc0df1fad03ee0e380faa1831bd48608fcaa4ef07ac78d52758cea401a939c025019149c624986b4a4df48a4252526d8c561952804d0091db92c6e1e18b1aa46348c432a480f904e203a935c0dd051916e63f688110b7149a614385aaa4cf010c20085d91fe949960a890a4a4c71764086829aa4c314e477341398272003405e51f1821a30225d4cba923e143d68b590f4a25b1b44896500583be40123b1c25f0ec50aa626682a8a36713648d94c1b88f2306a92fc03f069544e63719138a26f11ec89b51138786444a92ed13f1c6d45460ec9150a21f1b9c887508b8de6422a847c1e1211d3b2e8b98ecaa1a7141486948ab83b222aa392c1e30e49291e23e8a4698070fcc601525b89b63f8a776c4d71dd94676191919ca127078c849502f890240ba81bc1db206d3e1e2408f8690871bb442152598e023c6a8f0c04523c142fe0eb90bea173) (ReplayFast.packedGroup 6 0x1a2c6fe8def1bfe13848ea82ad056a377c68e85d91dba100490e44d183a2020c0458d0f03a2020c36886c90db63b2c0fd8ca506de0dac72e808701160c5436a831909a20ab47e391b905ad134636886c90d6a397c2d182870a1a07ec34584f7198620fc2688409198d330e6fe8cc307223ab2652c5850af607446e88e5d194a074472e861d25f6187c041808b062a1b546878449210620dc8eacdfb1aae089c6cb4e5d86de4e32652cca50a0a4002652c1d106d647546e88545010e020c04583150daa4c4491383ed0d660e642c08343194a20dc9818e5c994b37bc6fd8d5719ca474c113825b1b2e32946e052278da21b542248435068a1acc9b382bd03fe17bc0929373220600ba8eac1d11ba21514043808301160c5436a836b072602fc18782551d5a20dc41f930322913ab66f78df11aae37046fa8df3239a150c04d83a51af5374602591a099e33ab46dd8dd104b633c2687c6150da21b6c3648d0f1d9546e69539310a0572b4c23e8b789f1f3d941cc4ea180d6397a67fc3f919fd351675083f71a89343e8158e5e9a17342c9a98d0e9a170fd42008d0a992f13940218401192d3d9e9e28f671f1d4686279820aa07f40fc69783fb1a3d40fe1ff83fd1c1d40ae30e860f0c3e4c9c2244f8d8a1a086a40bc81726d53d06378902b0b79397616c92eb2729376689d84489b6b14349344d4f825e4a72661cdc11aae339429d9060994b0a1c9db4c99994a35dc6a78c98994b330c6a782231949330e66182251b69353e11782291a9d33ee6bb8cfb04b637626ddcead04ba374240bc817271d36de82a8817272d363604d91a083a3074407f4d37957e34ce1e08ab69a6308bc1128db6992f40fc1a54b1996420f0458c4c8f89ca36320e8c0c503a1322e6988d3707ea34ca0e8c1d11916172429892d71e5e4c2c18a80ed0daa323c9de82d9106e05ac7d483690572325a666c2eb05ca2c0264bccc5192e33341118d85845e326a666cc9127663aba64bcd4b195d323e0e88c8b25ae4c2c2e4859f0daa361497587b6991715ec0e8c0c503a12f9e08783f716b1134636886d50a1a087c72f936f1ec107466dd86b11b760e4406180bf17ce4ea40e88f2f0d160c3c2688c8f0a0a0da49af8c8b260216ac9de8535192e326c1118c90992f3d041148d46991f1b2436a866706e20d040e88f2f17ce4ea405f80c31b760e4426883150daa323c9808ccd192e397415782d5277a20dc09e93209cbb39748078cbf197a32446578ca7191232cc2da91b8991f0c3c645c0dd2141134618a84770d1603b436a850d269e323c28b853306d2111c21d935f198a4c2c9ad8f8d275e13441f3827b1cbe16ac02a8535244e322c65e91d51921489e7a08d591a0a355c0b68eae9e8300dc1178f411b824f3c6fe4f8d855e051c16b801f043d323e2868371191e4b2a6ddcbe703a21b4436486d50d6a0c5415882b90c2a4bec6dd4ccd8996008466692a29b17138426d8d8a9edb137427184e91cf9397e286821c999f38ec2008d2c999b0dc4285927926992f9e5f386dd21c64c2c0818f6d01ba4c246674be797ce07441c98f2f199a4c24667935f06d24f0a72eccbb27923592667c545262e16ac9b490d3260933360dd80bf26552f9e0e88395017e151479786d10db61b2436a850d269e2f9c871930b05163fba5f3c50d0186074407681e717ce4a24647c5a9191d2f9e28683710a66191c30a844117ce331e977936705792f9e28681fb17ce0abc0a3936d26b12f9e6628be7192232bc65f8c89196e33340229226998b3e3427384e91c1d2f9e6628d051ab234345f38d56998b00dc7a0822f1a3a37dc64692271bfd323e28681fb0da21b541a0828d1d6e3d8421482a12659074618c81d0991b323420083f71cbd323672e83f91cb1322e6628c8b191a0fd46474cc5998a10041fb8cce998b331c1fc8cc4a6a70fdc6c441d18daa1b2430e81d109de199c15682b5062a36ee6dd837097cf00e41a687a90e3205b45f34dbba6163ea416b8eb7106e10466cb8cad045a37ea0e8c6c90da218742c086b509ee4f340e8852f0daa10549858dbb03ce10445c2c435089107469e685810d921b4430e86b51b7607440f38b8526a60e449af4b8589ee145c25b830f184e1b24368861d0d6a11dc18a84d50d1609ec2d48391275213462688d5f1ab634146ac8d5d1ad20e942008f8916dd1346268804527a24f4c200834d0f521e943ac880b0406181c30293b90ba64a1c5c283c116dd4f4e0228d2d1a46346429c93cea7a3011471d8dd30a764f3e12e8ee6a79b16041b484f6a3ab475465753cb84ba34625f3cbe7010113467068e031c1e370c2688d1e882301342089366a787403c65d93c31921403e9e5900f1a8d4f2e11993c9844a368a9e3ccbb046232429e2cf8f07f2100470353c38466089c64d53c18bae18126bdc7b506f534266bd8d0907f2360a9dfccbd1922097465351b98082097420091b8a50f0bac94351d5a3aa329a9decd97195a08946ab53bb993632441118caca773389412e8dc89e0314843294dbba616438c36e81031eda03749a94d4d8c3a35326c2c6dd0da21b6c36a8fc51e0135363078fa6992f325c6c2822d046635326c2cd85044a36ea53cc2e114f14ede2a7830f04a14d3e143934e9b8f14e46e353b5808610047fa53b380ba016c6cd53b18bde4dca9d7c6b10579)) (q (ReplayFast.packedGroup 6 0x18e483d4257849e038c12b53ed85be43329d0c25b2325460e01f84e123063b82108c10503e6176408687f50e0a08446045345816215641ce50c9893243228c3c6f90af63bf28a8c0b122a118c62f482aa8c5f1e0c244866f031242d48b691671e06454431786310ec542162eb810f230d304e0588c12a09b462c554504992e60bac4cc411b8092046a7cdc6eb0f2a1e5c41388112742195254ec321029e1d2a54cc6e90316120c8ec4a578c7a0a8416d445b8946435c22d41b3862a06ca452c1650fda127a0d9d0490366275c1898a6914ae02dc54c8a9b114a2a7437f8a9f223a3e6c549504995322a6c452853115392a66a1a81b31532275a452c1b313ae229454d831314d22a6652b904d286d229645281b313ae295c1898a69016e075454c8a9301a203cc4528a570366275c0ea81650fda4b4a54cc701114a06cc4eb8a57062629a405b81d50dda4b4c3f68165217629c482f8ecd153215642bd847d03522a7a542c6ed2689229e114822d0ca922960d989d714ae0c4c53480b703aa0c9445288a720922a7c371943f15361c0424483c31526126c2ce8ecd25b217342ac85710a4e42140d484d3150a2a6434085e727d950fe0d983c713ad41260d989d7209250f61e38a9aa0931beca1e9049152550f60d983c313ad50ee9849000a8730d7c9af41b3836650de18a8a9e836706cca1ac31314d106cea198a9b0ac6295c3728f5314e21634183848903662a12a19c70124ed50c67c687b70b99376e12f8ddaa697093c052934aa85f0bac7e5542d844608946564d859b0a365a814c58d0de24e5c1e39028a8571bc49cb83c72185322e6468c8aa8534ec489d5427879a453a0bac17521c30774870526d822649b2a12c6d528473a8416c53b383ba4eca954d2a9039d43ae87580b8a8430e649c683a09d47138426d84e51d45323e26d8c8ea5330bac94c541f95520ba45c3541d897e12dc299541b874a35eaa0cc4c3097614caa0bc4c5097a14ca9b4c1fd26d14a86194815f2542505631c82d6a8270a7c169541185ba083c6cb540f868e3f4c8d9540d80a23ce2a05c1f501261c12a04c7a3100246ea876d0ed106135ee6bd91cca80f043c1fc94058bae0f6aa01c48903b24432786d3971e1a4daa878c48121e11f7e0dc8f1a8d731ae435b83cd084a11643ebc7df0fad169e19585a70dbd50067d385cca097076482553ff8922440a9f7c19327dd4f4e02393d2a7fb1e6c75853fb8dfa1be431053e588920d7c9f253ed86fe0edc9f6880ca7cb4f941de53f986fe0d7c87750ff86fe43fa9fbc1bb24b14fd61bf8396a7e713b431053e986864fa23e3c34309e21f1a9f8c5310b994fbe0c8802ea7db070c1da8474a7d70d842d283bca7d30e0426953e7876e0ee436a93e5838e10d2877c3b707721b448775095832a4252341c49108d919fe33f868309a54f8e2ce880ca7c30e4c07f53df81be0ef29eec0190056051a9a0c01526814f6e02780c8a7b3023c06447c78a92134a3d7c7c70f5d4f5e3da834aa7ab007c0a353d3814600ba9e8c09d0146203208dc11b005d4cce383917aa4db177414c51778a720df288bc6f10945095e999825710191d76107926d046e1d7441647cd865218e436f452b83b601fc3e645258a5614942694ea79d4e088217fc2ff222d17ae273917681c30074070821f1d91179e2f585e70dbd18ee31d86df0bd610d29e7c509043d3ace75982f6a79b1f1c3d153c98bc2177c36f503383aa02dc0d250238a6217123d8c6fd1df9176e06b90228b671bd40f283310f2a209c31486550f321fbc25293b302a240cc17686290dea079418e83c10b662f8c19887950f221cdc3ec87f71e924ac48a785db089e043c02e87b0a0670bb481946358c6e18d426953b785d24eda9e2c6290ca94ede03f9033a26a40cc7e553b382a218a437783310f2a1cdc3ec88271e92453c1fc8650a563054495846778a5219da9cbc6f1272d19de2978676a75b0d7c89353a98dd60f1c9cb87eb0fda209c408864f27431b042df539783c60f1c252539585da3f2a9c7c20f059539768ea8e5d046208ac6a3538d8a920e329bac50f0dbd4dce0778cf2a6db37e46fe86931bfd45ae8b5802f1f9201ac149536983f60a529acc1e11b6d4d4e1a1839ea65b078475851c389e2470c2c3532b8686132425d8587072d4c9e2f183e2a643381471083fd1a4935166a28e7ea07f40fc7048e35080234a298bc3fd1c0d4c2625a84bf0b0d38ae7158e0b07ee34aa982ce091c520fdc69441a983aa02dc0d452eb8a8e161a973c6d10d8a171a96bc5270a5a19da965c6d10d8a172a7dcc1291f711ff63fe8c4882771bf42e641358276001409a52078de2076490352a3850e3a8294ec6f10dce2e22944c48708f22bba6e7c25b1b9d3b8e23c8ee29b6b153c6da4d8b89d2362a93cc559275949a60ed9374a44f18f497551b98c7a4b9a841c6432105427e2899288982302446084b9d87ee2e723a7c1f70e9d052e0a7814a9d5b4e849574e5d9b46088c6b24d0f8d5e0af2663d31105b1330e17482eb153920fe6fe8def19ca355c270883f213e3b82652c2611aa520fe1a591cd007e335a27bc56509a33b941a341d183a2397404583150daa134441f84f70c3a13440e8836f010e0c6410591d489ef13440e88ca506de397404583150daa13dc41fc837107e4c0c8dc82d889ef) (ReplayFast.packedGroup 6 0x21c468a8959119e075423b81a9123a033c05888a501e53456110898911e715ec4794c118af60d0c4844959878e0f0c4c1823b12e5088611088ce9287077c96048f386860e5a317c943029e2282110c62f044226143719071035224741918343068a076424484a10fce1fbc3fd916d292918be0d4891d06820d0c2c48595076e25ca110c8f30dce0884317897f087225ec0d4891d06464cdc0a88445114123ce0d4891d06820d0c06780d710e24d7c4b9462f844210e44bd84890dce06a448e832306820d0c1a29095091a2564236910b03121b440e183bf12e6035c2228f591141088624481d90dce06a401184c306860d144bc862f212a25640c4866f094244343f387e90f061cfc8ac87e3182e0a5c450812907f210047e18e590442250c1608d148c5f25e44bf84a3087625ea251c48903b21b9c81790d7094108ee1a08343291106a625181a91ea6262447989590cde233c0c4823b13061b94a4889730b16213413d8337222a09640ec84890782445c7d787e70fd21e0c8b6873f103a456431190410c5e043401d8943182243ca88ac4a303523d4c18d88f3894606a47a989890476260c37288cf097613241a18345212a25fc0c58483061a23cc2c38563222a20e43a1839b0162305286cc559293508ee0d484a31ea6233c0ec9047047626241a18345286e26147bb87e70f06436485a897f212a256286cc1d91eee1fa440e84890dce0d0c3bb80b128314086a4e94ab11c9128e0d484a30df649da251d49f119e11f40ec84a3292225cc79dc5590af6260c2c583c11e81128e1a184a312f2242624983968947408405888cf090e0764a48897306860e5c248897f148e1cfc3f48a77130a50dc4c183c1222d06a60d494af1212128a45fc0c919e1128e86c8315094611dc47288df06263cec45f51298ac6429a86cc0290992167c1899259060e06eca534f51862622fa484c1a9295e3d44189890895db07a40ae946505ad242625190d9122211dca4888f701a207541e190b90fda059407a807f112645a44848aed0a42111c48650d9894652447e380b70052006c06481d508ee132486c899d0dce0c1c12a895d26ee33c286cc0b7078633a2843c8ad212a2272810c34307353d4618a81a8910b4084523487fa10e4362251c4a3110a3d4425188850e0200a4264830704aa409c0dd8f1a8947216c0ec949110ea11dc37883c109461f9c3f487dd0e7e207490388870626217ca5f886b068a0d0c84a887f225252e2a5fc6f103b211dc0c481a3297a222c248849310fe21e40978fad10ae10fc43d54bd8ac6459aa5dc867227621ea903c47710b6524443a83c10b16148490354b98616222aa5bc6ed093952d642b885b1fd2110443c54b3890e216aa58c6ed0de2270aa57c1a90052006ca40831301913d463808f50a95b231c89d88d6a95711f44e054a98dd6148429554a784aa3b0aa52c343068a47a2a51c58b214d52866df8ce304b63552a4ec48908f6236aa47c489090a2352a0cd163222941c61a083450c5618a44a1913b12f506a6a0c8871292225cc1a183c320e20e5c2ac857f0af623cc4c488cf091206a2838d49112e621c4a0c83c308ee523c2ac857f0af623cc4c488cf0353078c37384a30fd21cfc1a18345206606a4838818712fe19a423a549b81620e6a811c6fd2045523ea48897310e250641a188cf291e0e6c38680b1223a2622a49c49312f1523e014801b068603241cd43cf8e0a054c1e78424a83352444b9898310e252744c4949329365064a47549da93a527e341897ea93b260c438949112e65274a478443088e25e44c284790a422bb2a0cc34106e2111ca0c549d930652444b983c501a25262a4dc98310e252444b983c501a201eca4cc1e301ea525e0b287ed272d1a0e1a183450cf61a0aa48c5a9292152564ac866d212a25faa49c0d1078a078c07a81650fda42e4467549186820d0c07483bea91f21c403f88a0a91b14c41b8548b847a521aa44c59d076d521e8678723218952161a08345029e0544a3f4ec181d23b02a41c29d282952061a18398a8ff251c89d89a2a8fb18e416b81b9066951ee75b9108a8f30bbc1758a90a0cb06348325477802e00540cb54738926106a234c6df08d251caa3ac4f128c54f369e683c8a8e7179c1f45471890e412aa37c491071941c624481d920e151b6234841a8a8b15142a386dea8d7053c1739134a8d30f1c4f554678b0615dc26954658d8e3c6aa31cf6109a6152c761546189e2178c9fd545f95ce2dec95c8ba2a8bb1b142f84f6d88ba12526c5c5450a96414258dcb1b140136062f183e88717038c1c546139eda362c6c084d71afd1826304861309a5516e24a83a0a8031bf4a00544f8a96513aa2cc4e52349515e021834aa8ab176414d54538df21732545c26724a506ce0d98a8aa8a31b1c36a85cca89f491412880a505250e2e1c5880ca89b152c1378586a897427c75b90251dbe3e0aa24c3c315294aee0a892bb25613bde17781511dee4ac2a23c0dd05254f8e06f93e2a88b19c487854438a9609bc61354378dfa14c47f852d383c64b4a7eec57b0df23f7294bc15d252d3f7e7ef8134a59b190c966517b88ba4ec2730c35f27bd376e71d8cf304be374a67ece611bb633f219fc05d067e1c1c38283d722f5103e2079436a88313d4105543f843e1edc0378ec2a86f178c22e83e8a86b)))) (q (q (q (ReplayFast.packedGroup 6 0x17c24790f3115a223c30f818b0dda11f40d0908700be0d0c1a28493083604a490b8ec6a10f0d041a1935f114630441e088b08343123c456888f22161fa439f81d908fa062c30f834510ae421c88681a0a10f133425d84c909860d0c05880b71122124c843510b8dda22aa879c05f222a1cdc3ca90f322161bbc8e3511580be187c0a8834521e6442c7a4910d825251ca885d0d700bd43ce17690d7862a0552247c48f2949434642b862f1145430e2c6858b112e524445150878b0a0e7a7e1c341068a18a47e15071819236ea835cdc11aae09746fe502f83c650aa80fc23b13853ee60a88f489b7737046ab825b19c933262448f88925f0c4c0aa490185d64ae202fc44300bd21c64438999019e21c21dfc8a302a2263a0b9c343068a421a02fcdbb077e05cc02f8cc91f7206a40aa84890dce076425087e70f06407c497830712ca44c41898900a03f122437381d909421fa439f8345091a106c8858129030e068a7dcc4890dce076425087e90e7e0d0c1a292b905da26f484a848d12d63ee420d494586820d144a2913b131d3aa61a08345297536ee1df817309121b9c0ec84a10fd21cfc02f8dbb199222b26ddc343068a4254246889d0836062409481a2999319b442680b109121b9c0ec84a10fd220741a191630d312136373914282e7223c47081df077e1b9c1a08343068a05cc39987370faa1fac94184a108ee3ceca4e9095221611b487788cb03821b3c469916d086a0e9c95888d682e70efc02f8341068a213489d82ef03be1b9c1a083451e76235c0a8913502e601ec094841b08ee12843f58827181b457c32a484d909a0b9c463484d83be1b9c1a28c0d083611dc25087eb104e2134a3588c6981b04a40b9814f118d15ae2b592a4909b1df43738f3b118e19542b5c22d22810efe1df8cc906860d142b5818b0312270435cd09512dd15ae45b81df13961bb41df847709421fcc3cd87e7116e1ae44e581df0ad624ec9ca81a88ad70c8c38a80cf01ae36ea1dfc8b71396017c1a2841b025223941df87e90e7e15aca4046b986820d140a8814f0d7115ae472884d03be02c42b581a0909b061c0c5910b138115ae05888e52042442c0c3819e877f1bb40ef834106860d14455928313824cd4885846d12de43bc0c381c10d9e19a418f899d072e0e6421a931d0782510c4dc888b138e054431490471eb224ea02fc3bf139622dc2f988e508261bb40ef8341068a017c0d4815512760c8c606882b0ca20b9c4aa913b137205442b587e7109a4cdc06580cf01ae222c4ce8ea924ed213619189c1109a442c93b81871116033c38a456ba50615ac189932a981b1bb40ef834106860d143f788ab1382442c23690ef030e0704367899d233a10d40a889b88ca31bb41a083450ca1017e37681df06820d14176805f0ca319446068fc38c561ae21dfc413077d3ebe0628398922b0d041a28915227624aa79dc341068a18a431594ac877f17cc79d86e706820d0c1a28489293a223c4709095221611b40ef88cb030e07040e186cf0cd21b4418f83bf086a234c46b81510c523d6446181a925b60bb48ee4f598b2a473a79dcf5902aa0d0c1a28f3b0cd219bc336846d060e25927acc343068a07946dc910d0fd21fcc334866d103a1e6c23688ad25b6260c4de4f4d8cda1a5a79dd403221a077c4474e998352225a6ddc88b0c5e267268ac6f30b7d332624988e49827524449449898476271a4c2d0d12659260e33686e90d2d25fe892915892f70114274901f2469208627285d924da1de441091b492f318e416a4973835224a23dac3a524be1ed48f249598dce4cda48ec6e72589233e0e89050914b4ccc3cf48a19826055243fc58d0b162664438d491126d21361a183450d8a1bec23689c08f7f138412f85671dca20c22e3c5170b8d1ae64aa913b137115ae11d870124ee0c5444583c313390cfe2ac8dba8443097c1214155867e08844c481a9123a0c8c1a1862f12e6035c42687bf119e076479d8155072e0e6c4bd8493016210f42b5897910fe22820aac7bf02aa1f9c35c47bf8442262434187bf12fd1ae643888a102a20cfc317884d04422624341897f12e60d0c79d84a1072e1ae4a49487184422624341897f0886111c4bc898508f229da0aac33f0c5e21340d4891d12e6035c19181550e2a0544450484d84422624341897f0316233a0aac7dd0faa08844c48023067e18bc341897f035224744b980d701da0c8c261816b01164d3428b8443088e25e44c290710dda0f3423c93811e763e844679337068a06b40aa8457074a3a6426f87ff99923abc738462f86820d0c9af456b86820d1489d843d0c5d0cfe11089890ad652944bf833f016206a44528983123a21c439287bf88fa233a2b5c33f016222944c188710352247423b8724867f22944c18871035224742b584770e4a08844c4833f092225fa19fc871035222944c1895903c624742c684771e820cfc3788f4d2186088490284d70f761f9c795883d09fe3d5429d87dd109a0cdc77788cf0ce23c5a2b5c87112b2078c0d4891d114a260c2c693530ab2429a19fc87112b2078c45289830de206a448e858d019e08844c4884d066e11dc7a08f4d240a1efc3f387ed2186135c27e8f2b0f7a1f740b28f5520d603d4049854300663bbc2b5849109261ffc467897f12f20cfca2248a5844226241a1857b0736) (ReplayFast.packedGroup 6 0x18840c6822106820d0c1a2909521de25bc4ae85fd1ccd1e3626684bb00be18840c6834106860d143c68e67092a42544ae886b8c5e08ec43583c712d11e3602f818d04420d0c1a285fd10a625ba3b8c4cd0976017c310818d04420d0c1a2878d1cd639bc2fe83f112de1dc4429d0950929192e315864a8f1b133425d805f0c421e3443883fb10a521c63c684cd0976017c3108343068a3a4c1f78853892a1dc23c6c4cd0976017c310818d044200b400d834106860d1484a896f119617f42458e9307ee34f40ec8147030210f41b889630a2e18a47d0477186860d147368e9107ea3a523a5c343068a39a41fa8e8c8d870d1471a8e2907ea38222e3c341068a258c89d893e834f0bac78041a583a2172a0c6c1a50442063402f88d50bfa523c371866f0b8e472434b81a71d65171e0d28221031a017c46a85c70352230c0aa823d1ea1192e17391388b8f19bc0f291c88a3b5244317823b125221e44d693970b1a401a0c6c1a5031a23920d2c64b0a3a0634110805f1362121c0ec86ed09421fa439f83450fce1fcc3cd85c70cd20d0c33a89c108ea07040c481a503463ec409488b71f52222c49780b71221192e110818d0a3a0764376805f1362121c25087f30f3650ba2e3c6ed1f860c7c3fb85c7127650bc0d445c78b2a16344c4899c8a3b017ca4781d90b8e147402f898d07a20884371864b125206a49fe82210dc61fcc250464b8cde062418f83430b2a1b0c4048745103a069486c91668b8f171c28e83d104421b8c3378189063e017c19b94910c5e08ec4948879135a0754067858d1daa1b0c97e87450ee21e342fd81a51f6e3d541419159012600ec0848241042245922e3c51d07a20884371866f03120c7c02f81d3290a171c4948f59131a3b5431780cf10f1171e11081a905da2f8a2dcc66f2805147633782210bfa500a0c6c6830319127637782ed1a9d0f46110805f06820d142dc418d844206341e886ed068615ec1cd83970162236c23b818920950f460c6857b0442017c1a186ed07a223541cd848f8162450a1e8c47904423b8c376823b0af619d437c831f06820d141e88f3b11a6235c89d88c7091e06a446185950fee1f9c53b81df087a223a247c6ed1b721fac3f388270fee4ba42c485c687a311e4110910b0fd21cfc2bd83430a390636110805f06820d0c1a294b1031a26b44dd8ee308f226cc89d894f07a212740d489330b2a4f9c4cb43d186820d1477189b32276253c315831f24ea237a0c6c05f031a269446d8fc121ad0636a58822100be06341e8862f091e162c2c6898d12423b8c23c81a9128a12761708be2891f52c4110805f06820d14247849d0b7318a4315947e893b0c7c93a88d4891f52c40c683d1091e0f0433a831f044211e424e87e70fee3cec29081d9093a1fa439f83430b72156428ec31511420e6a247c62f063e088402f898d1dc62514315927511a50f4633a831f0442017c1a08343068a21e4771847910f63aa431583d10fee1f9ca5b83c127ce21d21e8c58b0b1a21d4a488862831b063433a831f0442017c0f183c7272e1f9c1e886291836123a1e8d3970fce088402f8341068a0f444d1913b128e18ac247c7f70b161634609898c87a34e5c3f387dd078e078c345847908b611641e8848f10a6147431587f70b1616344c79491125514769cb87ed10221f9c1e381e3066e21fc3fb85bd240a189c29c851d0c963bbc786902f03522452247d3970fe61f9c0f18341068a123c43f87f70c4610d40a4874b019e0344438487f8b161634438c94529222452247d3970fce078c31587f70b16163424781a905c23c32247c34106860d149f389208443017c4d783430442270ca58848f137a11e447987ed102221c4486893710fe221c39290d922dd21fe486893710e223cc3f688110fce3cac24789bd0442270c43f94b10c5e26642de90c50ab223f412f914311c1243611089c311e61fcc3cd81a920ae238247ec4cd09761324261834326fe4bb2438c22113860f1c43848f380be26bc24789bd08f20884a5889c3272e1274438c887078218bc4cc4855878e16f2247c8e10d06272c1a28343212a25ac11094b103b2062487390d92589088602f89af10aa0cdc1a183450b5a123c84a868312d6272c37388e103b23e740c487e721ce4b143c182212169123e02f89af068626f423c848f10e2272c373866d072e156445988390fde3e7447048b38dce1a62438c8f3091f26f424790d700be26bc23c8f88891f017c24a41a1868a39c42008e9a80bf017c0d08c11296106860d088fd110e123c98e9397203e2662247c1a1099a12ec26484c311662664247887125d9123e0d0848f035224dc47e8887205e407a459c7ed02ca068424781a9126e110c45988fd110e076c1e18871121a42ec05b88e090e3017c247831702a9123e47e81a112a221c44cc8887091e0f1c80f4951834223f444380d10786123e18e832d0342110c459805f091e26f41a083450dea43044a8913b136a401447050df83a2511a763c6f921bd23f676381a1088622cc0ef88fd27220552763c1a100be0d041a1935f13320f0460889c291fb0c5402f41a188860682456c6fb1ffd068621b81a100be133425d84c9098622a40ef88ad13660d0c24983970ab2161447e8ec7131e421e1e094a29d8f0d041a1949126be24ac817887a915b304402f41a18886)) (q (ReplayFast.packedGroup 6 0x3f142e4818d262209d472e445184d60bfa202c05f02aa1bfc0d48fc50fbe063211dc2b128f9054e31c84508053054c02f8341005214c422393288053017c223802910ae22c49cb83c703c61bc43f690b71022225ca4888a3080a162c87b41538052017c0a9851d11320b74247415382a6017c31c84c30c5e147411d86fd286e14c433382b126251476223805e847700a445188b103ca08ea0a9c15302a9123e8a98154880f017c1a0948c805300a402f9153080d11fe21d805e88a31bdc9c5402980520c4c203c2e902a9101606883c320224c72201c0b7047a337a1e8c4771f110eae156947c805305ac02f802900360ba41718f791f8e06a40aa8fc50dfe3c6c0dc818d0192219c46388eb21fa0dd6a168d8485c31e74391883c84770f0495787f30f364152110c31d0316476a0d0c47b1f11063631c82d882e71b9c2504153a2a6017e1108173031a017c176823a80bf0d141a1818d212a054c0b981df04421bb40b5805f0682235479d81a114ee1fac39b877d104e1954224913b118e4504116946a831b054c0c688ca82a70884376817302a6063402f82e112be3e7434187eb12ca1f641ba8fe905ce509c2e3437582e606340a781510b8d0b861a28343212a08840b9823b05da0b84110817305da017c4d2847d17c50cde317898c85c30884376817302d6017c1a083451f3a1fac4138fe91fce052403d8449086a188c606423b82a60c2c0aa417382a60c3c0b981530c5e03b4341818d0442017c1a0834512be232c4b2889d047625743768f9d087a022c3f587e712c60dc43ec87dd0c52145c2108f871f460d541d285ff0ffd05ce0a9868300be05cc0d089a508fa23520d0c479090e236a0b9c1530d0608840b981a10dda29dc7ce81e310b50686110805f134a442c46a4173834205cc11dc1530d06063402f895f12ca22741e6843d12c506863f4873f0fce1f743f587d902a61a0c0c6822100be05cc4af884b1196259444e86ed031643c421e84570d7a19c43398963084208ec0d08401273508ee41387d304420cdc3278407080613f426d8043201506862f982210dda1f6431484250292108420e88270fa6017c1a08343068a1014224812903420e9411d86551cee0dbc0c281bb03d20ee4824423b8be60d143268c8a82e70c3c0a9c23b05c20eac0d48341068a088423f83d106ea1214a5b87eb104e054c37684cd0976017c310818d0c9e4bdc28b82ed08a219b40b98e731d360dc41fb81811a7d1146110837508fe0f4424294b70dda054c80a43ab8476088423f83d106ea1214a5b87eb104e0eac17092f6875708ec110847f07a20dd424294b70fd6209c0a986ed099a12ec02f862105c2193c7e2822b1b790b861a0834522760634110805f0c4618a44b1829d2122112211dc22108fe0f441ba8485296e1fb440887eb104e063411d893f0c56192c97b889d05c206a40aa891922d225a4423831311dd08ee110847f07a20dd424294b70fd6209c1d5862b04764bda1d5c34506864254110847f07a20dd424294b70fd220740a986ed1e9a25321bac153044211fc1e88345068606344b79095138211e4a5b87eb104e194426684bb00be18841a0823b12aa44ec96a89b884770b8435c415384421bb411d83d108fe06341a08343068a17f42ff85f712de3f0c84a89c108f252dc3f587ef0fb21d2c1ba815312aa0c8424783f508a2398c1d587fa891f0d141a1818d12de425423f805f092a3a5a0a9c345068625bc84a89c1066e0d0489d829d13720f3474184251ca20d4c0a9874e84770f4423f84cd0976017c310818d06860d1411d8e731d360fbc74e848f10a62572247c05f06820d0c1a283b9076e070c3688475092908ee1e8847f031a08841a08343068a17f42ff874b12de267484a94910c5e08ec1db89c11276222c4e3858908f240bc39281e30f763d021e8c18d0442017c1a1834507a2257c4d890950dc62694336848f0b1e14744c6458f868611fc3b88e690ee211fc110805f13620d141a1818d12be42544d2847b296e1f9c33686e307a2123c3fb85910b1e214419b85fb00be11fc26684bb0c420d0c747477180be088423f89b1068a0d0c0c6895f212a269423d94b70dc61f9c33683d1091e1fdc2c8858f099a12ec310834107561dc4742822100be214419b85fb8bf617d43fa921e8ee30d0473146c38bf617d4804448f863a0c8c4b9447f831a088402f8343068a11fc4af89b1212a1b8c4d288d5092a123c1cc46b9860e055223fc47f0f1a0fdc36186b90ee2133425d805f0c420634110802d00360d041a18345092a4254465886b12ba0e9469d8147030210f41b889630a2e18a47d1478d8d86133425d805f0c421e32361c2210bfa0d141a1818d12de425402f84950d7311fc3b884cd0976017c310818d044200a41a08343068a21c41d286b90d8617f41fa840112de26746a0839926be0c3477a46c3899a12ec02f86210d720d143618e9e8d73063402f8343068a4084a4786b88d8711fc26684bb00be18841f786c290e30d041a2887107f60fd4743487186820d1474483ef1d151e361a28e2e88ff1dc426684bb00be1884110834106860d143c6887108fe21d42fe88e5266a120473a8e65079a0e944dc93e7133921d61a28e7b1cf2113446d848b266911fe26684bb00be18840c6822112de25942fe847f1cf521c626684bb00be) (ReplayFast.packedGroup 6 0xa923e9cf7d17dd1eee33d92e28f3b13a4647478d8e023bf23bdc15f28251dc637a929c88a30284228438b8b420e2a3a7c01b04f6050c7e4474b86424a123a2c6e721cd052e0fb814a8e73074c3f147238bc62ea2154c63d05511b960e98f76851b4094146437586ea351c6ab822919211ae69dc8d5e8d2f07e40fe84cd899a372234ac4e10ac91a0e06f880c8ce701fc0784671a2423cb4141465192ae0624466464f89122332325c86d078625c231bc48908f62362317c6690cda19bc99f46198dd24cb485f88588bff07fc0fd8978883f031445d43b18f7a45b438a841f076117ee0eb90b085e7083c2908842858f232405b8868858b06ec897416f85e60b141638ffc8287050c0fd81fd1e6e05ba2fbc02709960e6ca3783a08b23188c16d458f8dd24cb20b7c14302de195c2c8858f0b8f22041e189948b2307e40fd8d5f1b3e088c6fa458f828605bc261c3c7098514768498f0f09870f04439419f816e2a620b7c0e90b524da20a1c8c10286067c261816f12363e249c8847708fa24b41cc83a106fe15ec48f83c112611336674825b1abd06862ac83a08287050c0b781a0833f050c0b7819f0343068402f831a833f05bc48d819f0e7e1e4c890419f918202c426181ff03f2291c496805f122e062495a819f090e04a4492861f0579130e0b781e51235068649c892d02de068448d414382860c6449c4143828615fc460816f12360c3448b8189091209e4058858f1829050e18c89391182050c0b7891b03ae20d43cd84c28287230449c84cd02de246c0ff81f903f60af40a1889505da0b7c28e893482870c3448b8189025205bc48d81d70286249424581a30b1f1d1426144cd899a230228ec9791225133618c89390be605bc48d851d125a1334264451d82de246c4988319127217cc379805f122e19bc2448697099b20ec3cd90be8993120c4c141e9816209e20b7c16f0626239a0b7c1e9112a163c489814f09920c1c48b81fb05c6133418a8939118216442e3851d1a6204a4244816e8b8f163c48981e9112a0b8c2c888c1062a24e40a78307122e07ec15c8619124a04bc2458d13044a05ba2c8c8c103d2225426481f91af20ae430c8d07025e2492266c58f122607a444a82e304b207e401381fd003213340f590708b1f07fc0fd851585aa0b4c36387de83d307fc0fd81e91f4a244a0f4cc1d062624d40f4925912621bac2648307122e0c5449c866f11ce158c34a88330f0612f426585871bfa0c1c48b81fb118245641608da4899b07e40fd9259282e3972264c8c109920c5449c44c9860e245c0ff8021004e07ec00c84c90a2a22540e9858f025225e4189891311ce12247db874310721334498943310c2032404682e3016e01fc641458f8be614760ff81f90579145660e84c8899b1b94a5e44c98be607fc0fc89350bfa2494264889502860af2264c48903a624d4183891703fe07e415e81291f6e1cfc3f48f7682df074c0b78fb689871224373883b03fe07e485f87990e86130c09482bd0be6260c34b892d0cde245c02fc19500bd130e24481d91f6e4e6c60b8917125a061c02f44bb8a4210120b9c1d322b212243c587ef02e50a96152830488ff14247b74407808613947ad440583ca0f042c58022877f4f1440992b0868b196c33086de86873bcc1a543418c6e145219bc6e921563a920d4c6fd27e1055629d927e80bf07fc0fe8687060900b60eb81d510d900a6244869880471bcc821401b805200b40aa802303ca3c3400d805f10be18bc19b88f680bf00b40aa81e500be11040d48404866f0f042c841a9805a0554014834317c611dc7d7402d8036017c220802d062623e2016c01b00be111c0168313112500b601186f1005200b4097848725fd00b67a8801b868206a47e2805f0882101c03d84c302d609647e38023005200b400d834500fe403c0a3866319163c8443c83c1066d0d0602f844108fe101c03d84c303be05ac011802906820d142c88fcb080a0f043ca862f06e21cdc4c683bf0cc632347a44407899206a47e281550986077c01186f102d600a402f847f088212ec1e083c7080e054489a87370fd61284a4794b50c5e0c544ce44c98986077c01180290b223f2c78683c10f2a11fc78584068987017c22380232186017c22084c321a20f042c88155062a223c45b81d92251130e01180ed03c640bc74c8405804600a45f18f0d080912ee011802900be1bc495b90a5029205440c68948880f263c317887a880b52cc43c4023880e163c20280290b8e11fc01181a902aa12ec433851d10f6218c42b8157041e1ce225dc05f0dfa49da011c47f0046130c10f85f71f7e147401481e51f961e5439b877d097625248368898897700a426684bb0992130c2fd88a92646225a2fdc029219917de02f85310682147499445c7880a253c2c7802908fe14744d988b10c66055c89a87330e6e1dec3ca85c70595101e07684070a3a3de22e3c20f12661fc40d44407880e171c02f844708fe163c01489b3116218cc0ab93b7226a06a439989330ef64e3a2e3c05f080a0d04a46894e8b1f017c223858e8b2300a4860458f80f6101c02f8441135a00a4016801b06820d141b88663028e322a247c797065d10161a083452276123c4d9851d11620544202802900be11044d686f51fd2237a247c51d00be0d042478f792919123e02f94370a62))) (q (q (ReplayFast.packedGroup 6 0xcba2bec57d206e0cbc16e88608ed71e643c5814310ba21b4434903b21511aee0f081d51199192e0a1823d0ede1e2c2fbc2810d7e42a22c8c5c7061a096443082ed10c505be0c481e10286033c19181ff03f6163437990570f321e447958783107a3d542fb89bf1e0e19d40da816f0fee05242c889528bef1bcc0a1858d06fe0f1c849908f26b211dc9a245c786260c644c3457d90ce23c2014c66f0051156e3748eb10f321fbc2448db8898707842be9054862302dc88d430b8286083c43243098cf64a3a164c1e301e507a637885be833f067c18585c70611067e164814303d2033c0138019033e0c3c18c80c9062223444b8895b11ea075405b86bb0ab217da0cfc2c903d2067c186831111a2256c4cd89710b1e06243cc87430afe454413c419f83d20c241e1831b00be23d4468899b12e2067c4c842c983d2009c00c8313060e0324164831183d20f0c18442c99232256a0f4c14310e607a444482c9065a2164435830710ba1db443442c990da07a444488730286216401682c910ba0c6c02f861910fa1e442418a9911fa42b2164c1e910e60c3442c888910da1ba40a18595059221a20f4c30b1102009c26586f903d221dc2bd8493072e0e3430f87e283d30c541848873061622042bd864b03d20c4443441e983ca1bd42bd84c310ba2164243818903d24762261c143047a448c758431183f2009c0fe8019062222fc42e430b89860c26184830b03c6050c37890b7255d14763d68efe8617156c444830b062a21b2185c55b10e6050c184858d0a3a44840f28db70f321e443cb87c11e56204486390c50fe2135c42c830b08fa21a48ca823d0f563afa2adc3090ab64e4c0a1885921721fb4408884710d621722adc309028616340f190a70ab6050c0f186f1216e42e22adc1430b1a033c37888d10ab6205435bc5171065156e2ad856303c61fbc39387c122ae03d40798033208a0254769457d8f321fbc9cb42c98312050c06b81ff03f600b44368eb10f321e448ce8f2b22da0524141862305920b6c432430b828607e401381fd00322224188830b01922174436833f21150c2648686b70ed62214184857d06260c344ab457d82861bd47879121211e11dc244847d0f3202c43e0887112b625b4863857d122921c602f8311137d0c26464887100be0c2447188cd0c6e3c3a442c76b0d6e236444288cd11923c3c02f8637061e238a442c1e30286221447f80b7217605943f68797217244844c389570cfa4cfa442c47d110a3c3c47848f78e7e40ca46cc027003203243b586b703f207f40f188f71176232402f830b11b2238c19f913691ef078c0a188f711fe02dc85d81650fda42e4488831512d9244602f830b137d23fe476805f11fd23de442830711d922160f18143016e221485d476b8d6e2164434805f10fa11f41838f0f10d91ade35b88f70ed6244a47bc6b706261adc12c890d1222245c2bf88f6922f07bc466884f217a261a488c3190d6d23de0a186f503d2423a3b5c32d10d51ade013801901921adc47b876b12311db611e876d22611dae0a181ef0ed608f445d884921791dae0a190c5122e1dba35bc14310b221cc42e81d9031208f4862876f0ed61fbc3c290a90d6e129247bc143019e009c00c80c91222246c468897111ea1bd447b491b92364e4c478491b828608f4a4390c5016e3cac82788cc9223050c18a891911c624444874919828607f4468840311e9245e37387ef2639244e9c9886c921b23740a18881019e265448689c51226260437a91211e1e23dc847879908ee241405887c10b0a431c48ac373073d244e0a18317061624144b38911816e522a486d11d091202dc78789050626260247ecf2b04be431203ac4eb0b0d01c603a807091f314bc29484d291ef02dc82948f3815a155412948ef81ce00ba30dd1010c3523ae18281cf050a3fb2473c3c703c6404a000c001001204da3d9c7b306b50f6e08783da91cb45741c8909491c313947a748df817e03f2285c50b26e9006e00d940091b7006ca3148d7803651d2304c01b0c11235600d94668237006c08d48d380364f4a33fc01b0cfd232e00d93ee918f006c8b54677803619da31ac01b0c69230e00d90969183006c96b45258036149245bc01b1a9922d600d92a69163006c98f48a980363cf2451c01b22c1228600d90d2913b006c87a48998036456a44bc01b2291225600d8f089127006c7b04891803644b230dc01b0c35223e00d8a7e9117006c7d3488780363b5a43fc01b1e89056e00d815a82b3006c0ac416180360582017c01b005d134e00d84d290f748bc05748798d2612a243ac03f21d60d32438c311119121ae189886c8ed31da478a4867862a243a431c143064607fc0fd83190626254c4b688e3111249a44c392cd0312033c19789b722221e62430c4cf0632254c42d88b4899f133c25e84cb098a23a442d889090bf14847cd485b83fe07ec7d24851828608f449e885300be0c1c462894b10a2250242bc4e11d5d214e49e830f12a5212e0a1827b03fe07ec26281fd109521460eb84831532097c856484b85a64c4c0e086cf060919c6107867090771f141e44839906e36ea41ac471284120ce0fc81fb1cb9204e36885cc8e8b07643a247ff83b2247225dc2eb09751fee1f7897a8fe3163468a47b589c21ed23f1c67b26f51f7e0f28f0c8553133c15442a5831e) (ReplayFast.packedGroup 6 0x482c3178c4903de0fb435b8c5918a2136c7e846b78c5e08d4624464f8c5e1ff4264462f8c9e492c3174651820a49b2327cc33045e0dbc5dd462f86de30dc0e481ef08ee18bc20d81bf030a193c5ee920b03de0fb41f58c6118a2139476e85d9021a17ec3d2880b18c50fae90581ef07da126424b8651020e04341f58bbd18ae17440b684e51dba1e94405928d14b1194635b865103de0fb4395879f026e3b740b68bc68d6f07bc1f68bbd18ae1a5e0b692088ca304140f783ed0d2e176432891f08d2f07bc1f68bc702da483a328c4e51dba48243d282e7235118be317836f0c9f193c02180391765193e5f08035178118be317864f056e2fda327c62f18b20dbc1178bc08c5f07bc20583ed056e193c27492ab0f3e04141b7862f0ca230cc274822f173a0ac45de465198ba08bc5e2464f83de102c5fe8bd7021e2fd40f783ed06de0d245da87a902da478a325c25d239518be5ef822f1765186623b81cd037e125c24d9421002a0404046461780863f7a2fdc04323f517ae2a586af04da161a2e3c03d0bd516f607790ec8b23139c768457d827e00ba1ecc5d70bb20f645fe44c983de11dc20d448f8bb2009a201c499092e31548fc8c7487b3482c5f94221844230b213cc9ef08f627aa0f7c1ef04f21ff219fc22717e10c2e1758b6084f307bc15c830a83df0f6423b86d30d96126424b849b0d6a07bc9c6802507ca0cfc13c857d18ed09e61f88278867f1b2c369847707b21ad40f7849b07260dcc2ac857b039a06fc24b840317162e6c19f81011479100e36586d308ee0f6435a857b03de0dcc1c9847d0ab207340df849b15ba2b9c19f810113cd0f6620183d915d5100e23c8497047f121c2428af283df07bc11f84030992123c2408590880731bc1f884028b23125c24d848715c113261d284c907e215f61f78c66880731b49018402899313241fd840324063192264cc7718b631aa247c497093611e4570423f847e31c49018c7308070ffc5ee423f87e231ca0f7c559092e126c1ec8aeb0af608fc56e8ae70782162c0f78315205508fe1ec8aeb0af6156424b847d03b208fc5cd86f1206a125c24d8b8b0b161bc42de43d9892e1224572433f8b160f0437890451e4a2152197ca2907862dba185c1c9037e198c7b8836f03090b1e272925484ff0214017427987f63192120ca3d090a292a11fc497093648645c54221a3f231020f7c1e51b6d067e26c84dd180105be231946c822318cc96440b58ae215e426940b3892e074430a86f70cf61ad436f85750b0218d203ec04721d1017e30b860b09a50166a198836805b05b48424029821e0fdc1ec402789ca0fec349921d069d00660a18029005a07ec02c801906260c344b689570dd202cc0ff81fb259a216c4b0889b02a201fc1749292803300640fc81fb03fa01f200cc05f028600a401081f903f6006401380b104b6351c10788510d2e216c077827e804f017c0fc802703f607f400c80c919aa33741118dba8167504449e405f80b2050c01480cf005a067c1d181ff03fa212448788ed11fe0c1c45d86bb11e22a64241818b0dd2186411080b3016a26143cc87930f1e2074833901d099209141fc85d71b7e052c7a34059828600a40fc802703f607f400c805902220324201816f00f601fc267820f00bd05be0fe814300520444013805900320324201802d05e20c6c01081fb02de083c64d808d183a365c172890a82df07f40a180290222009c02c80190192100c01081f903f6133c0b5808d2775044602c814303f207ec0fe88bb047a01f66c88d510446370202fcd851a8d01660a18029019e00b418986bb00b2238c46686190f321c9c02f80f1016209e42ac857f11ba163435b938680bf050c0fd807f111a216ca0888c480b300a418986bb0286033c0cf83a3064607bc0fd818900be171c427816f0162193c820873d0e821cfc3c187dd02ca1d2485a915901e2044411f805900fe01f4385889f0f72216c6c6894120ce083c4be837f1b3905be02f82790ab20c4c2e3862f005215fc80b898080bf00a418986bb00be09e42ac816f0cde1224858416f80be09e4014802d033e05bc2bf89c480bf00a418986bb005a067c13b805f02de27142e48ecd0a2e1bf44e493710b21017e05881890dd212248ec4029805a222402f886b061a1ba430c886910b21e643c981d70e862074014855904f202c4244904080bf09040168889028607e401381fd0032217411e886900be0c1c43e8859019221b43368483067e17ea120c02103f207ec0fe8019061500b618c802d028600840fc81fb03fa006418788bb119208f46c88d51041e089419788c4805b07e401381fb00320c6418a830f019200b412081890ca221a447682c70c9643f466e81650446123a120c143004207e40fd81fd00320c64187824110ba21a411e830b9b2235441858225065f216c0468ca684831a2c18c8315061e0cbc3938027003203240a1802103f207ec0fe80cf0c96100c3b582411a8e083c267816b00fe09fe0468c9084830c64345857d0f223cac0a180cf03f61dbc13f883d0482163483089050af636923b7c143019e0c8c0ff81fb041e133c47492cd222223ea3b5ccd520fe3372325c143019e009c00c80c903f207ec47682c721fa21041128cdc865f009c00c80c9028607e40fd87990ed6033c2be90fd016e192c66e89570446)) (q (ReplayFast.packedGroup 6 0x6ec84d4699827a05043a7412b83ce037403140118cea076453b87e70fba3c5c19e818b08b21fa439f87830fd61df418f86ed148e305c17b82f523da0254096812b029645e476a87d100221de48a0926c8b230bac94d429b80e601bc0314299880201048f787a510161e7c082810d0bb21c2c2c8918d05310186272803f0bb20cec08684011dba516436d879f0f4a074c7fa8199020a202c8f8829b0c0a053c33786e30d324cec40e940b00c21d22014c5d7005116f601c85bc8e27020c77a470b89d23f42374c04b28811b7e2728fe28db710043f08cd123dd1b2e30888d68d8703a47fd46b78dda4a94767946a8cf318e43334001800223aa038c00100e101f6000807c8a170004285434580020d122a2c0010a8911a600084688cb300049544569800215a2327c001269518c600086308b4f00042d3463b80024a8230cc0010c75027e000809e8bcf00042f345e980024f222e2c0011d4d12b600087cc894f00048c0449b800217a224cc0011129047e000811e88330004801428b80020a2a1ecc0010cf10b060008f6a8443000476541cf800221fa0e6c0010cb107160008eda837f000478241178002045a0cfc0010dbd018e00081ce80173f549e34005801a001405d4007895a0dea000c001000e186420c40078002002c622800700c62f249218bd1033e2f52031c61909320fb40008c3f186e0ce40df800b188a31245ee8af709b60e5403192f30232491c5fd82c117fe2fcc2ee836b0d6e2fe2031c00117ba06040df4007979a18640038c370ffa011403181bf001631140e6822080c700045ee4007800230dc00384e109ca018c5eb827517c9018e0318275249d018e0058c45072a2ffa003c499000230fc61b81bf001631140e28bdd15ee2fec1a3879f0f4a1c1c3d5880b00c6301c3fe83a51802001c30181cd8c8e1f3a031cc37187e000457b83470f3e1c1c24c8bfb037e494403141c5837e0db424c8047000230fc61b86db038a11fc36982bf039a2fe45fd8bd705820d1c1d2879f020a1eac9368d8d17e62fac08c80a1118d07360df86d30db607347998ec2838b06fc1b6849b038a0f645fc449b87b22fa20e2c499037e071461f8c3717f60d1c201cef324a10f660df81c584e2495a003c4b1095e0dec003835a800306fc1b78c370086002c6228c4921f21e8c4008001242a0e3c24c81c5045630dc26d8c3f18462f3c1bc8c5e838b000424c800b188a0e3c1b98c3f186e010c62490f90f46200426d87fd038a31e45ea8c0b06f316d477441c5989207141bc8c370086312487c87a5101619348d985d708050de60008499001631141c79215186e010c62490f90f4620041bc840307b205aca2c864f18b9100e0058c4500020e3c61f8c370086312487c87a10e12136c253852311c216d42ec840287b330dc26d800b188a191c2908f7108122f4c6128ee918e90de60008373186e010c62490f90f4a202c3d487310f3e1f2c26d81bf00f6043c2eb8ed9280a4f045f3802903a6419c0a8873a800330ec62481bf06f20004603822700c70dac5fc400180c60de41ec8c3f186e010c62490f90f421f143d487310f3e1c1c25381bf24a20e9460c81c506b60f240358001073603b40b58fea87b330fc61b8043189243e43cf8707094e16d42908bff044e301c3fe81c5074a31e41ad88e1000e12c46bd437980c606fc02586db0d9630fc2e28c370086312487c87a310021e8438484db094e0ce424d8c4b0b6a3bb429c85650a46096410584b509ea488c6278c390d860e944c94063837e30ec031833f84e63742031c6e918920cfc5d78c3f186e010c62490f90f4a202c3cf87ab0e0e136c2538c070ffa07141d28c0106b60f64003800900c60184302837912b217ea374cc3f186e010c62490f90f521cc43cf87ab0e0e129c1188227180e07141d2835b000e0024031806100020de42fd81d3031606fc03d8bb121f516ce17685b28daf00fc7fa43d387a618b421246d380d641ba35dd185246d1ade29c83a5037e1b6c365849b06de31242e284a70b6a264c3a687b30e26001c1bd462f82a2428c53b461986de06fe5dd8c33045e06fa2f5c0ef1d5d12660058391188906fe0df8bf0892f077c314922a87d712e429942c1801631145fe924317ad088624c8497189e0fac2ec85d7044106fe6198bbb037e002c6229249058206fc1f6800b188a10246208c37021e1a5a160c19f189d07262ec82c123e23b148d941bf839206fc2f59241030a3dc22f5c2b50016311424b8495033e191c3458c37189e325c5ee419f833e002c6228497242113262b885ca87d730dc7fa8c4e83df13c42f5419f8016104c622400b8d6e002c3179241189207bc1f6819f081a30cc1f58bf717fa30042eb940e87d730cc31782311891002e00586190c5e13245ee8c3302da3124021822b07d5002e30c862f09922f74619816d18922f04115800a89931adc264920b05791ade31787fc8c3318bc62491a30c31193e9058c508c3330dc30c8043249918663278bf124822bdc1f5861903de125c221861f14b118663178c4909b607bc23b841b241608ac63091a518a10fae3178af7248207bc23b87fd0836110c00583eb177d002e0e486d703de18bc92084770ffa106c90582d7088631240058fbd1efe01ac06286188c9f18bc62482350c5e193c57b8c4904662fd2327c1290c9e) (ReplayFast.packedGroup 6 0x566479886724263d947c280dd26620f7c83c84488003263406180ed0b5a000404c836f074e09644c680a1269e172c37c90e326161c7c411815906360be416b415983f616b407687b702b201646f78df1132237ca1d3ccb3196226646574001813200041b6ccb5045e37d2000c259131a02849a78823008e03e4369847f2596172c00086f9063502664cb8259131a238c3d7840306da16b40768d5112fa351c5f6853b09c200e4438883100b61e7c3d18eaf1002159437381df06d21c1c4be833903ea1f4428183a9074e3bfc3fa81510c5a19ac7fe87f901321f6438283d70849265e201894b931a0964471836f277d1ebe2018997080609741b78ca68807100c1b6898d06de1ebc1b482591f7e23cc47185ad01da20ee6ac8d5b132235723d7c25913391ae692883a50f5d100e1b6840306d23efc12c88f30b5a03b41128d991b3626446ce440386da0dbc1b48fbf04b223cc2d680ed0d7232bc6598cb1008a100c7a546b9993a327c650804510763d2a1b6c259131a238c35c8259131a238c6af898d04b2238c7df917f24a614d478f80a103fa011c07c80f706da020c6af8e051b3e384401781f1239a138c19c850305f2252c3cf87f51bc6177470f49a383d63fba4cec8e31921026e2a1809a89ef13841fd869309ed026e04d83a5235a49424ccc3a5279a47324cbc25d044a36422a8c5510d1101864178060932b396c67b825f1bad264e19484d3119a126c9894991874a21c24c7c553033d26361b780fe931312d48d5425184a2093c25b80150415261667d898504be32924c2ccd704ba33824c1c2ad05ad2606009906e92fb4e8c706497b853a0b6a322c5070c8925e60f388b11af925ce2a1941a834b1be40d249719b86339c12f8e0c92df136c26b8e0c92db37046fe825f19c925ae0218d0492d30b5c4b186c70daa3ae24b3c09f1de925969a08ef492c7233416b4961919a42424afc36f0e5525769a3831a8b4f141c28485a708a23cda03ec0471fee01f2054c0a924f50eae37f8f391e360c1c1d5801503763eec85047e5838e409a03ec7e500f9256e1ef914c92b3100490445578aae134a424c8492875255e2758944909321248004955810642324a9cefd26161b1c37c894e91c713bc79745478af60c6c27585271292151c04188e292a31bac32a468589ca13a493c8d8e8d030c14340868491630504458494f85ae253614e831a8ea71d4c244847b15dd252e8ef811e92230c9c0cf81bf837e24424a4c0c30a8e0a8a49fc6cf127d226e44d864e88cf098c44f90b301b2018a180c30108ce51da4a3c48915a925162a28586928319341738b65159a16e45a7493f8aae233249ec687251524ee1cd83a1070a125203ec047252201f249cc5810aea2332265c767054702fc017831b031e0a8a25ec4cb097a161a49ac1c126221d9c49a49378bce3da249ac305063524ce1c1880c90271b1440946798dfe19e2498c29b043124be381819e925b1b3c17d82da854b249415248e3a1c60c12351c6a311c524ae95983e2925323340cf49258d9e0bec16b492180be199a17ec06f043d000610a827b02860cac17c824b05fa056c0004873803a21ca48fc37108764d8248ec6f709590a4e13d81430656067c14988cd0a22087a48dc41b089118d62cf827b02860cac37e8635033d2466160821e922f067c16088cd043d046e37e86c70af201ac13d8143010e00bc16b8f6f0982046c15e812708164fea08dc11b027e2e1248ac27b028608548dc80b49227049c01742a385460c122a3c54712231a042694873802621ca31fd0c90c7e134a486c2b9270923fe4f38a292572290a47ec42d00c50906120847908f6290a47dc60925851a1634284d291eb0f0451a48ed88ba484a475c3f70802340a474c11f1ed1238e356819e91c34d8c22448dd9eda0e6a1cecf65073923665bd8a9b05be2d7a46bcba509122ba2468c48515f12336320863d09a511ce4658472885f10bc7c1424d84f6050c17c824d00be0af2464c4b7184d23161879104917f513c147489f85fa02a4922489b85fa018a44ac30f1ec91a6635086ab033d072e54584b71e5d05661958159025506f60dd81c70d320612075c1bd0396040a052c0a501d5223631a8666911305ec0bf8062910b06243ff488193da288c3a28a4e90ff2244922487d89e648e243bc20d180a126c167854509a521ce00f88c690e31384436d3cd106121ae36786c50ccd21a60508ef490cf02842aa8f6511ca0e323d7c7af079105a60b4806290771e841d2883a90cb3adc1b848638c6a073a430c6a50bd104060f5810090bb05f40c180628a4b017c9614119823200ba211d31509de4b4200dc5790ae2149400d44218fd61f9c3ec87dd0842108c35e81ad08b1216653b8ccb2701215633f87ac8eaf4e9c712413982721d5a428c1610869213e465847090931a84253484783a2073a420c1bd0396040240ac899015e00ba236c67f08d91c7e36386d50b9504e601d872f0e3e04e23fed18b257a41323f8cb7305be2d723e8cdc51c291f3e6b18dcd04ba38ca3e6d13d1bf91f0605f802e87130e2401745cf8c56173a264c59909911ee6789838c8f5b15441c6433d8a720cf426f85d71de23baa3c7c5d718051dbe1c3846e8ed70404917812711311d06720810d1a691cf60af81268e773b341c993e28b9f083c17285ce8e57))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc0cf40018042092c3bf80010a124a5c1d34001849600843bf80fb0fa650cc211816b00024ef42a382bf099e079c970907912be4c2c4aa809f009a046416943a7841a30140f390e3074d1ee610d898904311dfe12580211fb2208c84f824b06e1107e2cf8f8c81f7238c79c80fb00a235f2125c08b0041069615e830f055504ae0fd86cf119a088202cc29b043900860d2802125f2008409580ff21c601642cf93010da219aa11fc52d09a504ae01086c924ee108c02c800102564c4412588b4825700842cf8ea10daa016452b82db03fe4b644454021a866107c02c812b12a6107c02c8423004204ac00090e30a2e4b2c11f44cb8f72134a11fc46f06360a7418288f3072e11dc181843717c608fa20fc0590846008409580ff0002092c293852d0b8602d431e89110635092e478890f1216240420f412b86de008601085c901fe09d421190af000211bc8a24021810e020c2e48021215e20cca28881300b204ac10a84cb00b212fc419931106360a744b440219066016412580208d6f104ca308dd88497021c0419075208e42bca28831b0496225a010c5c9010e020ca28805925a21adc07c80f7017e008235bd311245e295c4bd82db09a6211414f8549102904ae16c812b2621108e37e85310b9a16742e4843b084603fc13a92ad2785108ea1b85310dfa1734750882280b350cc3bf884b00b2108c0008a6516022c5428b852d262a355c35b822510851dfea19884b084600045328b01162a20ec4118b17041a450455a877f10db1fbc372483b8df23f7441d41a58af60692211c001100e108a42dc4891661108e000842310a7355c8c98dee90971bf42989437107750c4411c5c91cba13cc98a480785d20b745304779a13e0dc239dc2e9218105de5328b1102a2077c58a846f14ee08fc3f587e70e6e3cac0bb822d0bb51b4e0a890988aa3050409e802e8a8f333458a82dd160d134627084d10acd14963bc8806892f352c660446f88de2c541748a6c88df0bac1778a6488cf16642cd8524883345741f3893c864f083410d82c1980a0b02181cbe3060505be0cf84690bce05bc2a84303962a299458b9039161d08fe5888b15092e2992000c2590846000210bc8cb08dd02be23c823e81330704057815a80e30c0c09082aa80430ca40ad802f00c6048416d401b8c7215144904001842e01c437e80990002008407f85cd0e76247a000c001013201c42b886fd0af2006a17dc2e316b50a8e3739018842f01c404c86fd1fe2151c2e6401b911a182c00d4169822e051a08dc41902d101c610b9169000215e42b8857b042e0964038811b10b6233208dc31b053a4242038c0010af6085c0f3811b0132096415180bf06e23adc7df930b08ce438c18d832703ce01c4409831b060a07fc4bc42a3823603fa005c00b2289085e08d86d3000215e42b8857b04b250cc41d88cd0ff6208c4b182d9042e0f7417d80ff01860a8a17dc2fb063520ee425831a9047134c91387fb916a03ea3fcc2ed2765169e20a85a68da7016408d8099228918de67c926d19e9169e20982bc831f063c18d411b8116046c05f80f701f2011c04c85a703f601ac8b9802f022e047c31b90af0ce3167c7504637817e00bc000839507260264409857b04b20c6c15182f9031e1cf402c8def1be637e46ef8df70ff6355a2d3d4330002046c7df8767008e0264a2888130af6096418d8083054607fc18281c105b201648ea411ba5c24c4404c94510236169c2cf94228b4f046c988809928a242bc000857b04b2253a08dc099023616562cf85479d42397208dc083262248bc000857b0132096485785cd10720c6c17c8e5d1d6e0864125811a8257056c8be831b053a24d204cc531000202642e192768133000412c898d0da6026404590e301d64c2c0958fd701b641bc3b381e721020e4c06584eb06360bc41ca905b0a4e25240a1885b0a8e18dc4cd8853130e165433845479972358c1128da085270a7c39e40998da62634000825906360dbc871930b0132411c2938293053a151c18281fb12590a4e10d805927790266000898d0b8615c41c986d306de096418d83270b8213ac2d680ed03fa1d9c22880dd1f7e169c46d829306d217a41098cc500b232b46fa8df31bde02646f847c59b8237d46cb8df3013637c23d7cce71ab2096c6e146d38af6000600085c88cd70c6c14e83048c5b41cc6a34403a4be13f491943dd85f20c6a1ebc4b50982188214cc0ab11960e32000c531000100b601a802c82b34f347a5400186d2000204cc3a510d900060008e152476000412c898d11c6359c38f8e25259614b429385170b5a03b470691cd0f421f141e483a51c3602641068159208e3bf406e8f8510ce484c37c9079072217bc06185e307ba38cc6f5890d1c7640fc46b82991a5905660008259131a238c6b386d311e60f5c65e40998002389407685ad04b226344718d67239a1e843e283c9074a386c7df8da511e608944a5400186d202640ac80010805159617782e915b1100e82386d30a4e268c3db8259131a238c2d68d510e3e4efc6ac853b09c220c43d188010aca1a2c18d829d2625056612c898d247614b4293815904b2263400088e31abe16b4076883b06de3242000c001080511fe7c9926c8807026482386d304b2263447193bf07af08bc83543a782563fba000c259131a48ec29685270002) (ReplayFast.packedGroup 6 0x2f8c514401b86de006a0bbc4b90b0d006e6e88025003618540a986f710d6088200dc02502364c2400d931102ee454c7b794830635006e6e88e5d121a046c98484bd1ba200947ca917300d63dbc10e801b0d921bfc2a0824d2489150676181c70a825052012c781004a0c5408d8313287637447a9930910911e0601283130f01212683a8e5c904735a46e98cf32742383a3c0c11b004a0c54a1d8dd10f0239723e3c4130c221f1c1cc47818236009418a930928763744486855900f601ac10e8307220a49143c084cd17261bb441c82ef0a42208a41cccef1aca373c3b04823910248fc54a44cd899a19aa3c0cdbb10a51c4e57183c313d91aee45483bc8ce319c4344cce70076347a338d1930b4d19ae6af91931c09169e01f8cd4867f148458d416fa62204fc4209425244e20ec466829d053e1ebc0cf8823070e1a2209fd26b20a20a449138892804b0cfc09f8259004a04ae41b88528093039444e4025827e01242c18577004a331c466836f106500962bb858306320c34136811b03f601ac095836b010e4c443d792271076009443d88d505620abc1c7850d02dd0c167b7851108ce4c2209fc11b027e20dc61883050d421aac424822184423972182d43b261207be7b78e5c827f012408d8329027e1aac2c0857508ce21240958e5c827f012408d84bd26120c6c2a092cf0892021c91793110b4e24941698399060a4a8c83a81ef015a04fc46345fb87ea358209cc1390ec10c0e7ab82c086034144368922f0cd508566738d1f1ab200ec35d4049867e0dbc72e830304b2214c41b8019023615dc2c188cd00920c34194836f0b0a0dac265806b011a00c42fd82cd05621504286821506020e640b7c3290e0605bc89d891a86030e3c0f683b726a2018c180892e8bf70ca43b08edf057a20ec0dc81c70e4619c438981398bf6464c26e8ce71a3e38240ce81388bf733546828d591ac606742fd467188261122181c36f1cba0dbc338811b00323e540f7829d05420c0c1cc85490636160435086ab0582134a181c6b3063507be68782bd261213c40f791c320ea4bac18186ca813722648c98e011c063664702809b1b851dce1f38f668ec3382c8c98d648e27343498291931a3e0fcc7034291a2e601ac8b880dd05211bf610a84d28d6f233431f4671921a046c41b8def1aae464c12c88391cba07bc9228f9502f1150614e82a111aa0c6a29ec2eb1725132e00b8f72851b427c289828c88cf074434c40499f2a01221efc7730ec246521abc6fd0b9a092c00c846682ef374472e411b82364cf44968dd106de3972024c90d009218fa08dd33d125a092c486817704c60a1408d836b1ff5046e99e8357071e092c035808d002e0dbc409917328a219c40cf86fd121a24b40bb8263050a4914857938d032a45741ef821503da23f408d43dfa71a0e3c2b885790496006405a84cb121d0d5e125806b06de204c8b994510ce2067c37e86e1121a24b499e817704c60a1492290af041a37441cc880d08ee0dac1ef821f106e13e46ab8df519ca37bc6f98df1239a02541d2879f1af61c1c29e854106ae1e045f18b5287bf1bf42bd86b7042a02d415385f1081211241ef849487f30074389437989ae0de2016c3f9005921ee06c887a82571b1c095494f84d615b236dc0430db5192e271864a91bf036446f44078802101a443c657110d0e9e1d38c3090fb099c997476f83b23e2a0e5c267039509a6134887c8327064c3b745ed8dda3e7205ac001016901c62f68070913f09b444f40018002006232bc65700310b0610682c08ebb0b943ae47bf8a761efa4a4c3f9210924f6375902c912f0c8454247afa606225a0bbc36f0ce242bc99e857b102624b40bb9025213e45c41818ffa82ef4cf40bb838f049601ac1b786710b9a1bf48578f950af624b46e8890d271a4b6440987af127a252481381c3106a252e205918e9293087426086210816457418d493d88de24ee68e8def1aae3cd46ff41398bf635646738139040517ee8e985fb021a3552030cced1c12379c71a8e1318860184694490f87be11223d7c81310724bd43354303838619aa0bbc67102ee0edc12dc3bb213d05de125806b011a0e641b5847700620dbc33885cd0dfa42bc7ca933d0af624b46e8890f22e21adc12d846f060610dc7c48b0d02ee2bea12dccc50f5e096c1a5879f020a1eac49d82bf06360a748f894a0921f1bf449e846f121d24f681381c30dfa15ec409866b1071096e12d8d049277387470b8d8d1ba5096e68c825b19a524d67c4832e90ab0e3c42a8834925b15fc99e491f85de28c2487cd5719ca37bc6f88df51b8237cc0498972921b00547fb490b9ab238341308ce691e33414696826119a5236e8ef807c89a314ec26848c391ba17c449d84d2916b010c90747b599ca37d46f78df11bfa1ed46f948999ab635746a38d5f01363542211c24b0032108a185c30b16aa0b945be484b87360e34422c48d0741210e16b930302b520ee4b181fb05a5208e017889910f520563828c0e8fa717042e1850913251dfe17582e914e9191617582e9152d18fe98188c28243048403143a7980a08a45dc424b84960e9a2abc2e905ba29ea125c36f0495151e56c82e515950bee17d8a90899f131c2a98645033d108e445855680030004062929e874f4d54000424b8b26000207dc88b033d004623e80108043)) (q (ReplayFast.packedGroup 6 0x63c41b8d1d1bf637bc6fa804309b60ce41828dfd0b6a05647a5879f0f521e8408287cb0e621c2405f833f1b2e07cc27f82270a4648046ab802f0dd20ab4083811f1bfe3d9c6ef80d51bee00a4a0287e1112e47c219fc3a31bea03dc07c804703f63adc148802f1be2047c1d288671be50c161258275060a39720c7c4cd00ce020c00d8047067e02fc3d7818f0ef620cc017418f8c861b3c3638067003602fc07b80f90106011c0fd82d1005e018c0c7927108910fe62da8dfc867f133400d80f701f2011c13a80bf0f5e397432086d505a20cfc83a80630152414204dc25d232501b61718b6680cf019c1898067064a01f400d406780ce006c023808d07f23dd4138801b07f20964496841500da0e4c04d44cd86524662265c34b0b6a5022036c8530cd61d8426685b5108101a61d4871480cf07b400d8047011a01ac0338069106e006c023808d00d601b46cb8d1d1bf637c46f7804309b60d2c3cf87071dfe10742244069a1061122033c3ed0036011c046806b00da019c41b8df51b2e34746fd8df11bde496c26d879f0f461c1c40092511be60e4c6fe8e5d0b6a01a412c8267019346ec6e04069921a4f6a033c01b008e0234033806b00d2132c486801906520b4c16c8063053a1b544398e5d04ea072c0648197040e1adc1c2893e81370964035806d072e09bc04d46cd8db21b34333454589e2151434d85868f6b339443a8dee8f03347c1f78d268ed70a44935473d85f233c237ecae7078e279a344c689207d1b5e1bf93268d1311747b3467188ba0f9232dc689008600fc66942c587720b141db464f9c0a357c7138f351a490e1e4ec83c113a90de632d89fa867f12fc6c59074827f1bdc4464101865224a2043c2e905ba2a0201ed47b224d006e09f8313007a012c1b5836f027e006c37480870c8e454c220837909963dfc0a382ad0235021e01e804b041612dc0fc813f062a006c04381eb02024c4415682b50ed6036406f8556810f04fc183813f007a012c7bf808700362124265820b09721ba41b782ab056a046e41c8e0b1c7234ac2038de8810f0ab428a403d86d60dbc09f8315064a006c08d8313007a20fc1c386470c9a19c436b833f010e020c93b8f5303d6040498886c70c9e03643d78cf1128229aa36bc307027d0cfe1d0839b1eca0cfc411837f1795169e5ed84071855100e12486fc831b40947b28ec082b718e43d7413f86d60dbc0ad84410c8e006c01e81f900960de40c6840301064c441d0813f0735100e00d815b0c8e0dbc1b5803d0e7a063600d815b0c8e0dbc1b5803d0dd24b0c0c693110736169c0ad843b0882006c1b7836b0c8e00f402583790416063437492c3073612e41d091a7262212d482890750805063600d815b0c8e0dbc1b5803d0096082c25c86e906f210ec22084cb011a3dfc7b48069031a05bc0a38f66827f04fc36b473d86f20e840258441011a3dfc034818d0daf05bc18c82b7056a23747b345a791e63d94a2394831f79100e0c6816f056a3d9a1bccdfd19ca37bc6fa8dfb1be213842da8402807b20fc1c386130ce20de42aa8ce7007a35622aac0450b4d13f60358e5c86f31e041a587a10e1208c429184fd1ab504fe103813f015a155446687ae827f081c09f82ad13060b4c180c64120e9056e00d811b00f60dbc1b5815b01da0de441b884107420e6c33883010713112476f917b22750c060fc801b07360e8441b8083262248bc043841508120c0410382ad10761cf41c4430180360e842498845073620dc9888087041612d41809075100d0c061b5912724260c021bccdfd19ca37bc6fa8dfb0f6a37c401f8f4b09c216d427e87a10f46056438488010746148c1bc86ed1b82155490980ad0742212c248847728be1b5c5f192be82b70dbc00d811b003224344248837108219c40258f7f02b6201a338c3870ce216d48a3484986d60dbc6fe8ce51bde37d46fd87b51be220fc01f8f4b09fa012c7bf879f0f4602346cb87071002015477f835b06f210741d18dc1242621142244841a532507a41cc22b103736546cc8d11080e369a403c2ad05a51e061188d588eaf201c58082e314c91c764a682bc8daf296c9b28a8c8ce31d5c335465b878e2c82305c3bd0b8f1b5436885f11151155e1d0884b11b913366b391931c190fae1cd88ed07410cfe67884cd10720cfc5c94387a4ba1d8210ac4c107d502ee8ba80bb0e3a206a0b7c55716aa0b8c0d941399bfe34742008dee804b45d430185d71bc9006e1b7801b004a09cc72e4025804a085430a81391082196c330854509e2021c041801b04da07ec0b78290842b006c139836f1cba04e400d825906de1d840129311010e020c076843b0882191c1368823052218e43d794150b8e023c9a0838723f208543388f67232640347fa4139803609cc09c43419bde34741fb8df68273006c12c8853004a110421d84cb0682182c7b486610cb60dac1b783131cba0ae41588761003245cc2a2805f0a1a04e41188d591ac20fdc68241398ce219ac09c8477071e0edc49a434189960dac1b780250876110400d82590c8e4b0c3c08f690dae0d047bf8f951ece09b42a088230bae35848c98e068f03006c13985d1004a110400d82590c8e15047ba82bd0bde3d9a36bc01911aa006a2e3c29110f61eba2a0c54119aa35a436b8d588a83464c67385c71c1d09361bf83e48443) (ReplayFast.packedGroup 6 0x16c030916910261c2446a91a10e56005476482630af91c2602d93c28a8f151c17582dd159d17ae519848913c50c460f183108afb0ad47c0895c85b310541d0405b80b615fc030870900b60dd427782b7055a0c64965871f0742149c12580190886230a02dc05b06ea13bc2be82b7055a0b6205ac5270169016e1ba870900c205ac6fa8def195a365c672805b0bd613943dac2b71bfd1c261ba86b984e2238a254d281095118ee00b92728c330e84472839a8aaf4b7444d446982f6259a016c64d09b200b217dc42b08d1018603082fb06ad145652882df1561140e4ef83c3156d0bee298806085b323f440d8229024332fc655840719110186090857f05b2018441b871f05aa0ab41ba42d98626048609082d900c24f0c46a82ad056e046a16cc1210b91094666980ef1a49048612885c309d617042ac80610a4e140c16c8315060e0dd4156851502420bec528874514c50b6603082510b8213ac2e185270aae140c1b482d906e9140e1258019106e18ec28142d9a342005416c855900c2092c00c8f1b062a0c1c15681b7037206ec45f85151ff602d42f3861910aa11241cc848d0ffd18ee12580190a9620e4a27455784a209d41ba45039e6e15c44c944d19a5a346412f8cd2899b32bc0b68d1e84a3149c29684d104a10b6619284cc84a31c7c030824b00320dd41d3820b0afa005412882d908de1c0418a82ad056e172c76688a30b32155a16cc2ad056e1c22128c7e104a20b6416a81c7053a4702268cf2f06e9018620884d10ab217042e18527016a0da428186b9099e4ef46f783a719ca1f146e0863b056a179c24d85e9071e024c2728f671a3a01840ce87b48d730e4c3e2450389a217042e18527016a15fc1b485790ae2092c00c85ad289e42cc44885e70bd200842248503099e4ef415a841b071e37cc6cb8df50d7237c2281c39501423bd420d44d18b92140c2d684d1277a37bc6fe8265195a33943df8dc089a30da438f852d0a06096412580190b5a09c413580c1018e1f1426883ed089205844a084350df23b1c7668934928310dc0b0843526ce463c49d4935849600644ad888a8a0724d428b824b099e25043e6896d1bde365c6fe8ce5067200fc2708f4b056a1e7c68e8f39002a0ab415b83691bbe37fc6f885d9021a140c5e149419406273c1d08477245a18a431589fd210627ca49fd189131e309a49ac8e327791ffe3ff82ef05c62d44567874516cd24be86089f6925b0c2490949299dca0d2a04cc1c70131249613a93c28fff1ffc1728f5f150e297453a907715491ffe5408a5313a22d3405b87fe923f078c0ec89cc9237330c0d982ef16f90f8e2f383e292232444174891e9223274c17589da921f191454444d19bfa37bc2688dc0921b167c02448fd995e08a46cc48ed85d60cba472c37f0929236e6a98d93044a32a246ac05123411dae00f876a85f729bc1718b08810f021c17d405985820162463c59d04964f4477a407986ca01e244cc2430edd225e5338a6a90f70ef4073906e86db0db46af4875824229b41728a6090e7129c2694849919a0b62411c5a9104520e64668910904703a414a44cf9d7a37d2128c4cf04a11f8684187e104a320dc1838250900f1424a1f44cf8b3e20dc38084cf106e038494a47e1a1063b249fb88368f83358c1178cb88ed700740cb829a8ec3233416a4009801222d2384cf630452206a366d3130f6d1ade65e8c9104c231fa351c039010119ae27a8f2e8c8334746f78dff28b2377a155c4ed0a6503b607682aa8c0f030c0294117822e4bca300ccbd045e359a255c6070956180212dc25b1f0515f6028820a828b05142be463b8b8202d42e18c310bd237fa316c0b52045148e14d906e89ff02dc52344fd91520eda231cf6507750fe61d0839b08c61eb20bbc4c702ed0e1e24983a0867f2e2423d8b828653342c684406780ce0f041e38a3a8523062c22b418f86c24fa20adc3c3161903e61dd8f8281070fe46fd407d870e0f1ca24401b86de006a014c62d1b49006e03e80290106006c07c8334828f05bc3e2408380fa006c062801b00fa03dc07c8029008e11040418147022e3014623822b1861020e014844100fa006c07b80f90106063c3238047087639740fc86e904161b3425c88e91ece02fc0ad802f02de03b46f78d1d1bee37fc6ef85dd276902362da8d2c80fb006c03e82710036011c27e808c80fb00a400d82910dd21b3403e429191b6006a0c7c01b008e01ac04680c50052006c023806b011a03dc07c824b22e6110421d836b031e45c41488f6f224e028495184b5097e1304288825511d223944338305072e1a8c24a43058d3251320c7c01b008e01ac04680f701f207ec31d87c082b31b5449f4067949e0f0c5ca402982b2006c03380830052063c8b882b51cb9063e07b80f9065612643b541599066006c03380f901ee00a404180470652045c3e0412185de0b8c583411d80863f82014c02900ce006c7a9811d056e011c041812122e23972090d2770d8e048208ec01b00ce00a41928f53062649dc363830722fe03dc07c8083008e04848b8815903f20ab405f92770d8e0c9400d80f701f2020c023802f023e0474224801b08360dac1c8811b0f89056615e80bf03fe03b40174121817e1eba08ec16106d610d2076c11d024100a6033801b018a13340338083003603dc07c80ed008e))) (q (q (ReplayFast.packedGroup 6 0x1b2436a843b1576199c31682e905c62ad411d8ab08c5b499403d82b7046518262208ab88b37077c37883c7272e1fb40b2807f216e3ecc55785a9156d127e0ef88bb049616742cc859b13be140c55b80d108aa2b04304807f01ea05943f6930f093d115612589df0dda0ece03f923e81fb022c00d859d157e1bc40458a5103be12843f387dd0fe61e6c06f83b30daa03f4061845503a22b0a22ac37f157a0e0c1b988bb0cda18b422a8abb0796214207ec0fd03d63ac455a44218e6a0dfc55e8185157e1bc41e389df01164f7c7308a5106a22aec0ef84a10fd610843ec83cd25622ae42208ac08e6b1a0c361c9df064b0f1c55f81858496140c2ce88bb064a29442218ab9030a11dc23c8485157a15ec2bb90fe830b111c560843d1576110c55c8ca30b3a092c4ef81e3117629dc3f387dd08a6514c561862d101a52240dd81c701c60dac45881848c5b0dcc1bf8abd0cda4352229cca30a4e0da41b786c3043a016a192c24b0a0616744ef81e3064a0edc1b9837f157a114c55d843b086e2b0455c82ef08f229dc5f187e7156a1f7483e83071565114e1258503064a1b0c55783230b3a0edc1bf8abd077a032c4ef807f03c605449db8ab50e0206a456086ed05de14ac83685170e661cd4a298fcd0faa1c5440e8ac3165615648a7845311650c962ce824b13be22ec1a8835f06c20da455d815111ae4edc5608ab50dfe18b419284c7097217a444649af957e092c4ef49ad8116006c08149a98116006c07f49a587f20e6c78e819e906b105441a497f92fe42fa32cc1ed0cb1268e2fe8f9f25811c0e0e18702933b333c70649798d8e51724b4c55304a5008635586a1004125569c98ab49227430458a48e986e2112447083651225225e045824b112d1f1621688e889af137c26b8e388f5b14ec6e345a786121eb435a430185a60c0484841e79862169c626408b8116079a231c4630f891316a148ede83cf111c0f3824b02064c2c06c80db01be13144aa934c898b036c06c84c492ab505c4bc44c5898a25e2242c487090a2b0a4a3c461072d1a163428f3e91cb07ec03b802e8e2f2dbc1e08b7a8db31b6421a44d99d46136473f84df1cf9136626b84d91d011a8e01c87170d45230623e8c6891030b4c16b85111fdd20e68a38dfc8f83139490e45458d9e1b142a247738e6e1f64836923d25611c0e0e38127112115de46092e68ae7285c1078a108a83251c56d444d963a2812010c57500410fbe47283c716e10f7e70e8e35089a38ba1d3c3fb07de38ba147d02705fa0a3a13bccaf01de339a136ca79151101c62c2807104da00641b785730aee1c0c223852911f2110413b826d04e60964189830d26b60e9c2e8865d0cc6191c27585170ab200641ba877304f640941b685bd0a821c4c033848b0f820e3c24a844b0cfe15a42c4888112aa0f7c701919310712206440938711c91dce99287b68e0701c400c826d0ae609cc275836f130d15ce1b784eb0ae6149c2e185c100b6201c3e98877204e071c4b440718b0a01c44ce84470035160e7118d5f046237d2038c313133a006c04480850afe09b41398259088610f40c181810aee160c038464f8ee60af2038c7030036006472e80710562268a038c2bd07ce01c4812864f12673d9c1bb4071803201c4750864f1ece0a7c499837693470f5c4b08f6e933b09cc005499b9dbe2584224495392a6388247ace2907ea38d2052c28501491fc61b8909f00b517fe2ff88f48f131e243f8436381ce0d8a490c93126a90a262a78288823307fc08c48af8032092c45749058032092c4d447b38032092c48243b1863e0ec219dc33b0f6523d631c892090ef07fc43b46cb8cae1b2a059c491016502be05791f286ef0ddc1e388f4932f265c57c847b15e11e26176878890ab4b1c58d47138e260f1c42a871293334a24243847928d11ff68cd83c70ff9265e244847d175516f66f78ce51b8232b46ff85bd1be9264e04c82d693232ad455f87df13bd263e3268c96923f077c48f428985124b724c6c4c10c7a4c4a3a7c74f11263b0a13fc08904fd1b6636386d88ef31de49e149898036002a4c3c00b1f2e0dd24bdc1e325c925ce17582e51425258e1b085a5076d257e143906e91fb0eec84f88fc92bb22a4406495b8bae17646f24955994e337c0778dc892a732e40778cec929b32fc3ced3731c4d137626e879d1b0613646bf494191220ef2499c02f112224ca49ace0b1a5638e4a2c8de891cb239451749318116006a494cd0523a6347a407c629101d235e03f8ef691a3235c24388d087e3381c70783f11c1103e607c8370921f16a408043f3a60a0fcc98b48fd87720edc0738e5e91df10a47c142339abe388c1198cb491d7358c7188233197123961e083c7144d230e21b8f82917f0f1c3a945bd89ca16f2451c3c726f1226e37686e70de22eb22d5c5ab033d224607188ee90ab0f044f245ab858216aa407c6eb101e254241ccc9501de336a411c35f0891139e253900089bb1e7427384dd1cfd16f604985bc86070c0c10e4071a33e01c23ffc01327a91f860f190b680e3086c498807105811b6636786d50db200823e2d1271d6e208a3dfc2eb14b919163228b7305de243a2b3c9290acd1c266a28fb51a860fd469c4593a44a082a2bec67f08e9098e4758cff1a01018600e924480b7018402d930c80c3016c2c9805b0b92) (ReplayFast.packedGroup 6 0xe4c1dd8633050e19641b8842f060919662b48ff28c6716ac86f826884df1604134c5ab04d209bc4988f108c5b0e544d4454ba8863e3a134c54b00ea09a424f45c7882a4d022d5c7671351121604a848509122c9207ac0f50e5207a22b6c4f100e2161a206c93100e10a8e336847b0545001e3d5870700ba0e94003835a8607178c3e24233838e0b5c17e4193882a3bd40518397046615e42bd88c7081a064c04e920d009a15b49488019086e171c316805b0b56170429385c30d020c0a2e3c5a505523fe22d5c62d00b6170429385c310ee087a119c437082a3bd40518397046616042ba809d009a1694154920d2522105c2068019055e0c5435586a10b8e196449c8761020217c444985aa8467110420a8ef501460e5ca1d8437082a3bd42d282a9081a064c15a8633237a0dac11988eb0ea622fc13c8489114518ce77a80a3072e4c2490683671ff20dc20b0c1610db118b61b8805b0a260d9a304d06f00b50c0e7618303003a3bd22ffcf8305a9171e2e393d08b7f3e5ca0e876080db16fc0368aac8b7f0bbc1728a808b4b46dc15a8bee8b370dbc02d45899ac633b41308e328adf2484038456789de139415a8d1d08021b7c3cf87a5020a202c2b38533055a191c8ba8dde8acf495c02d8fbb055a0afc8f88dde8a2b1b7436486d50b82255a144c3b705120ee2281c3e71c3d1316332865d12ad127e045898881d71aac35080eb126215d42c08371098a07ec24f44c581d612b6498892481d71aac22080eb0d42092c27340eb926203aa253c4e50c09127e461909f121e3ada234c53b1de246ea22dc45b05d20bbc5b4445b950e0bac541445587821912222c2a1131901869e78061100d100e2068d86855305fc0458468848f07e41038205048e0aa4201400980121a8a21fc4e10acd108654d89d70e4a29c21f8ce051c4a349470c804324c10f3e353869d0c2a129c29943b39076087c02d43a78f8a018a12ac3f1074e23d2127c255049e12fc2a7832b039d0ebe43586b4864b1be4276869b0ade17044308872847716d42b341a9886e13120b2c18b1f5503ce6fc8d1d19ca37bc6ef882f1bfd02f621b80f8812b02f4528808b13be0c944aa80bd14a202548b48abe812b255404a80bd115a294204acac3012a2b0405e8a510116277c29093a90bfa110c55c4095817a294404589df03c64abc3f9879b0de202549968ab4812b0c5405e8a510116277c0f192af0fce1f743f9879b012a2ac43f587d915860c1c559866f017a294456183210fba1bc4559843f157618cc3af87f706a216342c58aaf156e3b041b9837f157a2cac8324095817a294404a8c1d01e5025605e8a51012a2474222867d0cf62ae45598abd08f23eb421f8aba81e72ad405e8a510116277c2c78ac2817b02f455a82e901e606a486040f382ca02f455a82e9132102f60b28abf01e62b0c37381df012a02f411d89df078e01fc1d78ab701d2203475a8373157a2cac336845b035e239a1d7c0f315861b9c91f423b9ea602f20c2c0dd135902f60c28ac102ca2afc0ef8aaf0476145c1d789df03520ecc55880bd041e4abc3f5877d22aa10ec55d43b38dfe03cc5618095095a19e422086690be6443c55c43af82ca2afc0798ac32196182211dc165157e2abc2c681df075e277c1e3807f03d21ca411d43af82ca2afc0ef8aaf0b1a3ab40d4c165157e03cc04a83c1035106160b28abf01e6077c04a8521030a2abc814858d089e277c75681a9956e108406f8eb5165506160b5801b01e62b0c0b28abf0a42077c17789a315721b9c0c287eb104e4f1421b8aba830b059455f93971e46277a0b2c09502ca06a45604165830a0592079c09501e62b041d98abb075e1b0c1258e611a6d059637681df094a1fb40b282ef0496277c03f910721490ece17786ed03be0ecc93792650a4201fc4d743b385de1bb404a86c304962afc29083c1077e2adc1a893de81e7110407986c3075f0c5439d8ab484773aec55740fd8cee054a079cab901e60c540ef824b157e1bc425287f30f362ad4174833081e7092c55f809507822adc21080df08f23ad455e40bd82d614548a98ab4812b02f404a84471581025605e80fd0116140c55b89df01a2078c1d9809501e502f605e8a5081fb10f41d740bd817a08ec56040bd817a2afc2ce8455156d02f607e89df272e0f1c3f680bd02ca025486740fd83be092c11d8abf1582148417783cf089e2adc06f835f20b24e2455e8437157211e407e444f8de20f0481a893c879f2aec1d78d3324dd0ebe55d8589074616742d48abf155e0c8c37883af078e277c04580df14a208ec56086290a420bbc9e2922d077e20ac41283510fb61fdc9c4914f089e2af21d7cabf075e18a405e89df0116294494187eb104e14841778950875f2b041d789df0116294411dc23b0c110ebe5608abf0b36111c52840bd956e16a4557859d157e1bac0f190b725a502560f183b31f660344376858925a6444c3f387bd075e017404a807f14a1025696987eb0fb2025401988bd117210f42218abb157218a405e83cf0e350ece0b287ed25a508ee11d81df0d920ecc55f859b0782277c55b85a50b42037c0e88ac3090a4b0407e87eb26be41643ec835115761d7c55883690bfd0ece125859d0a0508ee11d8abf0496167424f89df156e2b0c37383b28477162437881df255e1fb440885bf0a2e)) (q (ReplayFast.packedGroup 6 0x246c0348be321821f0c1e081d106562e3a0cdc0d308ee0cb4045891b17c50376291810280d3092c069808b15360ba486080d30496050c5a1806901162a6c174832d28bd01e6498860680d3092c0458a9b05d201a45af80790116092c54d82e91f961e54413877d0e6e1bd42cb843b0ad62e8203cc08b04962a6c0a78fcb0f2a1f643cc86f503ba0c745cb8be309f61d7c1a89127171a0ea40da819b15cd01a604580690c72190c22440698116092c54d82e91f961e643f787950fb21bd45f181cf171a2b9c4558b9b03a211dc33d91030496037457389310ff63f2c3ca87d90e6e1e440458a9b123a2e840348b9700f20a8c06189a8854700bc1f0884e80f3084c03c406983ba0c740a88fb92562066c03441cf8116092c54d85a9275a449c5cb835106c24ac45d081cf0a5e054a07ec0d302862bf41258b210de6022c53490310f2a1f6417480fd090a2f8a07ec08b14d2092c59082a3275a2c7c07e85b316450a8e58c90c081fb1bdc0458a690b524eb48938b1f06a20544213875f0c462c0c07e819e836702bc6fc41a391f61a720b9c08b14e2034c0a1893103460b7c599863902a61fec16b8b4729060a5c59a8173158d068e069824b16861bcc0458a7103ba050c19887990fde2b1c95c88ab168e02cc5a040d382861e1c3b5808b0366454c59b824b16f6077c3c282a316de1c5c2c59087255e3ab42b187eb0fd2145c5bf87d90e7e054c5aa808b0366053c190824b16f6077c843856316fe02cc5bc855d0ac21bc44bb897508762ddc569902b0ebe04441e9818b266e0d541a983d50e9a068c069812d0e210a8e15185a927be0d44341838101662de41258b7b0de24eb41b08b7715a61a74455852f0fd6054c3ec875f16a90a8e2d4824b16f62dfc2b1808b0366077c151832b16f11e163c3876b22a61e123c3c78704963d4c3c4cb4306262bf418a8ac7168e0c1c2b1874516691e1e59b864701161e245bb891b011606cc1258b7b0dd614841df8351224e092c5bd8b6f01161e1a3c4c08b04962dec9d68b6f0f0f06cc0ef844e8f0b2484587476b96fa3d4c5a2476793ce0f0c56e47538cae3e820adc15b13ed079e697864d1a5503b60f380ec8607079c18144c583ce13120b4c1e702d11d3e0f389a4864b079c19243cf83ce0f3a010c1e70041045e0f381168e97079c3e244e783ce139a17dc1e705f50f8e0f383e280b3079c02c473583ce24da394c1e70ed51c960f389448a8b079c2a2472383ce211a34cc1e70d31119e0f384668e37079c444470583ce2172366c1e712311a760f388628537079c14d40b383ce02ca285c1e70a150d160f383448c63079c318469183ce432204fc1e7013d179e0f385e68bd3079c2f445c583ce1712346c1e70e45126e0f3849a823f079c08f43d983ce0f620e7c1e7039d07360f381cc838b079c0e2419f83ce067a031c1e700c519f64988f948c83062c46045af83ce245a1d3c1e7074d094e13580a1088e471412983d70116483488c85af0c421904340910926991906340805b042902be057847d090e12245cf45af8116028488c887d09da002a2d2c48903b242e479390408b2f07749f645698cfa32222abc1e70ad106fe36781be89b3183c30e84d28237046c72e44cb94820f1c5d0411b856a0adc156811a8823063c4ae411b8412006c0b5811b0c810a2621e83e68413082420882350452368a104cc9b197608ac20841cba24e23cc14440f78b3a449c43d40db83ce155a06cc27111c60ab415b8271056a013c29180db01ee037c06e80d9038e070c04584d90b2e072c10582090eae37d468e8cad1bfa37046fd8def006a132a104c1f90116454c1044597855a03740e381bb1101148e12c8523009e070c0e380d901be03dc06d8597041607e404584b509de0dc41b3843b056a08222cbc2ad0a4703dc06e8597213e148c1b8459781ee4f0c291c1e701ee03740dd81c30a460dd229bc64d1a5d13ee8708f4884db1e241368a9683cf169461a91bf23be0adc0f3443f821a04c217bc53b087d0b0634e86a7058109f628486cc842307ec445859f131a107a0ccc429235d025e19c805d1029015e26f85d9006a1b7c76e93b50d221a343cf80570f41024620080430672176408686dd1eba256408e86910d1a1e7c3d281d30332041440591f124c645d40a790b50c561e1c3c587850efa06d440482cb012214dc10840578db651640e9810524c606248f885d9021a07dc2008043067209f417b853b0fea015c38d84fb0e95015e02b80970e0909f63158321029e04340fb804306721e1c3c587850efa209c0da8809176e4a9406a84fb0b5e14dc13e8596807700ec01a804319091c6e54e882d2549101654d8a93080a06ca36fc7c123dd1b7626f86051fa63d72104c371096a08241b3843711d11b661e092828d87427c837837085071634141417580fe05d2351ccad1bde37c46fd88a523fd1a0626091b9043d19f61148d10890304342ec8fce830b06147f742a98b4a0aa20b2c48102c918f631e936e8933169424c467992d24222052c06f0149196649888de84d3092c13440fb849600641068c050df203ea32bc1e526b6022c4bd463383f61f4a2d5d30313250bee17d893688b309c4797442f8cae1d3a211c5a512cd0cae1bf8682860b11643eb914e84df134c1c2842284d316ac19582691352510c498867d04de) (ReplayFast.packedGroup 6 0x1cc284821f02ce1122018c05300a200dc01880730a1207ec297906f043e059c0af82d1059a0af4102824704e209cc44e842f01321b442f886710741014e0288037006201cc284821f02be0b34284821f20de0af42778205121a1104299405180e601440b393ce80a301cc9e7805109da198c16682111f2d014604b80ad00a2057c01b826b07aa006c01b803100e61424029889d043902b6276865f02be00dc1ea8073038e3e5c83785c3121a409c2248015009e0924229884a812f07ec28482d1033e05cc2a9805180e6071c1aa40378a1200dc6f785670f6900de2848073043e0b340b382bf0062071c0dc8d571bbe37bc15e868d239a11fc6fb403180e6071c284906f043e00c48138037048e503201bc50900e641bc1ea803106d2071c0dc90270932087c33e803700a209242bf839b0f6203dc1d0884b07110146284807320de071c813821f05a207ec41f887f038900de04780ad1be632b46ab8def1be200dc274834b0f3e001c1b64031812e01cc284821f059a059c089804d00a213ac3e684b90806135401882bf022a35cc6ba8d6b08fe0d2a08ac20323261d4471e86511cb1044e04b804d00a201cc08a8509043e0b340b382bf03f616fc32386630882355c6ef8def1bfe20848c98df71b76257c1e2409780e60f5408a8509043e0b340b3867d038e06e40e081fb005e0da404b85bf088205a204bc08f09aa12e427684ef080632b46ab8ddf1be237bc6ff8df7006e07c408983f5012d0f56284929687a747446ba43c588061cd433282148083010c020927c8207307c9ef402d9bea388c65a8e27005a387a06cc0d902050eae6c4825d1bb90cd61e28b90841325cc1044287845e37fa126c729043d03d60f180f4841328c416e8a16831b1a940cf405f80be307400d82090dfe49dc78d805b06ea06ec331865d09de0eac1568f3911c60c5400a8017098a0da40c68505088210ec3a780190c160934162418d983a006c10486ff1e3606ec2ab820906d20ef41fc405f983a006c02f87b70f72002a02fcc1d00360cd40dd83070dfe017c761818d00160adc43586cd002600742c9418da79e155c00e82fe80bf0c1c75b818d183a006c19a81eb062a1bfc0fd86d50da21434143841f0b461b3402f8013241a199c79c807519e221541b6403f807e00e40228c7c8753100470543679dbe0d9c28785fe84db0f0c136423d831208f42fb42818d7e0a021d3d0dd0e91089e6d482271c8505a638d8168873f08d465a4381807a08621b0d39316250d5e119902686ab3b0c837414f9406053c4f943539c7609746e943458eaa12c4387433382da04da13cc27909124de2196c42908d90c9623589468643064c4b240a18142446218ed07b00350bee1c084fc85cf0b3c288821f003e18c216dc24b0032222a0a1c27b0286224a12bd10504ad0b2e34d86a5064a139a145c6a90d3e067a121cd2d07fa38ca11bc60f0c3a22a20f9c1f312d635620f9c0450082347a08cc119108501661458058839f0a6c10f41b587e61e0498241a7873e3d94678419d9ece10b41f241578b3e26347c6805a829f273c0ab814f0fd6067418a8a04833b1dbc04a414f8c560b9c0a786ed0e6e1df4413819d2269055e31582e7029e1bb44fb81570e6e1df44138597033b229c165415793ee1e549ca411182ae0c843f587e70fb21c5496f8110827704ec33183568337102c8d7413b8a624b0c09d419984663b0c13e417389da17a42694153881606620a4c545260e0d148e1412588c20e9a07ec4ed0cc614ca078c1e1250d034e0a98b3701a603c459f40d38876034a078c06901e229c45058151276d03c622380d381e22cdc06980fd22d229c207ed1e700d2282c09287eb0e6e01fc07e4125968a034c376806914164c7459e859d06be0edc1bf8b4111562b1a07ec12501fa2d140348a0b0dda44d40d8909c824b05ac06980f1166e1c0407e8b4500d2282c89a946b078605245998b3d0c8616741af93e529120bec09282db01ee42ba078c17314e22d1437780691416078407e8fcb17c64edc03f81750f3206c439380f1033a2b1a0b9c0fd00d23f2c3cc87ef141607840698b4502e60f0c59e859d087a2cfc3148a77250e11dc28b85cd28a644045a3847b168105ce07e90c082a7034c2d68923124e01a45058315060e2d1c5638b350ede054c05b824282a70c541838b47110a2cd207ec15301fa29c20a9c2ef168903f606980fd22d22cda07ec2eb1689034e0348a0b16861e242618b368167145c08d4069924202cc04580d300d2079437981730f321fbc07e819b02a61dbc5a3419b81a601a407e808b016605cc3cc87ef03ca1bcc25283c10ede2e4207ec0d300d2066c07e9392833702cc03480d3158e022c0b981e50de6054a0b9c6f320620ccc54f41538f321fbc250905f015d03f61e08adc816702cc07e81430cee07442ab40b3833603f4069814300d207941e081730de60cb404580b302a605bc9b587990fde069c56e88ab1715069e187846283374e4c06940fd8116034c12580fd00d21a2c196891b03ca3f2c3ca88270f2e20440da81cf0a42066c3cc87ef0eb61bcc0d389510be61b0431286270b7615642b0855d183e398420281f30db2262a0f9c4b303e207cc11b41cf8a420cb448d81e50de6069c4a886c10c52189431385bb133e26842b0855d096506d6069832d0116)))) (q (q (q (ReplayFast.packedGroup 6 0x155c80041bb8cc60f5c07e41b793ce11f451e41b18cde0cda071c0e314d60a7459381b103762cbc0db8b210ff217f45898307161616e404a41b783762cbc0d886ed053a2c9c31480e314d6077c48181b71626070c23b848d14ee025459487eb0fce19b40c583050fb21f749589067060e2c2c2dc874522da140419e41c3838602540dd8b2f091237e20e1c1b101c60bbc53541bb880a06de0d886ed01c629ac0ef829d164e0bb49ca8795104e1dcc28b93c4836306dc5978b2d062a06c20dbcb2d012a06c40718a6b03be1b9c3b784890fce1fa43c1873f103a06ec0c4866f22b216e43a29041216a1ce478185d90c06200c77441b1812a06c42438441164106c67c48b1281c7110c590808b1402078c0718b2f25821fcc3cd858f08062c4a071c08b038621543d9809501c62ca4248837f20c60d8c465808902cb06dc1cc40e388862c8404581c310aa28041e181e301c6062c14e8b27079a121c2f686291dc621643f587e706a21f6479587dd224e109422b816515fe06c41228280838702540e18b2f062a0d820e1d0b90fe61e6c85f81c31625100e0e1809485bf104435d429d853a10f4535429d812a100c597829d1626103458282df25711036201829d259e0c6a14ec403165e02542068b2108722cb437287e70f061fac413877d0e6e1b9c14e8b05228218ac453946a853b0a7476f440d812a100c597848903a6250c09787e90e7e3edc0dd4403812a100c202840d08722c82206d3491a2e0b7c58592cf1609100e5968095080617b43f9879b272a101618a8b12880710dc590429d852e0a748ac8b0a8387241c481889903770c1c58540e3888e2cb2038c07101c6152403a814780a60dc2071c071076e168407180752586051a071c3b701c611040a3c6d10d92014c273837081c7258c03883b7077206ec3648f1b0d66070c81e80e3038e449c0e580190b0207c427e8423223240fc39592270b8a051a1f9c4f30e490fc602d87f113023ce21f0c48d27e90f561bf943887a7122444c80b720810f166698cf30802339a1d4ce39075234aa0dbc08b036e07042118f80877b1bec2d343af87060e6a0c6cc85190e32040c68c7a8393382c68f8e0f1b3207246f043ad84ea238c2e4404580720114648435386a635a21cfc4f70962009a1c0c03906990b9e36382e6837f1b140df435b89de3e5a136c40b04d90d66379903083df071c0f7431d856a0adc697426f8032022c4574001800209ba0fac1f508d1093e31987b683fb07f4127423b89b608ea181c6f7075d00862c0802086030574180428f8b3e0a3a136c1c7060507be0dc874a80c709b48cd405380c607bc20680531ba20dbc498836b0036003c0c084470112110c21e85950c9e05ac15e84dd07ce0d641c0831d00320bac1ad912a87030064197835b853e2502031c36f06d610346e880530036003c0c0818302fa110c21e8e5d0036021404489310c9e00641bb912707020af414f942500c50d6626e8f6706160c7668e8def17ce37da0f7c40d1ba2014c00d9169183a3ffc355943b2612006c0c08fff0d8e0dac221843d001e07bc00d808b22d20c74576907507ce449c499435599161c24118832886230f4c6b542d186fe23f2167c4430035014e1b7811b081a1ba403584f1003607ec0a18181088e110c16886a50d36014c68782cf0d9907ee0fd84c1043e131c2f2896085a31a0431041af862242e40d788f70fd10b06249861a84930f1c00740dd81ba03fa0a1c1431cbd091e45493de847f0744145423d95ea0bb452d42118a4e08fa01fc03f23c2324c0198cd883e30e648fb839a80c722440178063101905a62f1892a82b33cac3c1823c815709648c940a7814e018e0558062829b198c9f941379be636346e0411589ca097c61080911ba9044e42a810b91fa046a084d09f1f1a0ef207cc1590b5502b627e83b90bc6179438140818e2604bc03e402d8cc21a9c4a5400f82d20ad40408e05001e0fb40168d25264210048c88e268103388c08980f8801f003c69282b502d1003e0898cb5001e05b46fa400f82d204543968113196a00d400782b3026e04346f1400f822632d401a8e27015a1ea438c879f0f561c1c07c8e2309de1e9c0fc83691c220174040802d1c4e3814a2c8de30bde044c65a83691c2201742728339022a1cb44058035079630f46fa8697045204d4007800d021604246cf81d50a12134c29a81f1094e3fd43a686e30c9214040a6835901a23ff41d6866d06f905361e5814d084907c602e84af0ba60d741ad842501a21f643a34115822a1e946af914b1c0904563d28113196a00d415b8e27015b47bc702402d82d200b415a8d24805b04540568115022600b20b4c11306d9045608982b706d9044e6fa81131a4a38141b78e23022a378c0b48e27031b193493341698226349408a8de3021a0dbc7028583009613d400d944102d605a41f683f72642387c2f182590116111c21e80711296469c34583f082d3381471184db16b104561b78583022a0acc71341159c0a044c692836f1c46136c0218df50c9a006c0b58949088610f4281411383020dbc7118113012e367c1158df482270dbc2c140f9873e37d2056c36f1c4e381470f83f7021e32d434b8df481330b041eb409792623dfa039c3ed207e3dec12a40538d360632028c37101f2465a01bc213048d00c61ea80530062) (ReplayFast.packedGroup 6 0x2dec1838b6d031219bc0668b971dbe0a5c17a886d0f1503360c4831f05de01fc37181d50c520544836852b257644cc87d87330a36147c2fa80cd01a21e0c8b6833b0a7e42d2037c0731746041c5d0806f01af04c412c80d680df041c5d0807317461b8c5738b7b026a01bc9cf8b6d061a035a037c073174604d45738b7b020e2e8417586e300d228fc0ea80b7164201bc85f8793103a1e443c187990e8619bc4bf81b1216a3edc8b38f0323e21494774413589122b9a039c107026a0c545bd8073272504d60348a9b01f60c545bd4107821201a407d84471535035e57380e300d228fc24481a301ae041c5bd873f0f26163a084c10916f504c61898b2082130c545d18ae700d228fc4d389ab034a0c1c5b6407382122b9c098847d00e504c618a8b7b17b22e8418a942f16f5042618a8b7b08ee111c5d081090f3250ba084c7ef1b71035e5738c1d01ae11dc244847d174601ce0398b9a81af038c60e8ba101ae041e0348a3f016e4ad45b6837703aa305427f81ad030e2e6c343843d06fe2e5c23a8629203629da06bc73f0fd201a451f81d5183a29dc5d0407380d20ddc5d08073087a0dfc87787d9172e4e0c8f4407397421bb43f58069147e01cc1bf931d171901ce2488ba10fd601a451f81e301ae2a6c941837707764fe40698b97019e054403940d78f7612448f4867b17421bb43f58069147e241498e8b8d087a44041b1816908e60c24044858502c901ce24887bb20b6061c5b6831f0e8d01a6083808b15362dec174945f0632022c54d8b7b03ba2b9c034855b174501a65bd80e3021201a433d8491220644843c88f2b02622e349ce8b6d00e6035a098c1d1065504265bd8b9b27322b9a06bc06904f6035c33c841881af0f445bd407381ae24c4084933900e5035e0458a9b1262041c5bd80d71642031483482e90f76517a06bc10716f60f440838b7b00d20f545c680d720b62b9c5b6912102b21e42083c1eb126203744908b2080e704c45bd8ae701162a6c6dc80730fce2e8ca2f8783020d04c657393f9171a01a418a8ba306260c1c071876d16d904264988ae7021212240f58ba3062e0374071410995ce12245d1807396f6022c54d843b17420bb40398b7b0dea075c20e801121820cc45f18b9b0f2211dc79593f9171a0ddc034939d06322c82083c16b11b23b7c967829722b22db207dc2e9147e01fc0b5801b195902e6067867280e70c3c5b6406f861a2db2035c20d016500f601e821900de042202cc8d3072d00b607d8731026a1004021843f017237b40988107001a0fdc1f681c3025200b46f2836f00a6010c8d78d8102a610742258de7081e0164374825900d601cc6d58db11b5a14e411d407389b6096402994570f3e1e8c38388011dfe39247268eed1c8d01ae7278daf1c96395c28e917680b3010c02c8227044608c46d740598c2635246b683431dfd00b61b7810700d6178c8d78d8103de10ac039802d1ae239541188740805b117c230801b03061c1402c8233096a00b2039c43d012d01ae035836f1ca605346b786e909ea025c025868100e6050c44e414d846238fa07dc731026a010c21f80b907ee37940218731087e070c09a83ed0262041c05c84011bda379c2f191af085603ec08d813f029a16b41ec826f042103ee3988135008604c40838401087e02e46f681c31bce0fb42f18d8108be054c8d7842b06e2053433184ed01f63e5a05cc2b10e6204d41fb84010eb204a405c81df00a638ec0f8832923ae3b841d58263008e24c44a741f18056006a0efc731026a02e42008d690e6204d42008287197d02e6398813502523d9c0ef80430e6204c4006813507da1c841f393b1085202e413a81f104ce07e4270844b0802010c09486891ba638749eb919483f304a466741f187da0f9c20e840111c604a465f83a9046a1a8a05cc129078a1004021894d0171077e398813503be0fb41f3843d0035077e0948f6683870ff409a41af8f7e29520d2c1d50ede3c9c1e941a3891206ba0afc4b7098e152427e413f882613b41e781ba8267427c07b40eb87b21362057c7a9016e04ca039c30122e101462da800e8057110c14440219242070c4988269004210dc1b8802b13520e4c06180bf00e60c6c05788e500a2057c15240af838612b44d44073935203ac010402b838624c40108371086e092c18a81de8043008412581c3126202bc36786c507e600ac1c7839503e21a1c3bc8f53063500ae1258021015e1b3c36283f30056470c0bb81c300e6070c498824b00420dc4015808b08920d9447084bd27c20e640618216815f24c4015824b004212f40bb81c306e218b4057813f0726030c959836508e504fe0e18931011641a44708470815f18b40e180af09e60084125802b238605dc03940af8056092c01084bd02ee4c242c38549027e4c54057413f838624c41b8813f065a4aca09fc1c31262022c1ca906911c215f2057c1c31262092c010802b238605dc9788073926201cc034827b0ef100ae3169153126203fc0108931087609a418d8419015e070c13a88ea8043070c01088330dee15d42c081c31262092c09f81a30a8a142c1b840218116112412286a10d561abc0e880210d2207e401593dd03490916321846683bf4c2478c41c3838607440ef85570d9e1a620efc1df04961b1c36784e683bf119c0e1c4eb04962484984851525d6)) (q (ReplayFast.packedGroup 6 0x37e613854f127d02fe23b81031242003c06f80fb0042015c44b8095072e010405f81af077a1214220885b05de06920d7c10308ee037c07d8057017e00841cb80410362169c33281ae8363248423b810301be03ec0108485088206be0d181a481bf015c1b4802108ee01049ef8c1f01be24849c48b2a8207008408141ad835e37ba081c92100ae26a4471893100820da434280dd03d606940d681af0c02011408141af9ab208bc657410386963f4c08141ad9ad208bc65f410388ee022c1fd86930956191ca3c810303450696490805711c624c4020868508ee145c0078c2f1bde37f49b68cad1bfe011441883fb0f4a1b7c1cf880b0ba617542db85b1246212aa0d1c00f0116092c22a8840822f0fb409781171a39015e02b849e8333505ca0e8f971091065e0b0831a8317452c3d188010f4a202c0138693096217642e985d50d2a12ac61485210dd648c42d8800e82e716d417b41698496006400a857682c30c640b0416583162daa0b0c24b241a05840b291870c1105961b78161a632005437c824b003215dc77d88b70b9504260f6809e81b30ba47ed4057926203fc02b827101b20c3c797893101fe12dc2778c27119e1ee408d40d980ae008449880ff26160adc13882ad03a2260c76f82d31f22238c1c886832559015e49880ff0042036402b82b704e20ad415688e3023624c4985810902c250544324161801e022c125884108de16d42b18d2b1c72382ca3c8c9680af0ab401082b7056a34746fe8139126237fc6ef8cad00ae37ba06cc021126207ac06c89a882b313bc98a415792621fec169407580ea0b941758b5282a7005472d8995075a4eaa0a6cdeb19c6097c6df41458df20c220a1c40100ad04fe496839a826b005477e41078aca06ba080c36f01cb00542e44077802a13cc13991f480c315bc00a84eb020e14ca00ac57f0ae215e4125801900ee17042e1859b0a4e0844020824f093604d400a896105fa201c15e889f0e3500562bc85710afe01dc2e085c30b36149c12580190422093c09a85e70936010422982bd002a16bc080801d100e3bd444f88350ffd00562bc85710afe01dc2e0836f0b86166c293824f04960064108849b008204d400a82bd0d9e06fc11980611d86039408c85c70a9500561258019002600542d783b305fe1f9209ac49b0496006479c8fbb002a233408082ff06ad01de2bf85710af2092c00c881301d60eb46e883f10416016c1b8863500263adc289891509a604d4150807681d7014c005407793360d9c1da8383071e092c00c90e506be15c42bc805b0a26134c03b857b027e06e416687f124b21b2c0a280f301d6254c2a08a5905da265a09fc5710af2092c00c805b0a26134c2bf883b054e152c1464135826a112421885710af2092c00c805b0a26134c03b83b30542087a09ac05b086e096a099c6c708561cd2098c1cd0555049e3068176821337f471b82351979041e28385050d324c2207ec2a9064103d629e83ee80df01bc16a40ed86d2072a070c67b27fd035e06b930881370f1c07a407596ba0b745b9406da796341202ac0a327b5010602080190cc613b4036836900aa252c20582cb00ea072c1f5809b072e124431d8d80813701b433184ed00aa252c44a807580aa198c2768319129501561b4806d00aa04fc03a8397074209ac0e5886680eb198ca0e804100320b2c2b7807480ab010400c86630a4e0154165856f0a2a170c2b8817280ab0adc04d86110a4e010400c84c706de17940ab81730df2177c02d827d0f1a114c1b4806d0cc601546f780eb001e09dc12984492276018a02ac09b0c22149c02084c706de17942ef805b04fa1e34229806d0cc613b402a919304b20db407080310f9a48341d940e184b208bc06286b7196e21a41fb8c8880ab026c308852700820064263836f0bca055c0b986f90bbe016c13e878d08a60da4036866309da17cc28b80ed057e087c070801300aa04240b58253074211dc1b680fd01d635547c483c305861d4c5b940fd995a35dc267885681db0dbc2f28d551ac2359c022926d1f263d2a075c9112372082204dc52700da13b416d8f85072e104c9fd85ca80db03ac04d836f0cc613b43108c53037617842ef81c500d903ae02080190cc60b2c07585070e3e03f2075c041003203b429380ea81db198c27692fb05150316476912a816b1c6c09e81968137184404d406d8982016c0ab806c8137010400c866301360b2c2b780b52875026e1b78041003213b415b809b09a614241ba40c380fa0bbc5c9409b8cc60ac4209839706de12fca0e854d00b601b638f81988083031412583691262022c33184ed0be6145ca0b813f01fa4bec10a8f97283a041c0108247072e141c79780c3017e18fc1c6844b0262252c1eb886702c245741f68417024e07040dc81c708e20a54076866919323c84020806d10ea158ca018ac915ea2b7c566889b0b9d010668e88db092e01041a4879f0f96026c1884127a6ba0a6401782b1024d04c6045861f026219ec224935d054504c6045861f089210cc11f4109929611248e28160818b0314083c24b027e03ee01083a08173076c05c40d7a82e0b2a066d06f026600741fc40739df2080a037c03105ad01a60838ba100de0b940398ba300d22a6c06b945e80d301a407d810880df01cc5d1810717422b9c0348a3f134e2d7c0378a9b01f6) (ReplayFast.packedGroup 6 0x131480040178ade014c00b88d50015005e2b7800d028e042c1af8071023200540bb8f6707ce3da400b91a10579042e2b7800d028e014c03881190016046c46a88ef1ecd01c62b7800d002a05dc0388369001e0bdc092818f02160bda092c07106d20dac279800a80e30034038800e82330054278814880e3005417b807102be0d0a006c6b30ade00540068315024a003c17c812b078e06c408c83771f1104661bf906327f247a40c8819b023104ae359801515ae1abc00a81af207e046407e8053087610f411e8ebc824b003400a82fd001d003618a856f024a003c07e839301621acc006812b002a156403482f7078e02d41dd864101a6076c0d5905d03a9049618a855903b20054006812500d2421c359824903ae07ac7c4839906fe06da092c1d90d6600542ac84871f8233b405b831503a21bc48438f9d03e21f9c35787dd073209541b9837f07960a4402b400d8ade0494139801501c61bc404a8f9d0fce1f742ac81d9210e080c359800d073203f4095c6af207d0036243837306fe07147c3829103820f2c21d843d06be44ec00641258ade005412480e28233095481f91fd01fa439205ac3c703ad02361b5912680c7023469540318a6e3472000c36f00b6149c21e80630002005410d878d006210dc1b4871f086a07b40e78325092a06ca000c36f00b610dc1b480150a5a149c0268edf035244ec97785ef054e16642e58701070a00041cb80a503da0492031c36f00b601041b48015003e10f42968527087601340318edf0352190c89d816725de0a9c2f785990b961c0400080b504d60faa05ac9830e39018e007801504361e34031404d88a6039200fc0b5003e0dbc0a0805a803f04f405a836f00b6149c298804d01fa058c36386c9003e087410f917d0231007e12c82b5003e04ac026890d055e4c4a0b1c36f00b6149c77e821b20de058c91384c9042104f629880b506de016c09e831303260dbc02d80b5028314c416c813d88920abc76f87ff279d02d6221804906de016c284813d0282223c38d81870e3605fc0bd839b0742029c23280b4830f0654187945a8093114c0bf836f00b6142407e852d0886069c36486c70dc245a412c80c1056a01340588447001e04f419e823f053601240c38853018a51c42a3423f86de016c157827c834f3bf410d8445099208fa0a7c259034d0236046800e808b07cc6ac80451b85006600c827e801b00340a74109801a04221c1c00d27b10de6006844c810300340404377801a266202ac00d00a9031600680c481eb003407a40c3801a030a0afc01902bd0db6006891e80b3006402c4063801a018a07ec00d01f906de00681b686cf006426c4071801a01c207cc01901f1044e0068112815b006405642118032084217dc01905f50b0600c82c082b700340ad4279801a09e2050c00d01410d960068964846f006411b4361801a44aa1abc00d0ecd0d2e00684ca85bf006416f4193801a064a1a1c00d0ad90cf600c8550867700342104337801a15ca198c00d07dd0cbe00c8760865b00341bc40a5801a0292195c00d0ff90ca600c894080fb003403e4321801a18ea0c7c019031d08260068208863f00342f54317801a24ba14cc01905310c46006920c860b003448842ff801a0cba033c00d00cd0bf600686fc85f3003438942f7801a0dda110c00d04410b5e00c87c685ab00344a742d3801a4f6a166c00d10f90b2e00688fe8483003412042c3803223e2154c00d10a90a9e00c867e854b006433b42a3801a28da14ec01911410a560068764851b003488c428b801a3bd2144c00d172507b600681ec850f00344ec4281801a21ba017c019005d09ce00689fa84df00345024269801a273a133c00d13ed098e0068a02849f00344fa424b801a286a123c00d144909160068a20847f0064269423b801a2832118c00d13c1089e00689f0844b00345034223801a287210bc00d1475080e00689f883ff003451c41f9801a28220f8c00d144d07be00689dc83d7003451a41df801a290a0eec00d1429076e0068a3c83af003451441d5801a287a0e8c00d145d071e0068a44838b00344ff41c3801a28420e0c00d13f906fe0068a188377003450941b1801a278a0d7c00d13d9069600689cc834700345264185801a283a0acc00d1105055e00689d28207003451540ff801a28c207dc00d13d102fe00689ee811700345244079801a28ca039c00d1495015e0068a2c8033003400c404584ba01cc32540219a323414696825d12510036490805702b2248402b8369004201e400681cb20d6248402b8369001a072c03c804100421a1405f8044801b01e402b804100421a141b480bf001a022c022c93101fe003c4be87d1277e1f3c022834b07221e7c11787ab1aa203768d88d5c8117015c03c893101ba07ac00681a301fe092c22885571b6a0dd2006c9211262015c02080ff00f200843428369017e003c1258df91bde37f46ab8cad1bfe41ac6f8804506960894228879f1b2e04146da8557283a0e446138df305e20be429c83a51af6377c006945480f3214c49080570082022c03c846f0eae1974220852f0a524c0c39189211262022c38e87ff26824d0c08c407983d6015c03c8509030901e60f589211262015c1b48041011603ec15e81ff22a621d43bd93570cb201e401740fb9242015c045824b055e454ca0b815710e9))) (q (q (ReplayFast.packedGroup 6 0x69e000834a834700041ad419f80020cea0cdc001130d065e0008330832b0004196419380020caa03ec00100f9063e000833e80cf0004033418d80020bf20c3c00105f10616000821482ff000417b417b80020aa20bbc001283905ce000877082d300042c8416180020a8a0afc0010529056e000828882b300047cc415580020a1a0a9c0011671051e0008a72828b0004554414180022d2209ec00103a104ee00081ae826b000456b411580022d5a080c001170d03de0008a7c81e3000452d40ef80022e0a072c0011695037600081a2819b00040c240c980022b22062c001154502b60008b62815700040ac407580022a32037c001170101760008aaa80b700045c4404d866a077a024c5b5002500fe0f980451dce14ec6a88d190eea373201dce091b9a38c4694804302e5007e0008840800b0ad400680410026001420a803b04b200fc135801f192235a46ac8d631aa21a4c0aa403f801a0e8201dc41503260e82002c00501fa00140068013001e0da4020825904d6007c6488d691ab2356c6a880391e9614ec3cf927f0f561a4c6b1839101b900160068013001e0da4020803b007e32446b48d5919aa356c0778f4b00ba215c3cf87a9020a1c844148d510092096400282af1aaa355c1718c08809300040078d5903960fac2fd82f6803f007c01dc015006b08040d64015802a02ac07e40158026460c100801318fe464c117913c8027005465e8013003f060400d401d856a004a00ac013056a359c1178dfc802700046968013197a37f40b68015046a08a471b8da500820d6c22084471c1a2674007943d001100566fe8d67002608bc65e401380363834696836f1bfa38dc41c896f002638ec70680011a5a0acc6f5810d0096510418984f502d622d41f6824307ee38b41b58447087a178c00791a7015a03d2009c01b02d651646f58be7005638b2000c0e50002007c1b7872b008200ec00a80130736149c296804d00b604d481383eb1f0a25e401a82a1003900d600a8013009a000400f836f0e56016c81383eb026a1be4020843d007600d42988517001e322c024405b828e010400f859b06de00ec01a801500260e8423b80010a62003c026827d00563d9c0628ebd044100ee8b48000806b110c000401d8a62003c0268209078601d2000c013002a00041cd804d108a484c00e800f0a6201bc1d0838700b601041f6836f082a166c2048d1d006a00ec4c28cfd02a60ab47dd831b06920afc178879f020a18dc93181151c89000600e80410a62149c00980150b360da41cd83a103da00041c4830f0192093200ec3150a62000400a801300b60e840a08701008214b41b784150b3610241f882bd003a033431e830702be0b6c0cf405b86260054009839b009a03c402d884524260e8412c801b082616f202dc53100021be40b4870d0036005400983a10736016c193909f071103c6298800f009a01ba064c0150289007600980150436086401e84bf003a212a009c101002501261b0835705fe0b2c078862912022e62009c13b002500d604a83792572056a009c013088600d2009c03500b603940098049009a003c189806f860a0f0c32240498a1205841d6819306220104837821f02821c72009c0151bfa37bc2708cad01ca00d41f685ad0a5a0e043d1880100260eb479882590191004e02d80e50a1237bc656803507da00546fe84e107021ea43ac80f7009208740098d57002a475c16a906a8093058400a859f22fa084c0a3814100de0124429825907ba41aa07bc05b0a121edc9e7828f00260b52024c04f0f5d00d60b0803501ca00060008448806b05848b4804902ee3e040bd825900b6427c0728041001e04f40a380f704fa00d41c88495005611d201ac0150b5a40fc0628cad1bde37f468e936d006a12a20bdc3110c1203920bbc049055e039402d814704f901268b48161037a409c129804904d60eb40bc81968093005402480e482171a4c1ff810a82eb06c41e183c715a2013456b416792e213442008dda8187003c18a844706321104006813b0186038c196816708ee0f1c0bb40c3862a111c220800d018605d40b3847702ee3e240e84177a6b6003430a86f70de23e2425081b102ae0c243f4812f00ae1cfc9cd4175801a185437b81d71f120c240db40c38882030c1e3806881870c54006816708ee05d41e380c282eb0034220843b02ce111c30a80b702ea197429781771ece0f141f38459275d05de18c830f056a4d0414581fd19e105d60068447003605d415a800a82eb110421d86151ece185496186f706120f8a0b3c6150dee1ad4152830280e301c402b4163802a470a00fc015003d04ce36a8132823312dc08c415f8daa0b9a0a4c1b904d9051e00a871e828300543c6413d802a4b2a098c00d0c31024626f80908257003446e4127897207ea092c2e902e9046626382fa8217138c770834520c103ce200861681d70f1ca4b82c881af08d40c640c39f122b5a03bc8bf04f101c61e6810280c30f1ca4c401785120bb403e400d8ade018400a800d024e01c403b9309002e09d416b407780c2187c0064071802a151414e8131039a035a030c00d00e2110403040718ade003422080eb04ea235421b82ad023601c4079800d0ade374422191a1002609d400a800f0d8601dc46280c280e30e3c12d8146802f110c4c4400d8ade003400a9309002e) (ReplayFast.packedGroup 6 0xadc0038dff1a3a30bc1568ddf001a004c12f8090801301a42b18480800f003412c8009000e006c0c1817d013e0b4a003c021099a008400482b7055a004c12c812102da00e4012839105a6003c691808f1e961e7c03b800706d23482012c16d007234bc68d848f1a51008600482ad056e0084657825911c608d449a402180120ab415b8021004a24d411a811c804b09644714021856e013c00982591912347c6978d1b00720ce427081f70bb2009c694839105aa0c44169800f0f5a348c0478f4b0f3e1eac00387f506f6348427c83a306d24d3403e4009804a00240d18041004200b40188229055a206a018c2ad00610026010802d056e0022018c11d195d008601082590096082a010c259096e13bc018801b030605f401080a90067036c3824031805a13bc27a800980120ea40188235197d00c62008235195d00b601880b704b201ec92b802c80630ab405b8013017e34ac15b80310066053469740bf804a068c2b440b7804a02dc05f81a3056a15a205fc2b5016e34ac11a8c88816f0094009825924ae0adc1b58063001e060426881e7021d00b601680b7056a134205bc00f06d609640e582cf02fd00b60098c8919760aec1568033197e19340a6400980660024156811c801302fc019801302520ab400480d719dd00267ae87a9005a02dc004411d9956101c65f40338026135c4858caf1c16339c7078033055a19346f09175103e0ad43978d1f02da486a05fc16b02da006c65782ad1956101c15b8cbe817b04ec2b180be812f016405b809c804b00942238108804b00942238002804b04741568447023a004c0128dff063a025c00d8cbe812f05b43ce8058804b04743238013017a37bc6f082b51a3e196c086812b00c600940e4881f012e1cbc1998cae82570ad468f8def04b2495c657816d00b209dc00740bd8c8e004c12c813f24ae05341fd83f5080202f41f6825924ae00140958d26817b02f481f414d89be009440f87a71eba0d3401c8c7e804b137c012413f89be191c03192210f4a202c012d175095600942b1869300d210246f3411d9d560474157801311e2191c48580e1192e158c099c44100d104767558013008a0af42ec8447002a242c2aa80270b12105408b806300d2158c36e411786de0012087c1cb02b5036e08d828501b5042615b80411311037e00a8cd319ce33cc06f82ad19ca101c67140df802a0f146798cd319ce037c2048ceb021e175c66a84e11dba0b1c08e879f0f961ddca0340df8ab2000c03480170ac6077c00d807f0d6d00562ac8ce7056a335400d801480c7018c15a8988817b156415a858880c7037c2ac82591ece059c05e8109080232242ac83eb001e018c12883a310e104262ac8f6702ce096405e83a91a3e32bc00782771bde16d40b6815481c323c4200890a81bf37fc6798e0f0ab2376c75584d70006096415a831d1ece02f465f816d106201643d480b7005902f61b581cb07d5027652f856301e101660f7856302a901166aa826119c5005e54f856300d1000e00b800d0006011415a800d002e000c12c8021061e0e72010c2b7055a02f2001c003056e09641908311002e003402c80030c3a18540cd4003801a096400b830f21b6005c006825900420d941908013013a037c15682d300aa03841f28109207e38bc69783df1c1e38746f685dd00060f6a084c02104b20c8404e800d002e0d9406f82d301c20f9402a82ad002640fc03485610d16256c3028819103e1f2c3d383471c12380c68f878f1c0d037e00981f327461f3c1a980270ba2175c7b480a2813b005c12c802106ca40fc190800d0026107406f810903e64e8c3e78353069e009c3cf84af0ba2175c38380a3013a0fa4070828c8213005c00682590211037e00b800d04b2037c084c055072d037e00b825900420d94006801303e64e8c3e78353004e175c21480a39ac209746e5409da77e0d743e84045861e053a010c43704b2003418780211eca2422010c00d1212005c30f8259008a0c4407e841b0642003402c83ed00aa00849df906b057a003c0b691f900fa44043f14045801a0e1a00bc47704b2003c2498491014602c419083650722005c03e8963077601140cf82d307160c541b3819d0211005e051825909260d9419080b10922003c23b800d00260114169809d062a0c3c084801727a208dc0ce818d00d202d42db813e802f07b40bf8187032e045c0618016808b028c12c849306ca0c84007800d002601140bf80811a0a097435886ad061e34647b3813301bd011605180b10922124c0078477001a004c022818d00d216dc18a830f016a04fe9cf816523b10116051825909260d94006813f00261a2c12c86b1061e49e412b804508020d4a09fc01304b2341412e830f04ae3462051c0a3001a1ac435682b504b20c3c15680bd04ae04fa05ec96d09a2376c0a6840712e1028e249800f08ee003412c8cf1014601f4187825681470034678800f04b20c54187825702fe061c0cb849d0186056a026c04d00d101de03b843d017a00341cb80a305a6002a05ec39106e2096c08d4077801e06bc1c883711312046c15a866b213e096c47e80bd085201da0d7c00d072e01544c441ad82860ab46ef40779ece05fa000c00100ed005e0008016833300040cc40818002020207ac00101e901a6000806881c7000407141138002044a0d5c0010555)) (q (ReplayFast.packedGroup 6 0xac03c876f0fda20440018267027a07640b98005005a417c0cb81f10b16421c0f480250882075a012c13d0a3201e42af827b05020094186824a804b3ca42dc80250b4900b63f688110fce3cac09e8225005a065c0f88f1500d6176a016c7eb0e6e04f40ec8005001a0dfc1f0843b001e0b4405a8103005a01140dd9435006500ae0ec8005001a003c0cb83c720be0f84168837f00b6054c034811b0876258c96080cf0a5e01bc15387eb02221cdc08a8045286a01d2012c5f90ec500160078005026a0404376813d03c6000c0718197001a0094015807500fe3f9c034843707c20c64037818f0c5d00ae015844300d100ae00180e3005603bc21e803b00dd00ae09e81e305a200ac02d80b31345009600281350202000c0718197001a007c0b4843d088601bc03480250bda1f9c3ee8031018e00ec077837f05a20d8c3bd802e8077128c18c805a806301a409a800d02620e6c01583731f0e03ba002c031078e03fc290800304ce065c002935b006600ec05a8319063e48b43148437020500ee4d180790056015c23c922d14ee1af4314862b0fce040c0dd87dd03620d7c89d83cb21e1001601883c701fe148400281bb0c5605ac1e386f1036200ec91485ec800b0f1c0018267000a065a018c3c70006099c0cb83050412001622181d702ba46e400282df033203a4073811b002a1b0a002c4b5040e005400581ab000a00c2022c151025e05c2021c00304e6099c9a48094807f2e9ca548072807b05842d9815a807700cc22181d68073208c1b8403380660c4c18c81ef034a33240ab402b892200341609101005500ce0018268805b1fac3ec875f06a20ee41db80cb0da20442015c37f20c60c2424891e903224fe48d740298de61634170883d046a1da2013c0151959009606083ae80430d441df4019815a0b8c0a2401580420026029836f00360604221801500120e6c138858302fe006401683548033006c221801506de00840298009073609c42c1817f030e030400c83970306111c0c0811b01323dbc0128341062603d2012c44702b6110c0bf843d0056048c993811f04662bb43dd8623032e03d498d80668013005400d8183010a05f40448443088e10f40c0836f0236008412c8053014e00640048127004a05fc01383a104e220e43098187036a047c052803b091600fa013d1a701321ac47b791c505320a4a012c2b70b05002601c8f67001240fa00ac01b02fa02241b7811b06d6023400a803c8043014c1b780030036003c0c0843d08860084089819502f638ac36b83a88043000c02480e2802f000c07140158602509414f8328801311748d38671098e3d0a003c08102fd000e006800904b2005400183ed06ca004c00380171a0a009c0508044802f096400a800f0012000c0038021002e25f2010c259002a003c0048003000e10040128353002f028403b80ed0101000e00a825901fa008412c80150066003c1c88025000e01dc00b8369091a1104014800320d6066c0bc88c88007003c0048003000e0964177815b058a1c740c94029802a02c40098009000600a2019c01504b203f4003800913120dbc0128007072e005c01980431a0a0116644822f1a39010e00381f3004a004c12c80431aae41ac6f78df91bfe47ac0c54043800e09640b68caf277e47ac0904017801e004c0048003000e096400b80690ac60134076802720d605b49df4033801e001c66280130012000c12c807d07c203b4013835312fa1f3c55380f280530274019802900b900ce2b1884d018900a62db83c7017a450c0394025808200240038988802b0054010c009003500560038009002a00840848eaa8043001c00480130be603840028062802b004c00380091216138401088f1057200547558f5d0f4a202c0128415055e01a402285631da100960d080128043001c35b8013004205b489e4021800e002448580130006005c01080450e7a053c209809701bd0086004800300b2001c2aa810d00421c2c66a4021815e3d72004c443088e009401080070012003401480e11d5500a60038025001a33c42238259008200a48e280a90016060c0be8032805300340038025004223c422380090d6216241fe890a801301a412c8007004200a4021801300120094028925c8087343c0b182bc805301a400482b1005200340094029804a008400385590ac644fc89e88f11d56263c4854009804a001c12c800d19e200248f5802507350026034800d002615840128041000e3aac01088f102d601140f98008804b00942218029007305fc007402980520964076807706d6072a012c021000e0094018cf67005b00ac15e4025808200a416a8047004900a6014804104b20034003897d0042004c013802d07ee028c0a48025051a060c04f402d8886001c006802900824e9401680128053110c003800d00524e940108013004e25f41a98401005b01440344029801a001c1a98443004200340098027000e25f42008edd0f3e1c1c12c800d000e0dbc1b4800f0fa205fc1d1902500ca00a418886c2804f001c036402584b201da010c181000a001c0c0800a800f0ad415b800704b230bc68e8dff027237bc272833900863b743cf87a5020a1eac40580210162013c1c182ad1bbe07dca2c85d9021a1b6c9318ed10296074c0c48055059a37cc6e081370a860df406a8483074d00860038def19ca) (q (ReplayFast.packedGroup 6 0xbc00c81d90cde4724221801e80030024001800b0de200cc1b6800d00360004227852105de005c0158006801b0014001802f0c8e002c18383150032007433794030e8a137c004800300160db43378489031200cc378876f2096500c3f387e90f061cfc17a90b51f6e1ce4049812d0175002e001800a8013000c0184007805200840084005801a00140018041000e00540078023004a002400986b905d616f2009c0130009001e003800d800a000c0f2800d0062009c01a936b0106217c01640358006001417580232725009e2238015000600c40028027098600ca013c00d000600c400280d905d2020c0134009801203b2018c00901c500be0048094805b0024489402780120c5a012c00902f5008e004815e803f0024139401d801209ba00dc00904c50066004824e802f0024101401180120702005c00f007600261898009001600440208011000e05dc00c856f04b2005c1388207003a068c13282ad065e008c00d8837004e34746ef8def028637fa00dc0070886007c2de4017800a0c641868011000e0af414b80250036005a012c0050022001c221843d0c9e4e4c0d3801385d6005a008c3130236004413282ad2896011a008c989088e004c0178010803f001417582dd0a8e0824056911f0615004e009802f023615bc4c48271106e007c1038205005a0c340128005020e0c149ad8319055a0ba4175864508b61bcc82b81891dbe03e4556858b01a21e445508373076100be0098443000a0c6417588d11f11004e00580170ade004c01382b71a3a005c6ff81ad1bdd000613d8000802309ec008402d806e00b2015d3ad005900a6893802c804b40940164023910e00b200bc0171aad006e17482eb005d00660038184802f000c8c98015006900460028017002200b4006801900660ba41ac87911e56008c00d82831b2e176c06581ff0e76000c04193eb034606ac005893a8037008c008802d002e001400c803306b21e5c40882e9004e006c378800d041a0cdc116811b06ea420c78a86b9007a11245f1838707c209e2011c017000a0064019836d000a0d643cc87ef05d2003495780070105006601680170b1a0db41e380cf0032008c9b58027045a1e4479582828033033c1e3858d005208a4115809a802f004400a8031000a006401280330186017400b87f30f36163a012c01505d203645f180250265006606e80d90289005e3b780f08023003c008807d0002005c12c86ed0c8e00b400a802b089200e40228517003203dc3db875d041e464c6d9402b80fa1bb400683e101e2031445587f30f3650bc18980048023004400a851706e2427c059401180220004018401185de000400b82590dda00b4006836d000a4e543298be300261e543cc879109be1d6c41387271e5621e432a88050c4e18943e4801100fe049405c810b0471004605583c903ea4312000c011005601241e3803305de0c1c00180050b6600045f1402b8a4200b42c6836d1d5a01341e3803305de1484016858d06da00142d98be30ca6205c349803e80230db4016858d0a4201241e3803305de004400285b317c6194c40b8693005600fe021803f0115010e18c8042807f11dc0258066805700145f18003078e000621b8000802301241e38033005a0bcc1778521009a00ac18a8011037d00ae18a8049078e00cc177804d0a420f1c016858d0dda0c8c006801100ce091c02283e1011600fc3148675246100461e383c1005a1634191802b009e0fb421b8245038e004407d404f8dda18a440792310d1e48b2015c6ed001a10dc1f08161044618a4015404d878e00cc17783c10a42191c1b6804d0892011418a817f1346085a026c02d05e60bbc1e3852103ba268c18a81be80974fe41204001838200340b083e106320002024c36d005a16342908eac808f00541b84045a1060d7c16881a880770f1c07140318626005a016c02d0626000c0718249044d00b6018802d0882034a016c031000a00b401d82e9088e00ca016c249005900c601680050062011412481c2808b0bac3ef803ba69208c2018c0d3000a00b4379800d008a1dfc75287990fde00c425d800f078e07e411883e1221608ea018c0050efe1f7c0e1402d800a00b4072942f0f321fbc018803b008b110c069403b8bda0322018c0cd000a006c06c8146805b001437a80cd03c2111c21d8147028201fc17486d2800f00c41898005022e111c220800f0076001c016807c807711041b480310626001418c8447000604648938131058611141388853010e3f940b74031822e111c001804106d21104007817b032a046489381390586111402f8756805f2a3c52e8aad12fe2a1a016c2e91a39006600c82ef05ca03da015c66f24610096243813a8017005415a8117001500160018005001e00941e3831901c5009618c8266800b003c0b98657004a150425087e70fba00140ba802b078e01e402b937d087601c422080b4805705d40b98657004a150425087e70fba001402d80ef26fa10ec2208158804b00ac01281b0805700b4017805b00f200ac07580d120be2dd2017c02f004b0014012807f001e0f1c2238074805f12240ec802d0ede1fa439f90410496000c1868266805b0014058800f088204c40cb402b82e6016c03c8b3b272e0f1c3f04025804a00ac0168173247e417c568402d8056009409a8ac5019e0182015c1b1004b) (ReplayFast.packedGroup 0 0xa000c0058001183a006c18a801d060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30285 : (runProg 6 (evenMask 217) (s30285,get4 s30285 0) p30285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h48 h78 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z4796,Z864,Z864⟩,⟨Z2156,Z6232,Z2156,Z2156⟩,⟨(R Z2988 u26 26),(R (R (R Z7522 u24 24) u88 88) u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z163 u36 36),Z4038,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),Z4990,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2355,Z6718,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z7768 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4296,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 Z1483 94),Z5341,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2606 49),(R Z7000 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u108 Z606 108),Z4542,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u102 Z1900 102),Z5740,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),(R Z7255 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z4843,Z969,Z969⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6301 u92 92),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3012,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5045,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6771,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u94 Z3212 94),Z7841,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5400,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2665 20),(R (R Z7086 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3380⟩,⟨⟨Z693,Z4651,Z693,Z693⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5850,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,Z4887,Z1038,Z1038⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6380 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3062 127),(R Z7574 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4130 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1343,(R Z5086 u78 78),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R (R Z6819 u92 92) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u90 Z499 90),Z4426,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z7159,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3455⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u48 Z2038 48),(R Z5992 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2886,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2886,Z2886⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z2328,(R Z6492 u92 92),Z2328,Z2328⟩,⟨(R u108 Z3109 108),(R Z7687 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4184 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,(R Z5167 u78 78),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R Z6934 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3264⟩,⟨⟨(R u79 Z551 79),Z4490,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1797 100),Z5636,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2766,(R (R Z7209 u24 24) u88 88),Z2766,Z2766⟩,Z3524⟩,⟨⟨(R u15 Z766 15),(R Z4753 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,(R Z6132 u98 98),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z910 90),Z4805,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z2163 108),Z6244,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2992,(R (R (R Z7527 u24 24) u88 88) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u100 Z182 100),Z4046,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1171,Z5004,Z1171,Z1171⟩,⟨(R u48 Z2364 48),(R (R Z6734 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3175,Z7786,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z408 1),Z4304,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1528 94),Z5351,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2624 113),(R Z7043 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3320⟩,⟨⟨(R u15 Z621 15),Z4552,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1907 102),Z5751,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,Z7282,Z2806,Z2806⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z978 20),Z4852,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 Z2217 108),(R (R Z6349 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4098,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,Z5054,Z1277,Z1277⟩,⟨(R u49 Z2510 49),(R Z6781 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u94 Z3216 94)⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5409,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),(R (R Z7091 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3399⟩,⟨⟨(R u15 Z727 15),Z4662,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1984,Z5867,Z1984,Z1984⟩,⟨(R u127 Z2852 127),(R Z7320 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3911,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,Z4893,Z1053,Z1053⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6392 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3075,(R Z7598 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R Z294 u78 78),(R Z4142 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1361,(R Z5099 u78 78),Z1361,Z1361⟩,⟨(R u113 Z2535 113),(R Z6863 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨(R (R Z1734 u36 36) u38 38),Z5496,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z7175,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3462⟩,⟨⟨(R u79 Z753 79),Z4730,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6032,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7404 u24 24) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z4945,Z1109,Z1109⟩,⟨Z2338,Z6580,Z2338,Z2338⟩,⟨Z3124,(R (R Z7741 u98 98) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4262,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1411 20),(R Z5176 u78 78),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2551 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z562,Z4504,Z562,Z562⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5661,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2777 u38 38),(R (R Z7214 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3536⟩,⟨⟨(R u79 Z790 79),(R Z4762 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2134,Z6172,Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,Z4811,Z937,Z937⟩,⟨Z2169,Z6264,Z2169,Z2169⟩,⟨(R u90 Z3001 90),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z195 1),Z4058,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1179 u88 88),Z5011,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2382 102),(R (R Z6750 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3188,Z7804,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z420 1),Z4312,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1535 94),Z5367,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2635 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3325⟩,⟨⟨(R u79 Z657 79),Z4630,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1959 102),Z5822,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2823 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u20 Z985 20),Z4857,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 Z2224 108),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3036 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5075 u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2518 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u94 Z3222 94)⟩,⟨⟨(R Z480 u26 26),Z4358,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1629 u30 30),Z5417,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2690 100),(R (R Z7108 u92 92) u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3420⟩,⟨⟨(R u15 Z735 15),Z4672,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2003 u47 47),(R (R Z5898 u24 24) u88 88),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2862,Z7330,Z2862,Z2862⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1071,(R Z4905 u78 78),Z1071,Z1071⟩,⟨Z2312,(R Z6404 u92 92),Z2312,Z2312⟩,⟨(R Z3094 u44 44),(R Z7612 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4158 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R Z5140 u78 78),Z1387,Z1387⟩,⟨(R u113 Z2539 113),Z6880,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3488⟩,⟨⟨Z758,Z4738,Z758,Z758⟩,⟨Z2089,(R Z6064 u98 98),Z2089,Z2089⟩,⟨Z2912,(R (R Z7409 u24 24) u88 88),Z2912,Z2912⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1119 94),Z4959,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2344,(R Z6632 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R (R Z7748 u98 98) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4270,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1447,(R Z5185 u78 78),Z1447,Z1447⟩,⟨(R u113 Z2572 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z587 u44 44),Z4522,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5729,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u102 Z2782 102),Z7223,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4784,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,(R (R Z6180 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2961,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2961,Z2961⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4837,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2181,Z6284,Z2181,Z2181⟩,⟨(R u90 Z3007 90),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z211 1),Z4072,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),Z5037,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6762,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3201 u30 30),(R Z7821 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5390,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u20 Z2654 20),(R (R Z7068 u24 24) u88 88),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3359⟩,⟨⟨Z676,Z4644,Z676,Z676⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5842,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4881,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u108 Z2271 108),(R (R Z6368 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3051 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4125 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5081 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2527 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z484 u26 26),Z4366,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5461,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7134 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3437⟩,⟨⟨(R u79 Z743 79),Z4692,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R (R Z5974 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2880,(R Z7356 u98 98),Z2880,Z2880⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1076,(R Z4916 u78 78),Z1076,Z1076⟩,⟨(R Z2318 u47 47),(R (R Z6456 u92 92) u98 98),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,(R (R Z7646 u92 92) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z328 79),(R Z4170 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1392 u92 92),(R Z5146 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2543 49),(R Z6907 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z539 79),Z4472,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1787 u36 36),Z5606,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2753,Z2753⟩,Z3496⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4748,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2107,Z6108,Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7432 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3719⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,⟨(R Z1125 u88 88),Z4983,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u48 Z2349 48),Z6712,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3152 127),(R Z7758 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,Z4288,Z390,Z390⟩,⟨(R u94 Z1478 94),(R Z5192 u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2594,(R Z6976 u92 92),Z2594,Z2594⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z591 u44 44),Z4528,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1893 u38 38),Z5733,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2791 102),(R Z7237 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3561⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4791,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2146,Z6200,Z2146,Z2146⟩,⟨Z2971,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2971,Z2971⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z889 u26 26),Z4797,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2157 u44 44),Z6236,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2989 u26 26),(R (R (R Z7523 u24 24) u88 88) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1154 u24 24),Z4991,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2358,(R Z6719 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7776 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4301,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1492,Z5345,Z1492,Z1492⟩,⟨(R u49 Z2610 49),Z7026,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u108 Z609 108),Z4544,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u102 Z1901 102),Z5744,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2798 102),(R Z7256 u98 98),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z972 20),Z4846,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6304 u92 92),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3018,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5048,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6772 u104 104),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u94 Z3213 94),Z7852,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4341,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5401,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z7087 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3392⟩,⟨⟨(R Z694 u30 30),Z4652,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1977,Z5851,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z4888,Z1046,Z1046⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6385 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3063 127),(R Z7575 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4132 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1345,(R Z5087 u78 78),Z1345,Z1345⟩,⟨(R u113 Z2532 113),(R Z6827 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u90 Z501 90),Z4428,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5491,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7160,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),Z4724,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u48 Z2039 48),Z5996,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2896,(R (R (R Z7401 u24 24) u88 88) u98 98),Z2896,Z2896⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4940,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2329,(R Z6536 u98 98),Z2329,Z2329⟩,⟨(R u108 Z3111 108),(R (R Z7734 u98 98) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4186 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1402 20),(R Z5169 u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2548 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1798 100),Z5650,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2768,(R (R Z7211 u24 24) u88 88),Z2768,Z2768⟩,Z3525⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4757 u78 78),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2130,Z6136,Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z913 u84 84),Z4806,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z2165 108),(R Z6248 u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z2995 90),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u100 Z185 100),Z4048,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1174,Z5005,Z1174,Z1174⟩,⟨Z2367,(R Z6738 u98 98),Z2367,Z2367⟩,⟨Z3177,Z7793,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z411 1),Z4306,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1530 94),Z5360,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2632 113),Z7047,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3321⟩,⟨⟨(R u15 Z622 15),Z4623,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1913,Z5818,Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z7290,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z979 20),Z4853,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 Z2218 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4100,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z5055,Z1287,Z1287⟩,⟨(R u49 Z2511 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u94 Z3218 94)⟩,⟨⟨Z460,Z4348,Z460,Z460⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5411,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R Z7092 u24 24) u88 88),Z2684,Z2684⟩,Z3412⟩,⟨⟨(R u15 Z728 15),Z4663,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1989,Z5868,Z1989,Z1989⟩,⟨Z2855,Z7324,Z2855,Z2855⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1063,Z4897,Z1063,Z1063⟩,⟨Z2295,(R (R Z6396 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3080,Z7602,Z3080,Z3080⟩⟩,⟨⟨Z300,(R Z4144 u78 78),Z300,Z300⟩,⟨Z1366,(R Z5116 u78 78),Z1366,Z1366⟩,⟨(R u113 Z2536 113),(R Z6866 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z513 15),Z4450,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5506,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R Z7178 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3463⟩,⟨⟨(R u79 Z754 79),Z4732,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7405 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1110 94),Z4949,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R Z7742 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z349,Z4264,Z349,Z349⟩,⟨(R u20 Z1412 20),(R Z5177 u78 78),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2568 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z565,Z4508,Z565,Z565⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5688,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2778 u38 38),(R Z7215 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3538⟩,⟨⟨(R u79 Z792 79),(R Z4763 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2135,Z6176,Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z4827,Z960,Z960⟩,⟨(R u108 Z2174 108),(R Z6268 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3002,(R (R Z7535 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z4060,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),Z5029,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2391 102),(R Z6754 u98 98),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3194,Z7807,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5370,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2636 113),(R Z7056 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3326⟩,⟨⟨(R u79 Z659 79),Z4637,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1960 102),Z5835,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),(R Z7295 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z986 20),Z4858,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 Z2225 108),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3037 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,Z4116,Z249,Z249⟩,⟨(R u90 Z1323 90),(R Z5076 u78 78),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2524 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u94 Z3223 94)⟩,⟨⟨Z481,Z4360,Z481,Z481⟩,⟨(R (R Z1630 u24 24) u30 30),Z5436,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),(R Z7112 u92 92),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3432⟩,⟨⟨(R u15 Z738 15),Z4684,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨Z2865,(R (R Z7333 u92 92) u98 98),Z2865,Z2865⟩,Z3649⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3950,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1072,(R Z4908 u78 78),Z1072,Z1072⟩,⟨Z2314,Z6416,Z2314,Z2314⟩,⟨(R Z3095 u44 44),Z7620,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4160 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1388 u92 92),(R Z5141 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2540 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z525 15),Z4466,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1782,Z5600,Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z7190 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3491⟩,⟨⟨(R u15 Z759 15),Z4740,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,Z6080,Z2095,Z2095⟩,⟨(R u49 Z2914 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1120 94),Z4963,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2345,(R Z6652 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3138 63),(R (R Z7753 u98 98) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4272,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1465,(R Z5186 u78 78),Z1465,Z1465⟩,⟨(R u113 Z2574 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z588 u44 44),Z4524,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨Z2783,(R (R Z7228 u92 92) u98 98),Z2783,Z2783⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4786,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,Z6184,Z2143,Z2143⟩,⟨Z2965,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2965,Z2965⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),Z4838,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2187 u98 98),Z6288,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3008,(R (R Z7544 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z213 1),Z4074,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5039,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z7822 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R Z1550 u78 78) 94),Z5394,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨(R u20 Z2656 20),(R (R Z7082 u24 24) u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3372⟩,⟨⟨Z678,Z4646,Z678,Z678⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5844,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6372 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3056 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4126 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1334 90),(R Z5082 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2528 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z485 u26 26),Z4368,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z7144,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3439⟩,⟨⟨(R u79 Z744 79),Z4700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R (R Z5976 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R Z7380 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3980 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1082,(R Z4918 u78 78),Z1082,Z1082⟩,⟨(R Z2319 u47 47),(R Z6460 u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u108 Z3100 108),(R (R Z7650 u92 92) u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4172 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R Z5147 u78 78),Z1393,Z1393⟩,⟨(R u49 Z2544 49),Z6909,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z543 79),Z4482,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R (R Z7206 u24 24) u88 88),Z2755,Z2755⟩,Z3510⟩,⟨⟨(R u15 Z763 15),Z4749,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R (R Z6114 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u49 Z2929 49),(R Z7433 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3722⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,⟨Z1129,Z4984,Z1129,Z1129⟩,⟨(R u48 Z2351 48),Z6713,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3153 127),(R Z7765 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4290,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1480 94),Z5316,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2595 49),(R Z6980 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u108 Z595 108),Z4532,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1894 u38 38),Z5735,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),(R Z7251 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4792,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2153,Z6204,Z2153,Z2153⟩,⟨Z2976,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2976,Z2976⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z907 90),Z4798,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2158 u44 44),(R (R Z6238 u24 24) u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2990 u26 26),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u100 Z176 100),Z4040,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,Z4995,Z1167,Z1167⟩,⟨(R u48 Z2360 48),(R Z6721 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3165 127),(R Z7781 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4302,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1499,Z5349,Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3317⟩,⟨⟨(R Z612 u92 92),Z4548,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u102 Z1905 102),Z5746,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),(R Z7275 u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),Z4848,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6328,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3019 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4094,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z5049,Z1273,Z1273⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6777,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3214⟩,⟨⟨(R u65 Z452 65),Z4342,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5402,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2678,Z2678⟩,Z3395⟩,⟨⟨(R Z695 u30 30),Z4656,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1978,Z5852,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,Z4889,Z1048,Z1048⟩,⟨(R u108 Z2284 108),(R (R Z6388 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3068,(R Z7576 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z289 102),(R Z4138 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1355,(R Z5091 u78 78),Z1355,Z1355⟩,⟨(R u113 Z2533 113),(R Z6842 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z505 90),Z4440,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5492,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z7171,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3458⟩,⟨⟨(R u79 Z750 79),Z4726,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2040,Z6008,Z2040,Z2040⟩,⟨(R Z2906 u104 104),(R (R Z7402 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1107 94),Z4941,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2330,(R Z6548 u98 98),Z2330,Z2330⟩,⟨(R u108 Z3114 108),(R Z7737 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4188 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1403 20),(R Z5173 u78 78),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2549 49),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1800 100),Z5651,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2774 u38 38),(R (R Z7212 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3527⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4760 u78 78),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2131,Z6164,Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4808,Z917,Z917⟩,⟨(R u108 Z2166 108),(R Z6256 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2997,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z188 u84 84),(R Z4050 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1176 u88 88),Z5009,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2379 102),Z6742,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3182,(R Z7797 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5365,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2633 113),Z7049,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3323⟩,⟨⟨(R u15 Z634 15),Z4624,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z7291,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),Z4854,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 Z2219 108),(R (R Z6352 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3030 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5056,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u94 Z3219 94)⟩,⟨⟨Z470,Z4350,Z470,Z470⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,⟨(R u100 Z2685 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3417⟩,⟨⟨(R u15 Z731 15),Z4664,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u47 47),Z5872,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z7325 u104 104),Z2859,Z2859⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3930,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,Z4901,Z1064,Z1064⟩,⟨Z2300,(R (R Z6398 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3086,Z7603,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4146 u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,(R Z5124 u78 78),Z1381,Z1381⟩,⟨(R u113 Z2537 113),Z6870,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z517 15),Z4452,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1736 u36 36),Z5593,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),(R Z7181 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3465⟩,⟨⟨(R u79 Z755 79),(R Z4733 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2084,(R (R Z6048 u24 24) u88 88),Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7407 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1111 94),Z4950,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R Z7744 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,Z4266,Z353,Z353⟩,⟨Z1413,(R Z5180 u78 78),Z1413,Z1413⟩,⟨(R u113 Z2569 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z579,Z4510,Z579,Z579⟩,⟨(R u100 Z1854 100),Z5690,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2779 u38 38),Z7218,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3540⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z4765 u78 78),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z2136,(R (R Z6177 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z4831,Z961,Z961⟩,⟨(R u108 Z2175 108),Z6272,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3004 90),(R (R Z7537 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z201 1),Z4062,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z5033,Z1181,Z1181⟩,⟨(R (R Z2397 u78 78) u112 112),Z6756,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨(R Z3199 u30 30),Z7814,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5371,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2645,(R Z7058 u98 98),Z2645,Z2645⟩,Z3327⟩,⟨⟨(R u79 Z660 79),Z4638,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1970 102),Z5836,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),(R (R Z7307 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z990 20),Z4876,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2241,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,Z4118,Z258,Z258⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5077 u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2525 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3224⟩,⟨⟨(R Z482 u26 26),Z4362,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5447,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2700,(R Z7114 u92 92),Z2700,Z2700⟩,Z3433⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4688,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2016,Z5964,Z2016,Z2016⟩,⟨Z2871,(R Z7341 u92 92),Z2871,Z2871⟩,Z3661⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,⟨Z1074,(R Z4910 u78 78),Z1074,Z1074⟩,⟨(R Z2316 u47 47),Z6444,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3096 u44 44),Z7627,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4164 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1389 u92 92),(R Z5143 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2541,(R (R Z6903 u24 24) u88 88),Z2541,Z2541⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z530 15),Z4468,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1783,Z5601,Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3493⟩,⟨⟨(R u15 Z760 15),Z4743,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨(R u49 Z2917 49),(R Z7411 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,Z4964,Z1121,Z1121⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z7755 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4282,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5190 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2576 113),(R Z6959 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z589 u44 44),Z4525,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1885,Z5731,Z1885,Z1885⟩,⟨(R u102 Z2787 102),(R Z7232 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4787,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,(R Z6188 u92 92),Z2144,Z2144⟩,⟨Z2966,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2966,Z2966⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z4841,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R (R Z7545 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5040,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z6769 u98 98),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3209,(R Z7829 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5396,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2658,Z2658⟩,Z3375⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R (R u102 Z1974 102) u104 104),Z5845,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z7312 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z4884,Z1025,Z1025⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7568 u92 92) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4127 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5083 u78 78),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2529 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u90 Z488 90),Z4422,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5481,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z7151,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3451⟩,⟨⟨(R u79 Z745 79),Z4704,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),Z5980,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),(R Z7382 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1083,(R Z4919 u78 78),Z1083,Z1083⟩,⟨Z2326,(R Z6472 u92 92),Z2326,Z2326⟩,⟨(R u108 Z3105 108),(R (R Z7651 u92 92) u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4178 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1399 20),(R Z5165 u78 78),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2545 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z544 79),Z4484,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1789 u36 36),Z5630,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2757,(R (R Z7207 u24 24) u88 88),Z2757,Z2757⟩,Z3515⟩,⟨⟨(R u15 Z764 15),Z4750,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2115,(R (R Z6116 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u49 Z2932 49),Z7478,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4030,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨(R u48 Z2352 48),Z6714,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3154 127),(R Z7766 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4292,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1481 94),Z5320,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),(R Z6981 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u108 Z600 108),Z4534,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1896 u38 38),Z5736,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2794,(R Z7253 u98 98),Z2794,Z2794⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4793,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2154,Z6212,Z2154,Z2154⟩,⟨Z2977,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2977,Z2977⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z908 90),Z4802,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2159 u44 44),(R (R Z6240 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2991 u26 26),(R (R (R Z7525 u24 24) u88 88) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1168,Z5000,Z1168,Z1168⟩,⟨(R u48 Z2361 48),Z6730,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3166 127),Z7783,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,Z4303,Z406,Z406⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5350,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2622 113),(R Z7041 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3318⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨(R u102 Z1906 102),Z5750,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,Z7279,Z2801,Z2801⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z974 20),Z4851,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6348,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3023 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4096,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z5050,Z1274,Z1274⟩,⟨(R u49 Z2509 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3215⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5405,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),(R (R Z7089 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3397⟩,⟨⟨(R u15 Z726 15),Z4661,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1983,Z5856,Z1983,Z1983⟩,⟨(R u127 Z2850 127),(R (R Z7319 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1052,Z4891,Z1052,Z1052⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6390 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3071,Z7597,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z292 102),(R Z4140 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1356,(R Z5095 u78 78),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R Z6847 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z507 u78 78),Z4444,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5493,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),Z4728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u48 Z2050 48),Z6028,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2907 u88 88),(R (R Z7403 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨Z2331,(R Z6568 u98 98),Z2331,Z2331⟩,⟨(R Z3119 u92 92),(R Z7740 u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z344 79),Z4254,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,(R Z5175 u78 78),Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,Z5652,Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R (R Z7213 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3531⟩,⟨⟨(R u79 Z789 79),(R Z4761 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2133,Z6168,Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z922 20),Z4810,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2168,Z6260,Z2168,Z2168⟩,⟨(R u90 Z2998 90),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z194,(R Z4052 u78 78),Z194,Z194⟩,⟨(R Z1177 u88 88),Z5010,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2380,Z6747,Z2380,Z2380⟩,⟨Z3185,(R Z7802 u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z415 1),Z4310,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5366,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2634 113),Z7052,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3324⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1958 102),Z5821,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2820 63),Z7292,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z984 20),Z4856,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u108 Z2223 108),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3031 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,Z4110,Z244,Z244⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5073 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u94 Z3221 94)⟩,⟨⟨Z472,Z4352,Z472,Z472⟩,⟨(R (R Z1627 u24 24) u30 30),Z5416,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u100 Z2687 100),(R (R Z7094 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3418⟩,⟨⟨(R u15 Z732 15),Z4668,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u47 47),Z5886,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2860,Z7329,Z2860,Z2860⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z4902,Z1070,Z1070⟩,⟨Z2301,(R (R Z6400 u24 24) u88 88),Z2301,Z2301⟩,⟨(R Z3092 u44 44),Z7609,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4148 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z5125 u78 78),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z6873,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z518 15),Z4460,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1737 u38 38),Z5595,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),Z7186,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3467⟩,⟨⟨(R u79 Z757 79),Z4735,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2087,(R Z6056 u92 92),Z2087,Z2087⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7408 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z4951,Z1112,Z1112⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7747 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,Z4268,Z366,Z366⟩,⟨(R u20 Z1414 20),(R Z5184 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2571 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z586,Z4512,Z586,Z586⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5725,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2781,Z7221,Z2781,Z2781⟩,Z3542⟩,⟨⟨Z811,(R Z4767 u78 78),Z811,Z811⟩,⟨Z2141,(R (R Z6178 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z963,Z4836,Z963,Z963⟩,⟨(R u108 Z2178 108),Z6280,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3006 90),(R (R Z7538 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6757 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3200 u30 30),(R Z7819 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1541 94),Z5372,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,Z3352⟩,⟨⟨(R Z669 u78 78),Z4640,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5840,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨Z2829,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2829,Z2829⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z4877,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z261,Z4120,Z261,Z261⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5080 u78 78),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2526 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z483 u26 26),Z4364,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u49 Z2701 49),(R Z7117 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3434⟩,⟨⟨(R u79 Z742 79),Z4690,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2873,(R Z7342 u92 92),Z2873,Z2873⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1075,(R Z4914 u78 78),Z1075,Z1075⟩,⟨(R Z2317 u47 47),Z6448,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3097 u44 44),Z7630,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4168 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),(R Z5145 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2542 49),(R Z6905 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1786 u36 36),Z5605,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2750,Z2750⟩,Z3495⟩,⟨⟨(R u15 Z761 15),Z4744,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2099,Z6104,Z2099,Z2099⟩,⟨(R u49 Z2920 49),(R (R Z7424 u92 92) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1122 94),Z4980,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7756 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z380,Z4284,Z380,Z380⟩,⟨(R Z1471 u30 30),(R Z5191 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2593 u98 98),(R (R Z6972 u92 92) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z590 u44 44),Z4527,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1892 u38 38),Z5732,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7236 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4788,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,(R Z6196 u98 98),Z2145,Z2145⟩,⟨Z2968,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2968,Z2968⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z4842,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2209,(R (R Z6296 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u90 Z3010 90),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5041,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6770,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u94 Z3210 94),Z7839,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4338,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5397,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2662 20),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3378⟩,⟨⟨(R Z692 u30 30),Z4649,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5846,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,Z4886,Z1037,Z1037⟩,⟨(R u108 Z2278 108),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3061 127),(R Z7572 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4128 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1341,(R Z5085 u78 78),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u90 Z495 90),Z4424,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),(R Z7157 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3452⟩,⟨⟨(R u79 Z746 79),Z4706,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,(R Z5984 u92 92),Z2029,Z2029⟩,⟨(R Z2884 u24 24),(R (R Z7398 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3988,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1086,(R Z4920 u78 78),Z1086,Z1086⟩,⟨Z2327,(R Z6488 u92 92),Z2327,Z2327⟩,⟨Z3108,(R Z7677 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z335 79),(R Z4180 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1400,(R Z5166 u78 78),Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z550 79),Z4488,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1796 100),Z5635,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2764,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2764,Z2764⟩,Z3517⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4752 u78 78),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2121,(R Z6124 u92 92),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4032,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1150 u24 24),Z4989,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2354,(R (R Z6717 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z7767 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4294,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 Z1482 94),Z5324,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R Z6995 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u108 Z604 108),Z4536,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u102 Z1899 102),Z5737,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2795 102),(R Z7254 u98 98),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4794,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2155,Z6228,Z2155,Z2155⟩,⟨Z2979,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2979,Z2979⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30285 ok30285)
