import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 945832893065166860) (lf 57349)) (node (lf 15100813465) (lf 963849490866176016) (lf 945863681135755332) (lf 15100813465)) (node (lf 47834057990151) (lf 9150395804158429397038) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432583) (lf 89619861962768) (lf 7248248852) (lf 84122371432583)) (node (lf 2885984269) (lf 900803493189976088) (lf 2885984269) (lf 2885984269)) (node (lf 61028197556295) (lf 1116992771199696950) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121032761) (lf 122609640030268) (lf 8121032761) (lf 8121032761))) (node (node (lf 1187981) (lf 123156241842216) (lf 108858631045156) (lf 1187981)) (node (lf 93091568025198314593222676) (lf 9150593950447406153752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120770585) (lf 981897974504865868) (lf 8120770585) (lf 8120770585)) (node (lf 3219847) (lf 630578721601978376) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 1008911876090232867) (lf 882803390747803698) (lf 14698127515)) (node (lf 138001260109995) (lf 1116988373152940072) (lf 138001260109995) (lf 138001260109995)) (node (lf 8657838173) (lf 122604674187272) (lf 8657838173) (lf 8657838173)) (node (lf 3424567) (lf 909801898499457032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3211625) (lf 891789699281633292) (lf 1335435)) (node (lf 6778429477) (lf 7896026197850478526480) (lf 134148204101736) (lf 6778429477)) (node (lf 1646665) (lf 9150404814656219037748) (lf 1646665) (lf 1646665)) (node (lf 16846332147) (lf 134148203995172) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 819744752580083736) (lf 891803990382395428) (lf 9597722763)) (node (lf 11745452175) (lf 810731500911099928) (lf 11745452175) (lf 11745452175)) (node (lf 1843401) (lf 9150566947541339553850) (lf 1843401) (lf 1843401)) (node (lf 16980598971) (lf 107759119622212) (lf 16980598971) (lf 16980598971))) (node (node (lf 945853788618670227) (lf 1008913530592428078) (lf 765703203366191142) (lf 945853788618670227)) (node (lf 135802102669463) (lf 6862999529118679597084) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 9298140911126400680014) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440913) (lf 882780298319003656) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 113262784528460) (lf 990893079265771576) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 1008906378532012072) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 909804095509004300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 101158828146708) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8265042144118633463824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 900818886621462580) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250566708) (lf 1099000915765919782) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 81000833945388945089052676) (lf 89620666974236) (lf 97860561813540) (lf 81000833945388945089052676)) (node (lf 63225610002451) (lf 9150422813661565763608) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832787653) (lf 1135012667535753280) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792886373586534460) (lf 1004418179181199434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893319) (lf 837769597188259894) (lf 882796793409601574) (lf 10268893319)) (node (lf 66524279136281) (lf 7379562406379015110684) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 1004379691844468744) (lf 68725718605901) (lf 68725718605901)) (node (lf 3408159) (lf 6789167505832317108232) (lf 3408159) (lf 3408159))) (node (node (lf 188431) (lf 1117010368419266646) (lf 101162318364728) (lf 188431)) (node (lf 1581247) (lf 109956263641128) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 122607492284436) (lf 7852630117) (lf 7852630117)) (node (lf 3375437) (lf 1098955282677268492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 882803388063301652) (lf 13355835527)) (node (lf 3959808043) (lf 9150593946049359642640) (lf 3959808043) (lf 3959808043)) (node (lf 1053962173196812426) (lf 8265105214304626065460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130803) (lf 1099000916571226162) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 101162317971492) (lf 11745222795)) (node (lf 64325524299827) (lf 963853888912982040) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211661586583) (lf 7896134315027861192776) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 12818677864) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462601) (lf 981891933633462330) (lf 93465736609834) (lf 101715094462601)) (node (lf 136901614297241) (lf 1008892084881031196) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 1004410478170505224) (lf 139103053766813) (lf 139103053766813)) (node (lf 3506473) (lf 828737105475076104) (lf 3506473) (lf 3506473))) (node (node (lf 2214830105) (lf 8043465042451602014224) (lf 111057922768956) (lf 2214830105)) (node (lf 680003) (lf 1117005965339246632) (lf 680003) (lf 680003)) (node (lf 135255433986214) (lf 134155384815636) (lf 135255433986214) (lf 135255433986214)) (node (lf 3539287) (lf 765688909715030028) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 1098955282677465100) (lf 286727)) (node (lf 1335331) (lf 1134986279256391696) (lf 1098986069003436100) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 7600959373956556062766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 137454725709994) (lf 115455096930340) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 684626317392527492) (lf 981891930814890000) (lf 107759387836436) (lf 684626317392527492)) (node (lf 7315218445) (lf 981868287690604568) (lf 7315218445) (lf 7315218445)) (node (lf 12322920488879339945998) (lf 9150593966940080570422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905708437688) (lf 14966128700) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 810743601377476654) (lf 111057654333476) (lf 1812111379)) (node (lf 16376045746) (lf 819740897712603164) (lf 16376045746) (lf 16376045746)) (node (lf 1549304248956157976) (lf 1008923970718318668) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3293443) (lf 765686706262409224) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 1116999922857476160) (lf 891810589734125618) (lf 14698111115)) (node (lf 1126004372998078634) (lf 900818886352863272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709958095008) (lf 76972189581324) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391803) (lf 990866691792273416) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 909804097791148044) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 7379535378184181071888) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047028807) (lf 837768491838160948) (lf 7047028807) (lf 7047028807)) (node (lf 16577880243) (lf 1004403883113906214) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 900803493189935128) (lf 91266713174052) (lf 11476787339)) (node (lf 1581231) (lf 8264952076524132401176) (lf 1581231) (lf 1581231)) (node (lf 123159128375440) (lf 900825483691229248) (lf 123159128375440) (lf 123159128375440)) (node (lf 16846250171) (lf 909835989198389318) (lf 16846250171) (lf 16846250171))) (node (node (lf 83417800140907063963435012) (lf 1135014320159031342) (lf 828753597881057318) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 8264952078723155656732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 9298140915524447191126) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195157) (lf 74773770305544) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 123151745384515) (lf 7305793459875714990136) (lf 121506840682637)) (node (lf 68723839311925) (lf 102259682132008) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 747674506507878412) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3187075) (lf 115454224138260) (lf 1105927)) (node (lf 31338833174537) (lf 981863889644388368) (lf 31338833174537) (lf 31338833174537)) (node (lf 50032947060747) (lf 8265042163909842763828) (lf 50032947060747) (lf 50032947060747)) (node (lf 16980582645) (lf 882798991828877354) (lf 16980582645) (lf 16980582645))) (node (node (lf 85771571798154) (lf 819744752848519196) (lf 945853783786012708) (lf 85771571798154)) (node (lf 102816619602099) (lf 7896071238244798824472) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259268) (lf 9298122889031309770816) (lf 134155184259268) (lf 134155184259268)) (node (lf 139105000128732) (lf 111057922941002) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429642899) (lf 963877534855512118) (lf 91266713714726) (lf 14429642899)) (node (lf 31339638497305) (lf 9150449837458353291292) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555702301) (lf 74773166325768) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178789) (lf 801715504489578504) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 909834881834975292) (lf 1319063)) (node (lf 1581121) (lf 1008916274136809512) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 14965768212) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 747674507984289804) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 878285499884830736) (lf 97863783038996) (lf 7305658333200028598407)) (node (lf 7181131819) (lf 7084252369413516525592) (lf 7181131819) (lf 7181131819)) (node (lf 42336231399437) (lf 9150593965840568942644) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880279) (lf 945860937456959544) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 1134996726765027356) (lf 111055640952868) (lf 1187857)) (node (lf 33538930286629) (lf 1134990677303197720) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 9298086864632337252424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 134155384815724) (lf 2023615) (lf 2023615))) (node (node (lf 101165808427158) (lf 1116999922454822970) (lf 891806191956049962) (lf 101165808427158)) (node (lf 136902151184537) (lf 8265105201110486532124) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353181) (lf 909832137216704520) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 909801896486076424) (lf 3457325) (lf 3457325))) (node (node (lf 2214797329) (lf 6641530507245635469328) (lf 1098993765584617532) (lf 2214797329)) (node (lf 1728707) (lf 1117010363385823272) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 122606955348004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277145) (lf 828739301277106188) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8117450174931155845132) (lf 1204357)) (node (lf 417827) (lf 7379508356586416799760) (lf 1098987168515063878) (lf 417827)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503516619794991923246) (lf 122610311200804) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900803498022609030) (lf 1135014318145765392) (lf 120953527566356) (lf 900803498022609030)) (node (lf 7315365901) (lf 7379481339386699038744) (lf 7315365901) (lf 7315365901)) (node (lf 13893165199) (lf 9150449853951027707962) (lf 13893165199) (lf 13893165199)) (node (lf 2056315) (lf 891820491177246788) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 878307492130979886) (lf 115455969345572) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 963856087935942684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 1117012562409111628) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 74773770174472) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 927851487487967304) (lf 909824988243640370) (lf 33537051025421)) (node (lf 35738222026805) (lf 981883680853491752) (lf 35738222026805) (lf 35738222026805)) (node (lf 876647) (lf 1004396184787566604) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 1098953083654602760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 990868890815528972) (lf 2483101701)) (node (lf 56628540203047) (lf 7896071233846752313360) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 7379562419573154644020) (lf 4899512329) (lf 4899512329)) (node (lf 9224480056519836713138) (lf 1004410480183771174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 927848735823216664) (lf 93462515236900) (lf 13624500363)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 8265042170506912530496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 1004418178912763974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931262867980292) (lf 900827139937992756) (lf 891803990382575654) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 7379517370382741323804) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 9150593986731289870426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424537) (lf 6567788562548890320904) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 138551552344140) (lf 882806689282687032) (lf 990879889489084556)) (node (lf 4094074909) (lf 900825483422728232) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 76973062479884) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 76969840771084) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 828753594659684372) (lf 4764852231)) (node (lf 57728185999397) (lf 7896134284241535614992) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 963869282075770932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712114357) (lf 860288695843356722) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973579) (lf 900827138327379996) (lf 1098976173398310948) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 900803493458673688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16376365252) (lf 9298167925027583557696) (lf 16376365252) (lf 16376365252)) (node (lf 1056879) (lf 1004423677276291154) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 1135007172595253302) (lf 8117369126630537445418) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 7896107269240841109532) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839366271999406604316) (lf 860280996443275272) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3326245) (lf 8117369107938839773192) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 107759387836476) (lf 1269911)) (node (lf 11806492703664705601568) (lf 117653516156968) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 122608834625556) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 747674510937079820) (lf 3539279) (lf 3539279)))) (node (node (node (lf 22541129293829) (lf 878297594512916496) (lf 101162317971476) (lf 22541129293829)) (node (lf 129205167055019) (lf 8043483061248158040088) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468997) (lf 837769591349788726) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 100066497314856) (lf 7248248868) (lf 1224996691971784716)) (node (lf 64325255864357) (lf 9298086838244058185752) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967255) (lf 9298122893429356281928) (lf 8120967255) (lf 8120967255)) (node (lf 8658067553) (lf 6272523563778688778248) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1098971775352274986) (lf 1269787)) (node (lf 1116998273120780440) (lf 9298140883638609985564) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 3522863) (lf 74774038937608) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 8264843985735028801552) (lf 134148204068924) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 1135026961187029032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 122607894986788) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391835) (lf 7748461250260765179916) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 7453376395475658784780) (lf 1204359)) (node (lf 3557105701) (lf 9150395787665754980368) (lf 1098989367538286666) (lf 3557105701)) (node (lf 7896134315035445444742) (lf 7379517383576880857140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986896979) (lf 12818677796) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885787659) (lf 783715955561054232) (lf 765703198936973348) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 9150368770466037219352) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893181585) (lf 9298059835337991585850) (lf 13893181585) (lf 13893181585)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 134148204068900) (lf 14161207443)) (node (lf 101717107957911) (lf 1134992876326158364) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 1135043453861691468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 765686706262540296) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 1008916280780783688) (lf 97863783481394) (lf 51131384569869)) (node (lf 4094124085) (lf 864791188308672552) (lf 4094124085) (lf 4094124085)) (node (lf 106994141370981130044981282) (lf 882782499154460684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 828739301008375820) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 1098955282677858316) (lf 4630618117)) (node (lf 819750800901554310) (lf 900799095412162576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 8043645206227906461748) (lf 110514274869385) (lf 110514274869385)) (node (lf 13724936103172250681444) (lf 1004423674323501094) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946296333) (lf 1008913529116033048) (lf 93465468026916) (lf 1946296333)) (node (lf 32439150206995) (lf 7379535382582227583000) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430134419) (lf 963875879145537600) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658419772) (lf 108864469827654) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 1008905283517022260) (lf 91266713354278) (lf 5838675991)) (node (lf 35737953558553) (lf 7379535384781250838556) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 14965792804) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 8117315064743311228936) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 1117005970372755534) (lf 945857083797553208) (lf 270359)) (node (lf 532543) (lf 981890277923356712) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 14965571604) (lf 7315726437) (lf 7315726437)) (node (lf 3162443) (lf 945832893064970252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 828755793682972692) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 9150548910053085855760) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129207314768011) (lf 1135006070465986612) (lf 129207314768011) (lf 129207314768011)) (node (lf 9298276040563618513076) (lf 1004413779524010034) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301723143) (lf 107212853313564) (lf 909828284765110308) (lf 5301723143)) (node (lf 31339638579237) (lf 8265042148516679974936) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667591) (lf 981894675969966152) (lf 7986667591) (lf 7986667591)) (node (lf 1007711) (lf 1099000918718709842) (lf 1007711) (lf 1007711))) (node (node (lf 1677893641) (lf 102265520750650) (lf 828755797172748330) (lf 1677893641)) (node (lf 101717107974297) (lf 9298059818845317169180) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103322218715) (lf 74773166522376) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326247) (lf 828737102253850632) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 7084234350616960499728) (lf 108858899480636) (lf 1237135)) (node (lf 1597507) (lf 138546787221544) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 120952655151124) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 7231889365801174908940) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926082057) (lf 837759150552727568) (lf 111055640952852) (lf 40134926082057)) (node (lf 1053937981793255562) (lf 783709901133512728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052438445024641036) (lf 8265006136212335362102) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8658034805) (lf 108864469516348) (lf 8658034805) (lf 8658034805))) (node (node (lf 1187983) (lf 10939367464) (lf 990899676335603748) (lf 1187983)) (node (lf 64325524299797) (lf 9298122867041077215256) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120885273) (lf 9150593976835685220424) (lf 8120885273) (lf 8120885273)) (node (lf 8657838145) (lf 7231754255613330292744) (lf 8657838145) (lf 8657838145))) (node (node (lf 85232590957988797898440714) (lf 927848738507571264) (lf 990889780730888242) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 810743593928343592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 1004423672310235144) (lf 1827035) (lf 1827035)) (node (lf 3375413) (lf 8117459179931387346952) (lf 3375413) (lf 3375413))) (node (node (lf 12953329821) (lf 819734300642836496) (lf 7748542345840383574084) (lf 12953329821)) (node (lf 13490495621) (lf 7379508373079091216430) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 122608700391460) (lf 7315742795) (lf 7315742795)) (node (lf 3539291) (lf 9002839847275296391180) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 990868890009960460) (lf 155653)) (node (lf 15100813457) (lf 981863889644093456) (lf 990899677141106756) (lf 15100813457)) (node (lf 98531217821735768226848834) (lf 9297969756748374245422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 111057050353700) (lf 16846250187) (lf 16846250187))) (node (node (lf 110511187370119) (lf 107212048007184) (lf 134148203708436) (lf 110511187370119)) (node (lf 7315218469) (lf 83567984312344) (lf 7315218469) (lf 7315218469)) (node (lf 43435743043599) (lf 8265069186607118663734) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950943288) (lf 120952655151164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187977) (lf 123151745310760) (lf 108858899480612) (lf 1187977)) (node (lf 134702591025331) (lf 9298167903037351002136) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549304248956272712) (lf 1008919572671742028) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3227907) (lf 630578721870413832) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 9002893911361545863218) (lf 12550627475)) (node (lf 138001260109979) (lf 819754091852234792) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321697) (lf 1099000913752653832) (lf 6510321697) (lf 6510321697)) (node (lf 3473719) (lf 909801898767892488) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3260777) (lf 9002902897670079692812) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 8264961079325340647440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 9297978767246163886132) (lf 4899528773) (lf 4899528773)) (node (lf 16443662547) (lf 134155384815652) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 878301993096364056) (lf 909818389160312868) (lf 10403029131)) (node (lf 11745419407) (lf 7600869289869380583448) (lf 11745419407) (lf 11745419407)) (node (lf 15101141137) (lf 9150593969139103825978) (lf 15101141137) (lf 15101141137)) (node (lf 16846315739) (lf 107759388057668) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 1116988376039227438) (lf 828753594928267302) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 9298167932724164952142) (lf 138003542139083) (lf 138003542139083)) (node (lf 3457297) (lf 891787497707962376) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 117660831105100) (lf 101162049568824) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1116992771199516712) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 1004413776973873164) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 945832893064839180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 4026826772) (lf 13221568645)) (node (lf 31338833174565) (lf 9150485859658302554128) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 7600959377255090946100) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028083) (lf 860285396771553322) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 783715955829489692) (lf 882803388063301668) (lf 702640716170477700)) (node (lf 63225878437907) (lf 9297996766251510611992) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482323) (lf 7896134310629814681664) (lf 16443482323) (lf 16443482323)) (node (lf 139105067245789) (lf 990902975072010314) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282175639) (lf 878307492667850806) (lf 882796793678037030) (lf 12282175639)) (node (lf 35737953542185) (lf 864776895462899740) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398229021) (lf 74773166194696) (lf 51133398229021) (lf 51133398229021)) (node (lf 3473695) (lf 765686707470549000) (lf 3473695) (lf 3473695))) (node (node (lf 778255) (lf 1135024766928781398) (lf 1098979471933636664) (lf 778255)) (node (lf 1564859) (lf 927851479636181032) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 105015708942356) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 6272640659568023879692) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 10939293736) (lf 891810587452260372) (lf 11208417415)) (node (lf 3154468875) (lf 9298167898639304491024) (lf 3154468875) (lf 3154468875)) (node (lf 8634058124478159274122) (lf 9150548929844295155764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 1004410481391730744) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 1098979471933243428) (lf 11745222791)) (node (lf 29140480991253) (lf 981868287690899480) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 8043708267617806041160) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056415) (lf 7248609375) (lf 2056415) (lf 2056415))) (node (node (lf 101715631349897) (lf 1008908582051905594) (lf 1098971775351881770) (lf 101715631349897)) (node (lf 106115288703129) (lf 1116978477548535836) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 891817738707189768) (lf 16980386013) (lf 16980386013)) (node (lf 3522857) (lf 9002839845076273135624) (lf 3522857) (lf 3522857))) (node (node (lf 2214830097) (lf 8264825971336519286800) (lf 1098989367538040892) (lf 2214830097)) (node (lf 1614019) (lf 1135020364117164072) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 105014500835364) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 9002776796880513089548) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7305793435686459179020) (lf 77978150488493595035746308)) (node (lf 303139) (lf 6641611572038928285712) (lf 909835983628353606) (lf 303139)) (node (lf 98531217821735768159698950) (lf 7896107279136445759534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501005) (lf 122609640030244) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 1098986069003108372) (lf 7379382255801213173892)) (node (lf 4093943821) (lf 1008889885857480728) (lf 4093943821) (lf 4093943821)) (node (lf 12322920488879339913230) (lf 7379562422871689527354) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905708437688) (lf 14966161468) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 111057922768932) (lf 3422724115)) (node (lf 16376070325) (lf 864776894657396764) (lf 16376070325) (lf 16376070325)) (node (lf 1794139) (lf 1117010363385823308) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 801715503818244104) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 1135012670153392192) (lf 9002902918560800620594) (lf 14698373275)) (node (lf 1126004372998078618) (lf 98961147199528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 122604942032908) (lf 843877) (lf 843877)) (node (lf 3440955) (lf 990866692060708872) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3244397) (lf 9002920912068589207564) (lf 1089541)) (node (lf 56628540153895) (lf 9297996761853464100880) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528713) (lf 8264979113515059462196) (lf 4899528713) (lf 4899528713)) (node (lf 16846315731) (lf 105014501015590) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 900827138058944536) (lf 1098969576328445988) (lf 13624270987)) (node (lf 1433745) (lf 7084369463003828371480) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 7600959383852160712768) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 909835982755938374) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 819754099167117364) (lf 828753598149492774) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 9150395794262824747036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 74774038741000) (lf 3277077) (lf 3277077))) (node (node (lf 87971467575436) (lf 123158389325900) (lf 7453367412465659838520) (lf 87971467575436)) (node (lf 4362575901) (lf 1008908577555300392) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 765688905285795852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 6979616788) (lf 2617319431)) (node (lf 57728185999399) (lf 1008885487811264528) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033081278475) (lf 9150485879449511854132) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104933028021) (lf 891817740988891178) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85771370446980) (lf 837759151358033948) (lf 990889780730806308) (lf 85771370446980)) (node (lf 6863008549520194945170) (lf 8265006119719660945432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14765670596) (lf 8265123235300205346880) (lf 14765670596) (lf 14765670596)) (node (lf 16980590812) (lf 122609103372362) (lf 16980590812) (lf 16980590812))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 1098969576328986662) (lf 12282159239)) (node (lf 66524279119913) (lf 9298023790048298139676) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 122604673597448) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195173) (lf 7305712368694143107080) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 1117015865977405536) (lf 945863679390810172) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1117002666804314152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 107758515421204) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 7231871351402665394188) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 734172510832263184) (lf 1098976173398310932) (lf 1122313)) (node (lf 32438747488267) (lf 7379400274593406222360) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625469003) (lf 9298167918430513791028) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880247) (lf 1004418177973239864) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 1135014318951071772) (lf 115454224334884) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 7896134288639582126104) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 8043744296414825070664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1827007) (lf 630578715964833800) (lf 1827007) (lf 1827007))) (node (node (lf 101165338640520) (lf 1135009371618508858) (lf 909820590465564714) (lf 101165338640520)) (node (lf 864792845495992472) (lf 9150548916650155622428) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1135030266232520860) (lf 909801897895477256) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359023) (lf 945830694041911304) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 7084252365015470014480) (lf 120953259130940) (lf 4362346521)) (node (lf 1613893) (lf 1135024762163740712) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 105015306240036) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293529) (lf 7231952416195958210572) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 882782499758440460) (lf 1335429)) (node (lf 1368227) (lf 810727102864588816) (lf 945866979670638666) (lf 1368227)) (node (lf 127007083520135) (lf 9150548926545760272430) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990771) (lf 12818645028) (lf 1990771) (lf 1990771))) (node (node (lf 900803498022609028) (lf 734172511369134104) (lf 7248609300) (lf 900803498022609028)) (node (lf 1351112876378849292) (lf 783709903146827800) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 999912930287337614) (lf 9298023806540972556346) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615707) (lf 891820484734795844) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 95668450983982) (lf 120953259130916) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 981870486713860124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1135026961187029068) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 74774038609928) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 963880277192015907) (lf 9002920932959310135346) (lf 33537050976269)) (node (lf 4362575931) (lf 1008905279020367912) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 3375425) (lf 76968230027276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 990868891083964428) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8265006115321614434320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 864790089602433076) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 1004411579695415334) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 963859940656201752) (lf 882798990016725028) (lf 1155085)) (node (lf 32439284441139) (lf 8264961083723387158552) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 9150485886046581620800) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366077) (lf 990900776048754758) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182836931263069331460) (lf 107214463926324) (lf 909818389160493094) (lf 10182836931263069331460)) (node (lf 31339772813337) (lf 819740899189112860) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 6789149491433807593480) (lf 3244315) (lf 3244315))) (node (node (lf 120956816408716) (lf 963883583041880142) (lf 891813888269008952) (lf 120956816408716)) (node (lf 8389107765) (lf 105558217064488) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 122604942622732) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 882782497342259212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 91263491948564) (lf 4764917767)) (node (lf 57727112224777) (lf 8265069165716397735952) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 981883680853688372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980549861) (lf 1004403883919212594) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154255887) (lf 85767007526940) (lf 101159096746020) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 7600959361861928157208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 1056863) (lf 115455701016658) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 864793393975787578) (lf 828755793951522858) (lf 1253401)) (node (lf 66524816023577) (lf 8043681221830785957916) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861148) (lf 1004400582565707784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162407) (lf 801715507442368520) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 5756068777307456864272) (lf 1098986069003108412) (lf 1269903)) (node (lf 11806492703664705568800) (lf 119852807847976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 111057050353684) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 747674511205515276) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666230281) (lf 810737552788455440) (lf 1098979471933243412) (lf 22541666230281)) (node (lf 129204361715851) (lf 8264843990133075312664) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458639373) (lf 7379562420672666271798) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150697582724241866934) (lf 107764957872188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 102265520603176) (lf 134148203708452) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 8043744270026546003992) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272537) (lf 8265123239698251857992) (lf 6510272537) (lf 6510272537)) (node (lf 8658067521) (lf 6567671468958578475016) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 105564055633984) (lf 828760191998033970) (lf 3959660571)) (node (lf 1116998273120764056) (lf 9150593952646429409308) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 3162419) (lf 1098953083654209544) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 9150287701274697891856) (lf 134148204101692) (lf 6510092321)) (node (lf 11953940559313576148996) (lf 1117015860944044072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757233557544) (lf 14965768228) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3440987) (lf 8117396131735627300876) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 7748524300655548481548) (lf 1335431)) (node (lf 2751766533) (lf 9297969740255699828752) (lf 1098989367538319434) (lf 2751766533)) (node (lf 8486430125394151096454) (lf 819754093328646196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255332403) (lf 7248535588) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 878297595049787416) (lf 828753594659684388) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 6715425574329711493144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843407) (lf 1008908577555447866) (lf 1843407) (lf 1843407)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 981880387217866798) (lf 134148204101668) (lf 12013756563)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825607806998102042) (lf 8265105228598277226574) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 801715503818375176) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 1117002671837872200) (lf 1098976173398753330) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 900819985864507432) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 1004410478438940684) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 76969840640012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 91262015537172) (lf 2483200005)) (node (lf 1035927981531652258) (lf 7600959357463881646096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512009) (lf 8265006135112823734324) (lf 13490512009) (lf 13490512009)) (node (lf 13724936103172250681396) (lf 91266445205542) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 42333143965709) (lf 1116999920173121560) (lf 93465736462372) (lf 42333143965709)) (node (lf 63225878454323) (lf 837753098675372056) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309248211) (lf 981890277923455040) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672658288700) (lf 108858899685446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 1008913530995081268) (lf 1098969576328626214) (lf 3691175955)) (node (lf 66524816023607) (lf 837755297698627612) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 122606687084582) (lf 53332555817037) (lf 53332555817037)) (node (lf 3490077) (lf 747672311913824264) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 1135020368882270286) (lf 945857084065988664) (lf 270351)) (node (lf 516155) (lf 1008911876090232872) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 91265840758804) (lf 7852597349) (lf 7852597349)) (node (lf 3244363) (lf 990868890009763852) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 93462515236884) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 8265123208911926280208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173398212802) (lf 7896134304032744914996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 945857082320945188) (lf 5301985295)) (node (lf 64325255864371) (lf 9150485864056349065240) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839052823) (lf 1008916274136842312) (lf 5839052823) (lf 5839052823)) (node (lf 974959) (lf 120953259155548) (lf 974959) (lf 974959))) (node (node (lf 3825410069) (lf 107214866579514) (lf 882798990016872490) (lf 3825410069)) (node (lf 136901614297269) (lf 927827290380402716) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709890977949) (lf 122604673794056) (lf 123709890977949) (lf 123709890977949)) (node (lf 3375401) (lf 7231952413996934955016) (lf 3375401) (lf 3375401))) (node (node (lf 1564823) (lf 7379382255796850196496) (lf 945866977925742652) (lf 1564823)) (node (lf 565315) (lf 963883575726948392) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 6980100116) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 7305676342096147333132) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79791760533807327459983364) (lf 878307490117713936) (lf 115454224334868) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 810731499300388888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285601153036) (lf 9150449851752004452406) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121131113) (lf 108858027065404) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731940489) (lf 113260637044776) (lf 107759119400996) (lf 9731940489)) (node (lf 64324987297813) (lf 8265123213309972791320) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967241) (lf 9298167929425630068808) (lf 8120967241) (lf 8120967241)) (node (lf 3162371) (lf 7305541231908302716936) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 963877535526600768) (lf 97863514685490) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 900815587817930792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 74773770788872) (lf 1827031) (lf 1827031)) (node (lf 3424565) (lf 891787500258377736) (lf 3424565) (lf 3424565))) (node (node (lf 15100813469) (lf 864770297587630096) (lf 8117477227315245695044) (lf 15100813469)) (node (lf 1026930679425286276) (lf 810743595539005486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 108864469516324) (lf 7315742763) (lf 7315742763)) (node (lf 3178845) (lf 882782497342455820) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 76972793757708) (lf 90119)) (node (lf 15101075617) (lf 1008885487810969616) (lf 990899677409542212) (lf 15101075617)) (node (lf 98530627489893313900199942) (lf 7379562416274619760686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 122609103093796) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187370117) (lf 927848735286345744) (lf 909834881834975252) (lf 110511187370117)) (node (lf 4093992973) (lf 927825091356852248) (lf 4093992973) (lf 4093992973)) (node (lf 12322920488879339946054) (lf 9150548930943806783542) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905775554745) (lf 122610311200828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 136350381572136) (lf 1098987168514752548) (lf 1319057)) (node (lf 12349513906) (lf 9298275989428408090648) (lf 12349513906) (lf 12349513906)) (node (lf 1549291054145536024) (lf 1135020364117164108) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3260675) (lf 9002641686692668473352) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 1008911876090257472) (lf 7748524321546269409330) (lf 14698111123)) (node (lf 138001260044443) (lf 837768490630152232) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 76972189450252) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506487) (lf 9002920909869565952008) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3309929) (lf 7748542315054057996300) (lf 1335443)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7084387492795500675124) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 1004396186532397094) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 837759151089598488) (lf 990883183660941348) (lf 11476770955)) (node (lf 96218744414351) (lf 7896017195049270280216) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646737) (lf 9298167921729048674362) (lf 1646737) (lf 1646737)) (node (lf 16846315707) (lf 122608700719172) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496389) (lf 1116999921649516590) (lf 7231952430489609371686) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 8265123247394833252438) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490065) (lf 909801896485879816) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 119859854393420) (lf 101162318004280) (lf 85837127663781805736230924)) (node (lf 4362575925) (lf 864793387331960872) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 945832893937762316) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 76972793430028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 107756703219732) (lf 13221601413)) (node (lf 22542605918217) (lf 9298059812248247402512) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 7896107282434980642868) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712114419) (lf 860288695306485802) (lf 16712114419) (lf 16712114419))) (node (node (lf 702640716170477700) (lf 810737553593761820) (lf 891810587452260388) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 7379562404179991855128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 8265105220901695832128) (lf 16443400389) (lf 16443400389)) (node (lf 139105000128732) (lf 1004423676739420234) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14429659287) (lf 900827140072210486) (lf 891803992664358950) (lf 14429659287)) (node (lf 35737953542169) (lf 8043645193033766928412) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 122604673466376) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 765686710423339016) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 1098979471933669432) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 963880277192015912) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 101161445556244) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 6567788564747913576460) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 95668450910254) (lf 945853783786012692) (lf 13355901063)) (node (lf 7181033515) (lf 9298275985030361579536) (lf 7181033515) (lf 7181033515)) (node (lf 51132458688581) (lf 8265123228703135580212) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130775) (lf 891817741928415288) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 1116982328255512604) (lf 107756703416356) (lf 13892968591)) (node (lf 64324987412517) (lf 1008889885857775640) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 8265069196502723313736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056383) (lf 14966161512) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278472) (lf 1008913531397734458) (lf 882798992432857130) (lf 828750302635278472)) (node (lf 136902151184565) (lf 1134992876326453276) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 891787499385962504) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 882780298319200264) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 9150269686876188377104) (lf 115455700910140) (lf 4362346525)) (node (lf 1630403) (lf 981902372551442472) (lf 1630403) (lf 1630403)) (node (lf 66527500738601) (lf 122606686879780) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211609) (lf 801717703512834060) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 7453367388276404027404) (lf 1106053)) (node (lf 319523) (lf 6715425569931664982032) (lf 108858899759174) (lf 319523)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590604) (lf 120959097602084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900799099506311300) (lf 1116999919636250640) (lf 1098987168514752532) (lf 900799099506311300)) (node (lf 7315365925) (lf 1116976278524985368) (lf 7315365925) (lf 7315365925)) (node (lf 13893198023) (lf 864793388137316410) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 134148203995196) (lf 16712122552) (lf 16712122552))) (node (node (lf 5570207763) (lf 837765199141748782) (lf 1098989367538040868) (lf 5570207763)) (node (lf 1499191) (lf 900805692213231644) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1135024762163740748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326211) (lf 74770817384456) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 7748542335944778924082) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 927840484519739432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 1004393985764278284) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 74774039298056) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3162479) (lf 945832894541742092) (lf 872488965)) (node (lf 56627600613383) (lf 7379562399781945344016) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729259986953) (lf 9150422829054728552500) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315699) (lf 122606687060006) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 89620398833688) (lf 801734195516096548) (lf 11476885643)) (node (lf 1581201) (lf 7379517368183718068248) (lf 1581201) (lf 1581201)) (node (lf 12470512453668972421186) (lf 7896107289032050409536) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298289549712696230074) (lf 1004413780866187334) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331474) (lf 837768497676632116) (lf 9002839861568947552294) (lf 10182836931263069331474)) (node (lf 1515577) (lf 9297969746852769595420) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 9298167937122211463254) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293461) (lf 1098953083654012936) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084556) (lf 136347495530531) (lf 8117450199120411656248) (lf 990879889489084556)) (node (lf 8389140541) (lf 1116994970222805032) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 105012756545548) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 801717702841630732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 7248052244) (lf 4764803079)) (node (lf 57727112241161) (lf 1116971880478769168) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918146) (lf 9298059832039456702516) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712114405) (lf 1004411579963850794) (lf 16712114405) (lf 16712114405))) (node (node (lf 85771571798148) (lf 864780749122306076) (lf 97863514603556) (lf 85771571798148)) (node (lf 8929061901273753084066) (lf 9150449835259330035736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16376365266) (lf 9298140903429819285568) (lf 16376365266) (lf 16376365266)) (node (lf 16980541660) (lf 1099000918181838922) (lf 16980541660) (lf 16980541660))) (node (node (lf 14429642887) (lf 1008913531129298998) (lf 1098969576329019430) (lf 14429642887)) (node (lf 66524279119897) (lf 900805692481929244) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 747672311309844488) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260709) (lf 7453286321284087955464) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 1135030262339436640) (lf 990899676335603772) (lf 1564833)) (node (lf 11806492703664705601592) (lf 1135017065582231592) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 122608700391444) (lf 16443547845) (lf 16443547845)) (node (lf 3457359) (lf 7453232280287582666764) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541129293831) (lf 89619861667856) (lf 101159096746004) (lf 22541129293831)) (node (lf 90068884532267569981440010) (lf 702645109854011416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688525) (lf 9298276004821570879540) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577781975) (lf 105015709335608) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 95668450738216) (lf 120952453562404) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 8265069170114444247064) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 137455464071358) (lf 630578717038575624) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 828750302635278472) (lf 900825483422728227) (lf 990885383758381098) (lf 828750302635278472)) (node (lf 1116998273120780468) (lf 8265123215508996046876) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826911) (lf 1004413776705437704) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 990866690986704904) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 7379400270195359711248) (lf 120953527566396) (lf 6509830169)) (node (lf 11953940561512800755778) (lf 1008926169741606952) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282128667113555558440) (lf 122607492284452) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342681) (lf 7305739392490930634764) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 882782500026875916) (lf 1597573)) (node (lf 1400995) (lf 7896017190651223769104) (lf 990902975944425546) (lf 1400995)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679251) (lf 6980100132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1006739467) (lf 878287699444989976) (lf 134148204068884) (lf 1006739467)) (node (lf 1351139265865875468) (lf 7895990173451506008088) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 15101190345) (lf 8265042167208377647162) (lf 15101190345) (lf 15101190345)) (node (lf 8389615675) (lf 1004411581708681284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 107214061273134) (lf 120953527566372) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1008892084880736284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 1117015860944044108) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3260681) (lf 1098953083653881864) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 963880284506996808) (lf 945853785262669874) (lf 51129237020685)) (node (lf 35738222026781) (lf 1116991671687872552) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 76972189777932) (lf 942187) (lf 942187)) (node (lf 3408193) (lf 747674506507747340) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 76973062553612) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 9150449830861283524624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028745) (lf 7600923348458071916596) (lf 7047028745) (lf 7047028745)) (node (lf 68727597867123) (lf 1004413778718703654) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559947) (lf 963877532842246168) (lf 891806189405683748) (lf 15944059559947)) (node (lf 30240126951443) (lf 9150404799263056248856) (lf 30240126951443) (lf 30240126951443)) (node (lf 14698602707) (lf 9298059838636526469184) (lf 14698602707) (lf 14698602707)) (node (lf 68726792364093) (lf 1004423676470984774) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 963869287243235380) (lf 990883183661121574) (lf 1237015)) (node (lf 66524279136309) (lf 9150404801462079504412) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 9298276029010826690656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 747672308961034248) (lf 3375389) (lf 3375389))) (node (node (lf 120957017759884) (lf 981897981551394894) (lf 891813888537444408) (lf 120957017759884)) (node (lf 68723570810909) (lf 927847081589604392) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 891789696731217932) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 882796790993436692) (lf 4765048839)) (node (lf 57728185999369) (lf 8043744265628499492880) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 1008905279020564532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549813) (lf 1004410480989077554) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301739535) (lf 89620667269148) (lf 882806686598234148) (lf 5301739535)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 927851479636213832) (lf 5839151175) (lf 5839151175)) (node (lf 1007735) (lf 115455969452114) (lf 1007735) (lf 1007735))) (node (node (lf 1677910025) (lf 878307492936286266) (lf 8117396148228301717546) (lf 1677910025)) (node (lf 66524279021593) (lf 8265042150715703230492) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492374438441746460) (lf 860288693024784392) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3211559) (lf 801715507710803976) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 684626310882066448) (lf 909835981346619452) (lf 1564827)) (node (lf 12953526433) (lf 123151745384488) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 115455096930324) (lf 7047274535) (lf 7047274535)) (node (lf 3195219) (lf 6789167508031340363788) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40133852274697) (lf 819744752043212816) (lf 107756703416340) (lf 40133852274697)) (node (lf 837765199679471754) (lf 9150287705672744402968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 864791189114060854) (lf 59928551661581) (lf 59928551661581)) (node (lf 2039929) (lf 107758515421244) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 105564055535656) (lf 891820483057057828) (lf 1224996691971768328)) (node (lf 33538661720085) (lf 8265105198911463276568) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120885321) (lf 9150566955237920948296) (lf 8120885321) (lf 8120885321)) (node (lf 8658034785) (lf 6789032397843495747592) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 107215269232704) (lf 9002839868166017318962) (lf 6107144219)) (node (lf 1531963) (lf 9298167905236374257692) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 990896930509520904) (lf 778319) (lf 778319)) (node (lf 3309875) (lf 7453367386077380771848) (lf 3309875) (lf 3309875))) (node (node (lf 10805813401) (lf 9297861653864642740240) (lf 7453376426261984362564) (lf 10805813401)) (node (lf 11953940561512599404548) (lf 1135030259721961512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 828739304229896204) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 8117459182130410602508) (lf 1597575)) (node (lf 6778331173) (lf 7084369458605781860368) (lf 120953527664732) (lf 6778331173)) (node (lf 8486466154191170060422) (lf 7896026217641687826484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 14966161444) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885804043) (lf 810737553325326360) (lf 91263491948580) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 7084360455804573614104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101190289) (lf 8265105217603160948794) (lf 15101190289) (lf 15101190289)) (node (lf 16980599019) (lf 1004418178778546244) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 981891932828155950) (lf 765703200144965670) (lf 14161240211)) (node (lf 101717107859607) (lf 783712102170083356) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 9150548944137946316878) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 828737101985251336) (lf 3375377) (lf 3375377))) (node (node (lf 85837127537679366701088780) (lf 1135017068199903304) (lf 1098976173398786098) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 100060658843688) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 882782497342128140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 93461307228180) (lf 4630683653)) (node (lf 1035923583015338118) (lf 7896107262643771342864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 9150449850652492824628) (lf 13490495625) (lf 13490495625)) (node (lf 13724918087124272316468) (lf 105014501408806) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5167521805) (lf 1134996726496591896) (lf 1098971775351734308) (lf 5167521805)) (node (lf 32439284424723) (lf 7896044216647034552344) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698569875) (lf 1008911876090331200) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672121417788) (lf 122608834936902) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 7305793449980110340134) (lf 5838921751)) (node (lf 31339772715033) (lf 9150422815860589019164) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 122609640030271) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522845) (lf 747672312182259720) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 981902379597906006) (lf 990893080071340088) (lf 221207)) (node (lf 516151) (lf 1116998268757737512) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 122606686879764) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 76972793561100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 93465736462356) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 9150566924451595370512) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 981897982089117834) (lf 9150512901047276126260) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 990893079265738788) (lf 11745239183)) (node (lf 33538661834789) (lf 9298059816646293913624) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038389123694614) (lf 1117002666804346952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 909375) (lf 120953527591004) (lf 909375) (lf 909375))) (node (node (lf 3825410057) (lf 963877535123947578) (lf 990885382684377130) (lf 3825410057)) (node (lf 106115288719513) (lf 963856087936237596) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353243) (lf 882810539452432392) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 7305739390291907379208) (lf 3424553) (lf 3424553))) (node (node (lf 1826967) (lf 684626313297985552) (lf 990902974870536252) (lf 1826967)) (node (lf 581699) (lf 981897974504865832) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7248535572) (lf 16577781927) (lf 16577781927)) (node (lf 3342675) (lf 7748398199865981878284) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79791760605864921497911300) (lf 900809545336029200) (lf 120952453562388) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 819738698689347608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601103884) (lf 900819986133090358) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8121131065) (lf 122608834625596) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731940489) (lf 117660831105064) (lf 107759387836452) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 9150566928849641881624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510157849) (lf 9298276015816687157320) (lf 6510157849) (lf 6510157849)) (node (lf 3187075) (lf 7453115184498247565320) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 981890282822516800) (lf 97863783120946) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 95662612267048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 105012488142856) (lf 1827023) (lf 1827023)) (node (lf 3359031) (lf 9002902895471056437256) (lf 3359031) (lf 3359031))) (node (node (lf 10805780625) (lf 900799095143464976) (lf 909834884116725828) (lf 10805780625)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 108858027065380) (lf 7449960523) (lf 7449960523)) (node (lf 3244381) (lf 891789696731414540) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 76973062193164) (lf 155655)) (node (lf 8265006124671490523280) (lf 1116971880478474256) (lf 107759388131396) (lf 8265006124671490523280)) (node (lf 98531217785703672605851654) (lf 900815588086579246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 115461539381284) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 963877532305375248) (lf 107759119400980) (lf 110511187435657)) (node (lf 7315365931) (lf 963853888912687128) (lf 7315365931) (lf 7315365931)) (node (lf 12322848423038629232654) (lf 8265123229802647207990) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712122612) (lf 6980100156) (lf 16712122612) (lf 16712122612))) (node (node (lf 1204243) (lf 138549404860456) (lf 990902974870536228) (lf 1204243)) (node (lf 134152768102578) (lf 810733698323644444) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248285069336) (lf 981902372551442508) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3285391) (lf 74769206771720) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 1008913531800387648) (lf 8117459203021131530290) (lf 12550627467)) (node (lf 855786745484361882) (lf 864790088797028392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304993) (lf 122604941901836) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 8117513223126915891208) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8117477196528920117260) (lf 1597587)) (node (lf 30239724216359) (lf 7084387473004291375120) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 7379535397975390371892) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 1004400584578973734) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 878307490654584856) (lf 91266444738596) (lf 13624254603)) (node (lf 855780147877691534) (lf 8043591147639215128600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843345) (lf 9298276008120105762874) (lf 1843345) (lf 1843345)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 1135002774548742190) (lf 7305739406784581795878) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 810733699934355484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 9150566962934502342742) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178773) (lf 990866690986508296) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 123151745384483) (lf 1098979471933276216) (lf 121506572230797)) (node (lf 35738221977629) (lf 900822184887795752) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 76973061865484) (lf 3260741) (lf 3260741)))) (node (node (node (lf 107761535877253) (lf 3539321) (lf 108856349065236) (lf 107761535877253)) (node (lf 57727112241189) (lf 963849490866470928) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 8043681235024925491252) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980549875) (lf 122606955495466) (lf 16980549875) (lf 16980549875))) (node (node (lf 79174300680324) (lf 878300893853155356) (lf 909824986230177828) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 864774696439644184) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482309) (lf 9150548936441364922432) (lf 16443482309) (lf 16443482309)) (node (lf 16980590836) (lf 111057654505546) (lf 16980590836) (lf 16980590836))) (node (node (lf 12282159251) (lf 107214598144054) (lf 990883184466690086) (lf 12282159251)) (node (lf 66524816023605) (lf 8265006121918684200988) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057741) (lf 105012487553032) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522847) (lf 765686710691774472) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 891820483057057852) (lf 1319067)) (node (lf 1564847) (lf 981894675969933352) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 122607894986772) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 6789149493632830849036) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 734170311808974864) (lf 97863514603540) (lf 13356032135)) (node (lf 3959775243) (lf 702645107438092312) (lf 3959775243) (lf 3959775243)) (node (lf 59928551710789) (lf 9150566944242804670516) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 1116999920441557020) (lf 108856349261860) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 1116976278525280280) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 9150512912042392404040) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023647) (lf 134148204101727) (lf 2023647) (lf 2023647))) (node (node (lf 87971199107208) (lf 1116994973108994106) (lf 882798992701292586) (lf 87971199107208)) (node (lf 136901614280857) (lf 8043744272225569259548) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103322218653) (lf 1004411577682149384) (lf 139103322218653) (lf 139103322218653)) (node (lf 3391789) (lf 891787497708158984) (lf 3391789) (lf 3391789))) (node (node (lf 6509830173) (lf 702640709391581200) (lf 115455969345596) (lf 6509830173)) (node (lf 1663171) (lf 1008923970718318632) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 105014769303588) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227993) (lf 7231925394598193938444) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 7748515293456293724172) (lf 1138821)) (node (lf 352291) (lf 7084360451406527102992) (lf 1098987168515031110) (lf 352291)) (node (lf 127008023060679) (lf 9150485876150976970798) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 120952655151140) (lf 7449731119) (lf 7449731119))) (node (node (lf 900803497552822404) (lf 1134996725959720976) (lf 111057922768916) (lf 900803497552822404)) (node (lf 7315169293) (lf 1134990677302902808) (lf 7315169293) (lf 7315169293)) (node (lf 13893197967) (lf 8265006138411358617658) (lf 13893197967) (lf 13893197967)) (node (lf 16712106168) (lf 134155384815676) (lf 16712106168) (lf 16712106168))) (node (node (lf 5570224147) (lf 864786796906020910) (lf 115455700910116) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 85767007567900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978123) (lf 1008926169741606988) (lf 67626206978123) (lf 67626206978123)) (node (lf 3350935) (lf 882780298318872584) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 109964249628744) (lf 8117477217419641045042) (lf 1286173)) (node (lf 9224227823600260169882) (lf 963869282075574312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 765688908842614796) (lf 942181) (lf 942181)) (node (lf 3522875) (lf 1098953083654569992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 945832894810177548) (lf 1409359877)) (node (lf 30239724199943) (lf 864770298393133072) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028805) (lf 9297996781644673400884) (lf 7047028805) (lf 7047028805)) (node (lf 16309182643) (lf 882796792805621798) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 107212584878104) (lf 828755793682972708) (lf 13624369291)) (node (lf 12886327440) (lf 819738700165857304) (lf 12886327440) (lf 12886327440)) (node (lf 12470404365078690807826) (lf 8043681241621995257920) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2072701) (lf 945864779774967878) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 878304193998700596) (lf 882796790993616934) (lf 10182836929063844724740)) (node (lf 35737953558581) (lf 7084369465202851627036) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 9298276023513268551766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 6272640657369000624136) (lf 3326229) (lf 3326229))) (node (node (lf 120957017759898) (lf 136352529055820) (lf 882806689014251576) (lf 120957017759898)) (node (lf 68723839311901) (lf 1135009369000722472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 76972794044428) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 828739301008506892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 134148203511828) (lf 2617368583)) (node (lf 31338833158153) (lf 1134986279256686608) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 927840484519936052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905641205941) (lf 122606955888682) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 878307490923020316) (lf 97863783039012) (lf 1171471)) (node (lf 8929043885775664726162) (lf 9298023787849274884120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16376283332) (lf 9150593972437638709312) (lf 16376283332) (lf 16376283332)) (node (lf 1056891) (lf 990907373118521426) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 1116999922186387510) (lf 801734196187250730) (lf 14429905047)) (node (lf 35737953443865) (lf 7600959364060951412764) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492374438441861196) (lf 1004393985495842824) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3309861) (lf 7748434226463977652232) (lf 3309861) (lf 3309861))) (node (node (lf 1826977) (lf 1135030264486920288) (lf 107759119401020) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 113254932774952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16376438980) (lf 108858027065364) (lf 16376438980) (lf 16376438980)) (node (lf 3490127) (lf 7748380185467472363532) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271621) (lf 783715955024183312) (lf 101162049536020) (lf 13745036271621)) (node (lf 102816082649227) (lf 7895909108658213191704) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 7084387493895012302902) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781943) (lf 1098983324787834936) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 98966985670696) (lf 6979813412) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 9150512885654113337368) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272585) (lf 9150548940839411433544) (lf 6510272585) (lf 6510272585)) (node (lf 8658067577) (lf 6124949611188743929864) (lf 8658067577) (lf 8658067577))) (node (node (lf 101165808427144) (lf 900825483422752832) (lf 93465736970282) (lf 101165808427144)) (node (lf 1116994424628740248) (lf 9150566931048665137180) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 3506479) (lf 74773770502152) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 702640711807500304) (lf 7248609340) (lf 4362346513)) (node (lf 11953832472922519257092) (lf 1117012562409111592) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 105015708942372) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 7453313345080875483148) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 9002893890470824935436) (lf 1138823)) (node (lf 1466531) (lf 8264952072126085890064) (lf 111057923014730) (lf 1466531)) (node (lf 8486466157489772093634) (lf 7084369478396991160372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679219) (lf 14966128676) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812045835) (lf 89620398538776) (lf 134148204101652) (lf 1812045835)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 9150485882748046737466) (lf 1695945) (lf 1695945)) (node (lf 8255332443) (lf 909834883244310596) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 7248609316) (lf 12013723795)) (node (lf 101717107957927) (lf 1116978477548240924) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1135030259721961548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 747672307484622856) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 981894683016511560) (lf 9002956961756329164850) (lf 51131384569877)) (node (lf 68723839311931) (lf 1135006070465789992) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 122604942229516) (lf 942115) (lf 942115)) (node (lf 3440961) (lf 801717702841499660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 1098955282677825548) (lf 2483134469)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 7896071253637961613364) (lf 13490512069) (lf 13490512069)) (node (lf 68727597867061) (lf 1004418176765280294) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957195) (lf 981891931351760920) (lf 990885382684229668) (lf 1140957195)) (node (lf 63225610018867) (lf 7084387477402337886232) (lf 63225610018867) (lf 63225610018867)) (node (lf 16309215443) (lf 927847081589702720) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672658419804) (lf 108858631249990) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691192343) (lf 963877534721294388) (lf 91266444918822) (lf 3691192343)) (node (lf 35737953558569) (lf 7084387479601361141788) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 122604673818632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 7305658325498614562824) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 1008919579315667022) (lf 909828287046959160) (lf 270363)) (node (lf 8389107741) (lf 963875879145439272) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 6375637012) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 909804095509135372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 891803990382395412) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 8265105194513416765456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129207314800843) (lf 1116991671688069172) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547829) (lf 1004411580500721714) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301723147) (lf 85767007789084) (lf 891813885987192868) (lf 5301723147)) (node (lf 33538930286643) (lf 8043681219631762702360) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151127) (lf 963880277192048712) (lf 5839151127) (lf 5839151127)) (node (lf 1007727) (lf 122609640243282) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 900822190994817082) (lf 828755796904312874) (lf 31337759285257)) (node (lf 106115288719541) (lf 9150485866255372320796) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 1004403881100640264) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 9002812823478508863496) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 6641512492847125954576) (lf 108858631045180) (lf 1826971)) (node (lf 106115624272032) (lf 136347495530536) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449927751) (lf 122609640030228) (lf 7449927751) (lf 7449927751)) (node (lf 3227987) (lf 765688906493804556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40134926016521) (lf 878301992559493136) (lf 108856349261844) (lf 40134926016521)) (node (lf 1053944579064422562) (lf 9297861658262689251352) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 7600923349557583544374) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147497) (lf 122608700391484) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731956877) (lf 109962102112296) (lf 909834881834975268) (lf 9731956877)) (node (lf 64325524299813) (lf 9150548914451132366872) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839069209) (lf 9298140907827865796680) (lf 5839069209) (lf 5839069209)) (node (lf 8658034753) (lf 630578718649188360) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 927847087293972544) (lf 882803388063383602) (lf 6107389979)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 990866691188293640) (lf 1843423) (lf 1843423)) (node (lf 3326259) (lf 882780301003620360) (lf 3326259) (lf 3326259))) (node (node (lf 10805813393) (lf 810727101253877776) (lf 891820485607211076) (lf 10805813393)) (node (lf 15369576645) (lf 1135043453861691432) (lf 15369576645) (lf 15369576645)) (node (lf 7449976939) (lf 107758515421220) (lf 7449976939) (lf 7449976939)) (node (lf 3490139) (lf 828739304498331660) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 891789699013197836) (lf 1204363)) (node (lf 3557072901) (lf 7379517363785671557136) (lf 1098999263142969436) (lf 3557072901)) (node (lf 8486466157489704943750) (lf 8264961099116549947444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 134153237332004) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 878300893584719896) (lf 882796790993436708) (lf 5033517067)) (node (lf 11745452199) (lf 7379508360984463310872) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 9150548933142830039098) (lf 1695889) (lf 1695889)) (node (lf 16980599003) (lf 107764958167108) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 765703203097755686) (lf 14161436819)) (node (lf 135802102669479) (lf 6715425576528734748700) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 8265123242996786741326) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 74770817515528) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 1135017070347386952) (lf 882806686598266936) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 963870381587218472) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 1004411577950584844) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 891789696731086860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 97859890610196) (lf 4630814725)) (node (lf 1035927981061849222) (lf 8043681215233716191248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 9298023803242437673012) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724936101522781798452) (lf 122606687453222) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5167620109) (lf 1135014318682636312) (lf 828760191729549348) (lf 5167620109)) (node (lf 63225878470707) (lf 8264979098121896673304) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 1116998268757835840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852565098911132447113276) (lf 1099000917913403462) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 7453367402570055188518) (lf 10268893331)) (node (lf 66524279136297) (lf 9297996768450533867548) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 630578720997998600) (lf 53332555816989) (lf 53332555816989)) (node (lf 3359007) (lf 6567806576947399835656) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 1008923977362178134) (lf 990893080339775544) (lf 221199)) (node (lf 516143) (lf 1135012667535654952) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 97862910623764) (lf 7047258149) (lf 7047258149)) (node (lf 3293515) (lf 76973061996556) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 97860561813524) (lf 11208351879)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 8043744285419708792884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986667575) (lf 105015306715186) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 981891931620196380) (lf 101162049536036) (lf 13892722831)) (node (lf 33538661834773) (lf 927825091357147160) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164807) (lf 1135017065582264392) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138689183988937637950) (lf 122610311331932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 981886984287633466) (lf 93465468174378) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 981870486714155036) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 882780300131205128) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 828737105206640648) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627507527822) (lf 7895891089861657165840) (lf 111057654333500) (lf 8191210140627507527822)) (node (lf 614467) (lf 1008919572671741992) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 14966161428) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 8117333081340843999244) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 900827137522073616) (lf 6979813396) (lf 79791760605869319544422404)) (node (lf 4093992997) (lf 864774695634141208) (lf 4093992997) (lf 4093992997)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 8658034793) (lf 122609103093820) (lf 8658034793) (lf 8658034793))) (node (node (lf 10805715085) (lf 119857706909736) (lf 1098986069003108388) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 9298140881439586730008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967193) (lf 963883575726948428) (lf 8120967193) (lf 8120967193)) (node (lf 3195139) (lf 8117197971152999383048) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 981891934036115520) (lf 1098976173398392882) (lf 12550643867)) (node (lf 102816351084699) (lf 1008901980485435432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 74774039224328) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8117477194329896861704) (lf 3408183) (lf 3408183))) (node (node (lf 12953329817) (lf 79169937801232) (lf 9002920942854914785348) (lf 12953329817)) (node (lf 47834058006599) (lf 8264952088618760306734) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266891) (lf 122608834625572) (lf 8255266891) (lf 8255266891)) (node (lf 3277149) (lf 909804095509331980) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p34272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e1ee9266a48f0f8c923527f8af249fa918c56124610a9e1e382a684eb085413a4279842a09e213bc21504ed0fee1f183fa8a5f15e4297446387ce118a22ec3e708b9116e1f3845a864b0f141924329878a0ca2195c3c506550e3e1e1838e87130f0c1c4438787860e1a11fc213047d08ee109823a8483084c120427b842a09ea165c21705950b3e10b82ce897f0fa425f4239842608e220ec3e5083913b62bd84ec89d715ec27544e98af613a2191c3c506450c9e1e2832685a7085c16942cd842e0b32168c21705a109f610a827c883f0f9420f441b87ca106a20bc3e5082d10661f2841888bf0f9c22f446187ce1182272c57b09c9139e2bd84e687af0f041eb45898aee162229bc5790a6d14ce2bc85328a6315e429845358af214d28d5c3e723554c0e1f29302a5ff0d8497f52c7842a4b1a927c57b249d06d610b81b4a4ab0f1492a473190821cc2990c03d07e54c7e098931da5660fca98dc10d25cd4c662d386588ebb21043ae531780e63c72977c14525de059a3c0c8410f014c560bf81aaa62700f4988c63d07e61ea441b530f82164b9a986c2a1015209e2985c72d106d4c262ee8688a60f0624922530580b6019c21f530380ce177c20f40e381c6038401443f387b60fca980c5a9003a08f297fc3c50cce050c19352fd8ac6162296ad2fd25aa2a0419c8b9aa5ab0d3c96a52fd958a31cc19e8bb0a5e3051497852fb83ca0e540b9819e8e7b1e7c39e52f98d420e2297bc3c502860c8a41fc841107d4bd697a92f714fe0cec53e52f786a60d045cc52f586aa0cfc1a88aaaa057119c23a902aa5e71b8436252e787b600f409792b307e531ee63d92e6a5b30fa41f184ce967b4b645a4839316794bc62bd866d081e13aa977c57b245a4b7c33684eaa5db2b6c0398a42a5d72b341c98ac0a5d315dc974438b87860e2a974c2010b1131ee63d834f06722e8a63dcbbd067a31ea973cab5151a0cdc56652e5802a007404452e3a5ba4b7a970c01901114b7e02d823ea5bb177437642c584220b1296dc1f502c94b661cf83ab19214b5e350838aa5ab2ab419b8ac4a5a7174c02685ef25a301fc967c8250e2f201438b41fd83fa05b2966c3c103fe0f5a965c0d305390e361e1838ca5930f0c350838c836305fc0d852c78c0e02c413d52c58dde18dc35d52c389aa141a960ca3901722d3295ec50119d9409e27c84f309ee33e27ccc15d02b23e62808d027257a40442339032a57b409c95e846520294afe21985bd07e54af62359027a052409c238900ca0b33d040ac9058a5771b8434652b9828a13a2902c46d08d2481295bc1c703a2059a1fac5c307e91ea640287a8a56b071c0e8816c8e5b201439652b38f561cbe3c8872ea56316942d386aca45b177c91652af8dca1b8411b832b03b20a9a956c3c1040a0f5a955c6f3079d4aa630b810b025e0b143b98726a54f0f942be857b083d4a960ac812e8ee721243b952a38b921714904416fa1fa170487f416b82d607240b752a1823e12fa189c3bd06254a7e38987a2a4f70ee493d529d80660fc294dc3e500c2039420f5299862e48b294bc0a708b94a560c0817d08b94a4e3c9876b90ba1daa948c56f0b0a0674947c809251b214439b528b828a05b2066c69d0d3616d2064c0c9001e033211ec21304794a26053845ea45b084c9165287837e03c2942c69f0ac21b2a941c1750a314a060538460a4ff1a8c25d8532a4fb15bc0f9927b0b0a1e6c407c811101d49ee0f983d2a4f3050c0ff835d02d949de34c817706f549d61e186a90dd949ce2bb85650b1149c62bc83c30d561bb2937c6490d9106d6317811f059d06ce0d981c7036949b6173810b026149ae1a7833d18e949a62df8222a4cf176402a8408a4cb1d2c389c84b0e25498e08080c6a4c31a84376525f8dfa1e821f6c3db07d949762d0859b0876106a92bc04124ad496e1ed83f4a4b307d40b4482b8f4a20e4415525781f6031a359c6b30c7d4956338814f064d494e081808c8f731ee442487a0a4a30434098524f8ce2053c274524d87c2185408684b2a49704c4924c74d0e5720bc3954741838a1fc44288740a48f01141fd52458d3e14ca049c0a501850246049800d0121490e1f386070162117a91dc0a5053e09e23a9d23b0ea549061f18437091a0fec2ce845e892715f4249523f850e42da91ed0ef050e42e23acd0e5050e42ca387c70f0eb11ed640287b48f5b21243dc46fd8dfa1eb291dc849103d1f1641887c48ecb21243b247d9828a077a383c7070fb120862e984068e031c0441047af8e021eba3dfc031005a3ef23aac84b0ea91c2e38587bea47321243a952378baa17ba91ac0f50e4720340a6c8310e4505260a4814d005148ce0a0813f005148c634f81810a6548be06980f288f7182c05e847aa45b019c11f522b8f0e217442643d187720f42914c0b901d5489e9138347065e0d0c5d15227a44e31ec1988bbca44f0cd41a58b98a36f2b9c68a84f31a1546ae0be818108c145d68ba91b708ea46aa8bac46f08d246c28b9c1cb03a606c216bc2d722ea45ca912cfe51f620b948045175a44a43cc16c917e85af45d417682d705d24342912c2db05e243028b9d17322eb45d417082f7217d45d687182dd22e945ce869917305ca469a1f7c3db07dd488e9119225005a00c47c95225a4463c1c01b8eeaa44700bc01a803b1dd9) (ReplayFast.packedGroup 6 0x308414e473f829a1cfa9e8c7f10f954d5e6318a1918d207c462b80bd18ce4f4460082a9187a2e5437c8585246a203403b814d26ae312a9e8c1f101a603c438e814d0ed620342c286d10de20a6c636825f04c230b49e7c17f2591319e2a3853b18da4a1463353cd83ea4adc0d553cb82f606ba9e4c3fd09154f1e37086caa78b1bcc1d69396a7871f2424453c18a8e31b29dfc6690dd94ef622193bb8c1e12229dcc6290dd94ede307829aa76b17bc9d9c7010e9546ae8d584928e171c2c3a153ad8c0a09f29b9c4b50a661b842744c6394322cac0f18c5701764eb4250849b1896317406a80f1029a1e646318c01055230f45ca936f07564dcc6364c6383c602ec06a80f10e3a1f243b5860f10920a6c610c48b09120ffc2218c631842319a9d8c69f0ab21b2a610cb95044e09846108c2d0ce249c29b7c3af26dd4ce699c80f0a75b28645958c570176078c6348549275a30f49d7c3ab25f94eb60f183c1055230045ca80d301e21c740a6876b101a4ea42c28c6d0da20a6c424825f04c2089c6168c210d424b241c481c703ae0f5c18d86eca757034c07853a98a964e9e3788584a74b0ebc9c453a382e64e8634a837c8fb315ec3ec539f87a24e7635e939b903a1e529ccc4890882110c633869f26d94e5e0f780bd27014e56130837ca72707cc97e53918ea21eaa9c7c76b0e394e3634c84430a314e2e06d848aa71307942a592fca70f1aac29b538582860c9a9c1c0d327030f449ac80f0a6ff1cf442c537d82ee1a641be537b83421ce639c80f0a6f3072c0ec8166a6ef050c194537580b608f2995d32b0b094dce2bb84a70942126c62b8a191896317403b81ef01aa03cc38e814d0f921e641e583d1066e1b44610848909160f1422183ff18ce318c34f86710dd94dc69ac83d0a6df1bcc1e8536d830214d29b5c07701e54da62ef841ca6cf05d42a286930a314d963c88856a6c71cbc3f6536183ea06b29afc28106f94d760c586ab0a694d6e102885aa6b31c943cd535781e2035424b8c5ca6ab07cc97e84ef0a76318c63392318af612d491853538ace4cf29a8c3d1052a1da43cc534f8df20f429a6c17503414bf637c92fca69705ac0a1836ca69303542445347814e032a9a2c1a1251f4a3c2c253438d3e14d29a0c3ff0915080e1018588a67f080c42d533d83f6162299dd2ef01194ce63e4871ca66f040c04853358c1e0a72999c7c909154cc607a8739829a1ce2997c7070f4d4cb63498516a6571af4994c81d10114c9e39180f2a5fb4bf41e85325879e4bf63cd92f5901e161291ac1f1017a48d42c252ef80ae01640ef47098e121d0a943d28703414b8e0e28818a5a7010406192cb802e022295fc5c726214aae0fa8166a5531a4c41852a581aa03ca94ec78f10254a4612f837ca507047c31782d0a4fb2074360526d8d76170435e526984264bba91dc42d25a548a610992e2a40b08449544c7b83ce4a42430c02f2549217e1dc927c90bb078c914485b8aee4bf2428c46f2409213e01992be90971a743764849877e4b2a420d2f518f520e61dc92aa87eb0f6c1fa483587b64a72418c571250520861ee8820905f082c934482d807a49b2408c6630d0d201610a923a87a70ee41e9429b877e0a6a136c20f04d911561ef84548fef07bc91745858ade1612201c3dd080510261ee8408862b0ef418a4235841a08d2119c20d04650a761df829c85330efc14c445187be1142188c3bd06210c3e1de830e86f30eec1bc42238416088a163c211058d0f3e1dc83ce879b0ee41e643cb87720f2a1f8c3db07e11e7e01e83ee89630f84258440587ba1012203c3dd080d102e1ee840a895b0f8425644af87c212ba28ac5710a2914662b88518891315d424447338f3e1cca3cec79f0f391e3e3cf878e8ee31e7c3b847638f3e1d8a0e2c81103891cee408873a8f8f20443e347cf90221f3a3c8c8110fed1c96408872480171e4400547518f221d4238dc7910e351c663c887188eef1e443bb4709900a1c22400c80510011fae40287ea8fb720143ed47cd90621f323b6c8310ed91da641887688ebf20c43af477b90821dea3efc8410fbd2076428884e8fe321443f847c390a21f0a3c4c8510f111d9e4288766902f217440b470d90ba1c323f7c85d0fdd1f2642e87c88f0f21743c3477d90ba1df240dc82f10691ffe41787fe8fd320bc3f44179907205e23fec8390ff91eee41c87ba8fcb212c3f24611909218423a3c8490e8d1bee42486fa8fa721243e946df90be1b7a40cc8610dbd205e42d86de8c2320b430845999032166240ac8170b311d1e40a85988e8b20742cc4743903616620e2c74503891cfe3a181c48e671d1c0e2470d8e7e07120bcc73302f1002e386800a8e131c2400547058e0a002a381c70300151bfe37f800a8df71bec005473783ce15bc2c2880910a21cdc0b9819f109e1a5435d880710ba1e1c173837b87760dea1bec3bb06f9146e2b8851a8a2f15c428b44dd8ae61372243c575090d12162ba8484891715d4245444f87be113a229c3df08a511361ef844c89670f84259530d842a4c32983c579260d4be61e192f8a48b15e492252df84264b7a95cc57b25714b5e1e192d6a6470d8c96652998bbe4a6293dc6f924f54a561f39294a52f0f9c94b52a18c5e4a82940c3e7250149ce0fd9272a4bb017492e5277877649da944c3e72511)) (q (ReplayFast.packedGroup 6 0x358ea238d68904300fca4583c5078e08e411d94471042005c2d28d631ade1bf423084250f4214741f884711ae9205637283db1c1a084440a87af1043522c1e283c7047208eca238049002e16946b18d6908be109423f88208dcb11043724e0da9160f141e385d10ba6090402d8d628dcb1b941e183c5078e38342d286090482005c13a4e0d87860f1c14182771c0f511c6a84c718586511c6a342c38422522c1e183c5078e39cc1298239047637d46fd8e1f1c32012400b85a50ba20f6c019843304fa379c2fd82c11c02117c23f88210dfa1ebc3d08815106a18747068e06858317ec1ed821107860f14233809f07e21e843a386fb05860b046384e73a91639cc7488dfb1d7200fc21994a91d52119c1f887ab0ea220bc16e8e78a953522ca4782831c9539ce73994a91be952b673783f09c1b11c42618e0c9ce7174c216804d006252a473987490e9e1d2c37e87170e02102403f84f90bdd39ce41782dd1ce552ae2e9842d1cdd52a62e9842d07ba213c737ce6f0f45523e1e183c7280f181c058827c9cdf1c042f64e6980620b94417426b9bc609ac1e383c50b3608ea732d3b30bd939467228d09280e2b82722c4d3236e13c427c8ae49b87169422f426b9bc6522c0ed83c3078a1ba41e383c1291e0fec210944709d6073411c823b2926012400b80190b4a169c2e8868d04fa0b4c4208e451ca239947368d551b8639a41354dc3898a370c737930b82160b9ca46930b10c109ae1ee84090f6e370c10783c3078e00bc085815900162af41358a94a94f13fc692548d8b760b9ca4654a58812164c25854a38962528638387b2a76b16fc9da882ea93f2bf429d8b00839b076c0e681669cd3399426a8e68a93b1be429d885ea93713e427f8a56a93329644f284f314c1524e1e286e90782524aa4bc5bb0cf648eaa4ac57501b60712a49c37106d652463288686a8bf042c171945ea91f0f141e3800d0471523630b8e2aa9170f141e385df00ce0902a44c03b05de055ca2f54878b4a005c12054858116520e00b80c4a903057403f547f891a490aa3ec5d3080551ee28e9280a8f3017420e54778b9a51d6021843d07f538ae33d863c9bc7378c7155473823e18bc1694e3d80860fea6f1cde3051a38f2a38c3c3078e5182a37c3c707820404157546b86760ce4a35546da61604baa35c12f261618f2a34c6250599519e21883f2a8cb2c8c59083971659518e33d8a18a8c3029413a545f825e4924417545d885a174ca2dc04d0811516601d9457825e49241115455807e508aa29c61d022a12c2a28c15b025d513e40d874ca89b51241b6544ba8960cdc19e8a9ca89729ec19c8b86a8931ba43435447878a0f1ca22c05b0471510e1d48838a70307bc9c053b98c5a4ee2a20c6950d7950fe2e69246a777036c9dd543d8e0e1662a1dc14502cd4f7e40787910b0a06dc28c53a98a7a1a4c37881e727520ed49ef54398062093c2e482f1286f01fc9328222a86b062c3558532a86719243455359a6b20f4aa18c1730d2a0deaa17c66f065550b6378853d0b0950ae0f88c00a853197c09e8314a84f0edc13093a2a84b18cc18454238b960fcaa10d3290d81507e27f84f31a5d507632e83410d05506e7b0815920e1506627d84ff09e2139456a53af83ce4ebaa0bc341026e197418a5415898614daa09d413238219f491054138cf61a048e2540da57a2c0456c84f515e94af681392bd1a555026a04940ca82313f427d8a74a81313f4a04540f89de2a1a276c14f09d95036a058cef09fe2b52a05c4f109e62b6aa04c4fb09de2bda90ac17b035547ee808885123f611d490a540789fe46da08ec11d0232077aa02c4bd0ad52dc62a385490a762dc2a01c4b509c929de53b85470a9629b253bcae90a9229daa00c1eb07521bcc1a283cea7ff1bcc3498541273d4ff61e1817f03bd4fee0bf838ca7b304f49ec534f83e609841c9869902ee4d3c1be87890f294a4e949829aa7f307cc9a753f782fe4b5a9d7c1730d3214fc1be93af03414a1e0f187250e764a1a9fad3a927e71c8c07853f1827a197c0e2878506251cfe39f80f0a7df01040615331896a13a20cdd33103354fb60258234a7d7049c0f0819ea7d3079c9d453e78d261af29f2d3e516e6153468a53e58a96151c5b152778f0e49da9f1c14f09d54f860a284eaa7bf4ca435d532b8de24caa9eec3e907ce14c29edc17f035d4f6632f8312a7af201c2c253d5826a196c25584e8a7a71ccc3e853c1a6fe06829d7c73b0f191cde2a58736a74312d492753998e021e8a9abc38d01b6097c9db5355875630f297ec5db08394bd63c881750d26071426b851698db3dc489c824521e131a694681a098cf050c0b44c5d8fe2202262bc7910a31312e9ac927a987b0f44616c1a118431cec3cd4c0181aa03c2595d39107e5286650c84a718d20aac1568c3d03e62caa314c6290ce52cae50c84a718d2315c6108b2b18960eb46368393185a05fc964825f0df2127c62e8c010c1e036c14d876f18ce4bd2625ca19094a312c62b84a718d24bf49aa93c0972b05cc5ca4c6382f605f40144c218a924eba5cac3a32741286650c8c6326ae128424d8c571896317406a939903de30f46108b950e3a01dc05e80eea73303542b280bd01e21c743e48c21187a4f1463686cb27321a843688c2d07264e5a610c7c90ed60aa4600860f276e) (ReplayFast.packedGroup 6 0x15ec57b84ef0af22bf42c585930afa4b9c2c18e4529b614eca598eb5252e131ca6094fd006a51b47154eb18af615f471b93031d6154b62bd857d1ace4c0c6a754638c661b9c3439462aa5715ec2be8e67a60638b2714c57b0afa399c9818e28a98315ec2be94c0aa53005c0655527a4721c42a92c24704a6353aa83c57b0afa541aa91c0a504f152c637e94b0aa4315ec2be94bcaa3f1c643db5437809650daa64d51f29922aa2a8fc4f109fe2a92a8cd5191bbd547618b82ccaa3354646dc551b814a498aa8cc28d1b91545e6eb94c71b8136466c894f11b455456765850d1dad024e08080928e8b045430e87449bd30a246f455138c2a18f2727c28f0502393aa88d39907e5543e97087a2906b10cc41a54ed831e53b2a86c5d500960934119550b85e22862a84c1030951541e2ea85d32a0b37949818dfea62310bc9884dd188d210bc1f84dbd8af615f42ea85d31b7a4c0c6e8550396c614fc68a550196ae14fc67c54b38af615f42ea85d31c6a4c0c75653d3a7a612222c8c5950b2252ca2c1c57b0afa17542e985819c624c0c74a450f80b60c5c14f823889b315dc2bd856d0af215f46738cf919ea33bc24184810b061604288850f09b6136497154ff9c5a4c0c73e54fd8af615f472093031d7d529e2bd85790afa349c68e84431a153ad62bd857d0baa174c71c93031d694e8e6e4828b1b714b8638085e89dcb0044970482d8af215f494b47f38dfa1f4c25884af0b26110c201478f81fa0222382c4ff1a39186e08084a8858f1c1c382404f8c2e1cbc2e383db05ce20b4085863f0c7a07840ba861b058e0b142a28517074604dc3f987f90f021e3c3999417009e4e8a744c5770af615e427c94a69c2f385c772828d1d1153ee02e92a6a9f317e4235850d089953de2bd857d00ba10e420c54f58af615e42be845d08b6007ca79c5ab097d53c62bc857d0162181c23154ef8c4a0b42a76c6af0ad553962778aa8a9b715dc2bc94e50886536aa72c5770afa5392a75c48b29d31b442c254e781ae036437d54e595da13c457754e3a7361ae2a70c57b0af2531aa6fc6e30d95536e57d84f115f929c653994db14e1537632a86c894eb073c0eb857915fa14fc0d78a74a9b714ec53653b781b64edaa6cc57b0af2341c29e8d0ca5674acc09554d78a0a53563f287a2a527036c3079292a9a707cc37c86930a7a0ea4a2194d1a7361aeaa67c4f509f62f9aa66c00d0b360fea95ec6750aee15ec27f92bca997040c04454c989f23182a63c3e92541531618682c4a9870bec11154c19b3e4c0c6c654bd80ba1062a5ac6ab03160e32a55c58b07e54e7e3798693273d186e30d8695058d4da603393689cdf39bc1f645ef885e16f4340824b0bdd526ea5e80431e0e52d4a5582f91e3d5266a4d9498a95752ac41b80430c2a3ca4a5fc5bb1c5552ae0218f0700561cb4a5554bd851e0a2c0218f708fb71cb43ed812f09f212c2a5dc055046552e61458f70a95752ac78f54b78f120dea78dc2811e8d3c2e78582e505ce3c1a785cf0b05f63c6aa5ac0431e5a0a2c7b954b3896252c60038408a95f528425654ab85f2064c92854a98d3e14baa47c67b0bd1522e14f948784f2169411e54858c0e1182228c09b0bf21142203c5d3085a0134203546f862e08faa25c6a10d8d4fb62ea93ec8eab174c21685ee8dff1d5437f445188de11429d9c317059d3b863ee872f025d13b633884ec9d7316742cd848d0836005c22f4ea9806e00c477c4e9f8a022dca748c6f90b0939e613482671ce70834114822b0e1130f60f28c3c9cd304040644e5f822a1874259477782b201fa3a2c2c70eee1d12725c6f707a5390e23883f4813b1234053851d08b9013e106809d009e002a70fc011003e031a70cc017018d383602094849c03004400f80c49bf715cc2584df5831e030a359c6150d6537ae008801f1bcf04040624de3885a0b6a6bec5d30bd935d6086812e9adf16ac13e4d69a53e0fca6b1c15325cd357637e87a107e535461e183c5078e31c613b948704e909ae38b82da848309ac1208c710b7e16f46fa4c719d3e172c709424184d609046f148218ca21a2240ad44b17050b6e026807e858700ec0ab824f286d0b062d5865884830b0c16082d5048218cc1e283c1102a37ac16d944d1bdd205616a8241078a0f1c1728d6e8583522c1608e911d3e37d42e994471aba10b412980310e87399411146e5a76617aa160c2c3291635d430b8c71058237ec75c86e50866094ca548e691d521d3c23387a910691b96a458eb90dca20546b185fb291e392a160cc71058238646b4803f084a094ca5583f2858331c421285d30c2e08441ed83c3078a0f1c6a894471a8e013401982390476005c2d2827d1bce17ec16087431c021ed4410845e9aa3185c1e183c5078e35f412982390476511c40a80170b4a17ec13e8d509aeb36b46ba4e07807e2caa6d6c3c3078a0f1c6d682389afb00fc2128b2b9656088a161c3c3078a0f1c1618d751afa36b600c82d30b4e08ea6bec3c5078e08e26bac3c5078e37ac6b7ce5f047235bc2d283c3078e005c13e82831c8535be1e283c7047509061e183c5078e0b3416585a700320902161c2c318e3384c770946f051e36b2410c47f080d0b0e1618c711042511c6ae4821904235a6a238d7c90431b946b1948f104217ec70348218dca358c40a861d1041))) (q (q (ReplayFast.packedGroup 6 0x1c040478e390b22186471b84d5095e264c6708ced0812539c02980c1085204ac961867f02ea079c34bc70d27ad18662bd857907d24a842618eb48b2315ec2bc810d021638dca638e268183002453a84290b064af42f4408f94ea10a400485770af615e40478ceb19da14ec66b408f8a72144c53a84290b7a0fcc3d5872f07d600242bb857b0af2135471b83e92542389c268810b0c4612fc0088019011e030497382e31bc903062799027024e1944624408f821604ac0a98159011e353a004ca7508520ff42bd857919de38d47168e31087e16f400483e92542389c28983f30f561e9c397871b10365464a468e410986188c71c84bf08ca004408580190c32363404d8195018204ac07485908c3315e4004857b07d24a847138a75085238b471885bd0a260fcc3d3881b2a3252347208623097e006408583fd087e007c00887ab0e5e03f42c88df5025516460a980888a2700fc6f240099c5a38c42de8a750852160c71b84d500121f5438387af0f4e1024240c00107e5002653a8e3709aa33bc71a80091b1a4e8c08684b1095e186434b851314ea33bc71a8583085238b471885bd274600d46e887a10dfa100c240840900a2014c3d1870108d234ec2bb857b1a12160c2b684a50bd2291c33f81f125c500267168e3119de38d400484671c7d002653a83fd1c5a10fc07e84d51c6216f46778e35085234ec1ee85830aee15ec2b683ed0f421e8c37e87ad0e021024201859100120014029805109021d1c22986190d2e144c5238d0903e217a40e2867f10313ad6713948d1c8138b66778e3514ea1b9c75a8e2d1c713ad66778e35087a353c53a81dd0af6073c2bc951902ce056475a84c51c6e13542868af29d6b15dc2bd86e70af21a1c75a949f236d38b626386871d6a130498894a69c4b50f42584cefa9e238944168d8d050a38b2538c15914e1136653a84290aee15ec0e781d70dce15e46778e3909b238d44168d8d035a06545a88b5516a613c429e950116b24c4e324868699df29d4214857b0dce131c3438eb519de1304988c4d51c6d136653a84291a7615ec0e781d71c7213647209311098a36340d68e37032a13545a844d988521b9c319867b0d0e1362988c82d1c6a15ec2bc84c71c7210f42628e3709aa14346754eb58cf6390272bc6e303ae016c18b946f0472169c72b82cc9cfb08e472bc29f071929d653a8d669c9b4b9c095940b0c924ea456e4d678af615f4a824a7594ea54622c0c57b0afa160253aca752a5a00c412985bf0af615f40ac945f1ace5384758810d28ae0bd4a7f4e3384a616fc1779489000e0b0a53ace2b1cfa38ac53a85a51bfe0a2ca608e33100a09fc7264e2b8876548253ad4fb1bfe29d46b38e2b1c5253ec72b951914ea359ca708eb11c5638a401d82510b7e088c3a7872d1ccf0434a284a75a9f638cc9ba8dff14ea38cc02d829f1c9a0a04a608d63808203ec0464a75aa3238cc53a94c1053e0a047264a7588420b8c2df810b1c66016c020843d01fa3a546b180888b0717442ea85d314ea54b4a7d85832a31395e1748e7c9c5753ec98945838baa174c53a952d0b061744719950705c60bbc6b393111c5129d653a82532a0d29d62ea85d31c5638cc53a8d670b06541c16e952a9c5717542e98a751ace160c2bd857d2606541c16e8e7c94eb10d4035858305aa174c2ea85d103ba15dc2bd81cf0dce15e42be8e2b1c5205b4346815d14ea1a0456d94fd0c4a395c981843f15ce131ca4f8eb49caf07743738e3306524a9c00c82ce9c5701ac2e985d503ba073c373951902b2059c71594fd0d0e19ec5464e2baa32160c3128e2b05ea541a715c5d50ba6160c16a85d10af615f47338e331b7b0c5c167801928dd359e2bd857d28d929d62c182f12a0d1dd612982228c7b513c11145838ba617543ba94fd0c7a160c72b95068c7b54646b385d30baa1dd4a7e867b28c61b9c3438e2b0ba218f46de84c10aee2c0453a8eb49b7b07740e7816706b253dc96f8e328c7b359c2e985d50eea53f433d858b0b2618f441b872d1d620434a9895069acf1dd471585d30baa17446de951902b2359c267952d29ee4c4e719931180b651ba72bc67b0b16164c9884dbd8af615e41f492a12a32359e2e985d50eea53f433d858b0b2618f441987730ba20564a968d670b0653dc7198e5725be042ca624d678cf6162c2c9842f26251dd62e985d50b16164c2e8857b0af21dd475883e9254213143118dbd0b0612fc01e842f020e00641f992e7254e1e840ac8e331ace395c3b9952e8eeb174c2ea94b30eea541ca6d95188eeb52cc3ba95332a0d54d63898728aa6717542e9952d086a162c018825304461d3c396871700fe001ca9947759c56174c2ea85930ba253dc71992df00b651bc1868e572a0e045416287750e5a54cea8c9531807604baa97d4c525bd536e0a981592a5a53dc0218e331cfa016c145808901f65302a59c5d30baa162c2c985770af615f42c1842f296636f4086803d25ce0fcc3d087ab0fa61cbc258813109e613e40c794db0ca2195469a83b729fd536e2bb8579143219242b554b38956132a595c03f085e2caa715ce2b2a314c4601f93109c5717542e98e290d021b9c34681dd0af6073c2bc857d02b605a445d8e2b021a042c75892a128db395c9818e269c5707740e781690ba61754714815b0dce1a3434085771602) (ReplayFast.packedGroup 6 0x4f9a785cf0b1e2a0b8c7ab41a583ce14fc94784448347068c0db81a4a81712d4a1a47378de21cda9ccd39907d94ffe031823ea20b441482382e721894fc6941832aa21743f47df846922154fb65c48a81024e2c329f1c4b900514f5e0c5838ea1f343e488590fd08ca44529dec06704794e8e2ea950d0ea617b29c6cf0b1e594e0e0069482a6df1d5c3da9266a6ab00bc79053478ad20322990c42d086647da988c11d097d43e698890f908d643da988c46708e2441a971c17f07151ea63d48834a57b3ffc2338ffaa5434a8487b846f1f654a8623a84671f6d49862349006a497029406352298cf62cf290dd209243611a481c5205822e0b3a03ec0330866012ca86952700f9473602080c6a39307dc0d54ba5977e0e845d251b780ba106a8cdcbbf076e2c2a84ac01704f129be3798a6e8e8b0f843a2508d8ae64fc2595c5bd16551ace17c86b2a04f00eca2f42c385de0b0a768c1ef27051cde1ce87369d8b511c9144eb585ce4812716c5c31c59353e08d8d4e888b14fc22247758b7e1dd2098c5bd02613aa61e192608bdf17542f74e7d877e5252736c0db277939760bb938c9cb709349f64e57807e3aa2726c3a32861213e0f2936e87b70f6c42748358b7a20d2720c045268d38fe2e394669c7314742304e378ce24f8a718c55f1c6138d632e83129c6312d47134e2d88ce0fb2713c1810a6537d603284189bcb01840ef4dd181aa121a6d5cdab05ca0b8c8464daba0c60bec8c54d8d9b1a466c17d90669b1b0b9417190949af3090412382431cd9353e0eb81d51a7b4ee416848b584260f942ef80cc916722cc45a85b493a707940f781eb13a534ee33a8e451a1213fc5704d079a0e11c423391dc9a0f473423591c885ff0acc17f4cef83ce1be49aa485f8df2217a62bc2050b112da6057852508c129c6052827a94df150434993e727fe215c0db8c56944307e41eb49938ca21a3a222c175088922a60f3819e888b079c0d044078dfa1d1c222840689b30bec1738dec8263109499040098012131426c8131098e3b42098ca7509aa160c53a8009026210a426c85cd03ba15ec0e781d7098e54640d68993115251d40b38d7902b229ba4c9d51903ba15ec0e7947502ce35e40ac8ae0915336ac01a80bb115251d46bc48a9809a0564204951f00f51e3e0ac8af489b329d409885770af6073c0eb85790a72136426a81ad09b61d0468485431a491d062bd85790f1d136e2bb857b0af22d745b3853b16d1136629c8131001213142e681cf03ae369c9d181ad032a07742bb81cf0af251d40b38a711ae504c600485cd28ea00242e684c514ea131c09884d909b654640ee8577039e15e40b38d7302b21d045718e4515ca1924416c53d15d11d060048a75098a131c26c85cd026220b4760846b1dad136ea8c81dd0aee15ec0e7857928ea059c26d8d7289b3173426284c70262546441684d528ea07742bb857b039e15e40b384d91ada136e0ac8ae115e614ec57a44d98aee15ec2bc850d1a4a341c57985471d1234a432494a68263546441681dd0af6073c2bc857d1da23b1426a947502ce35e40ac8ae115e6110c57540c189aa514a004c0092a31014e18182ce80a304340858e5a8013136c004813100b601ac2c88a75085216f401e83f30f4e1fa43d5872f0f421bf4081805109aa1d0402985090d0222a406084d91c16396c289c10b05c64b9a26cc0c1031e01ac261871b020e007c97382d527de144c1718e5d032a1362454c1dd039e05a4735808900221c6a029c4f100a51d06099812b05aa041c085871b1cb6382c31282cf05de0c5c73540538b2229d421485bd007a0fcc3d187010b0617a2028ca750b0615ec2bc84090a0e1414003805300a219fc33b86810256079c3a0878f8a9214fc683474183ba15ec0e7885f0b0a202c4068781029a0c5407989df144228c41ae81688e3715ec2bc86238c4612fa26dc59114ea10a42de803d07e61e8c380858309b613e42f444db82a60024098805b0b2229d421485bd007a0fcc3d086fd0b0615dc2bd85790afa100c26d8d2519da129468480890886003c020845d1b4638141458e7e89b710a42de803d07e61e8c380858309fe17a2098c59114ea10a42de803d07e61eac39784db0e3614e426585790c4615ec25f810707d24a840ac8d531a960b8c09881971ab51c6e26d871b098605646bc471b89b6073c0ee816714ea0ff421f8591085216f401e83f30f461c042bb857b02b235cc26a8ced07fa160c37394190bd1136e0e781dd02ce29d41fe843f0b2210a42de803d07e61eac39787a1001215dc2bd86e70af215f456a8ad715a62b64454871b0f1e136c083810d0216396ca0586250d1a19449d944db88020f7409594e70df6079c0ba844b0ada136c26a8d3d0e8214523c7c1cf03ba059c2bb8ad90af22b5c2bd8ad5007a0fcc3d5872f0c66188c25f81071c991c6e2bd85790a7214fc265812b0c46041c25f45919bf2164475246198076492c1114591851a39da289cd8b032a384226ccd931cae3502047c041011d030618186e303ae189418b82cf059a006473e408f80b61e3a004ca7503ba15dc2bd81cf0dce10a4004808f1c62546426c8d4f02ce056456c8ad509aa502c71b84c50d0d023ea8c85130b7a002453a84291a760f742c185770af615b42be83f30f421eac3d387a30dfa1f4c397881b0fd2)) (q (ReplayFast.packedGroup 6 0x153c3d2c7fd0f494156b05819320a9583e7d48285213158367c48fb0a10f44bc8728247239d41568229055048e421ab05cfcb1f66091c8095609ab7e5702af7c351160156deadb95dca28f57bc19b83511911429695b91c89e733ce48528253048a451ab03cac709e632e2b02cc79067a2b2aac2d585199d580e5d88bcb06762e6aaf9cbb117960d4c540538da71a2a342788a86a71b13fc9c655b7ab7256dcaf9911eac032ec442f8bc8abff2a0c5d98339173957f65eb8bb306762e72afdd5fd21c257ec79555fdabfa57ec1218f3cabfb3d84122912aabf7093c12490a8abf343847fb828122b156de14795b6abef0a2414890b0abe70a24af255b9abe656e2adbc2452b6d57d65d9885f17a957ce144828f1e315776aee9149222e09147c655ddabba3cac1238f3cabbb094caee55f197620eac58655ef999e0cfc63c55ed97762e8419d8bf2abd73bec2128f009f870a2c13f8fc29de309fc7784f89a1ca11a48744f399e723c9c1238f88abd33ef41228fd0abcf579c77682851e31579e77782812b993bbe77782471e0157967de824d1f514296889824d21495766aec8370abc72f442798a82abc32a0c5eb83531765577e884824d21455776854824d222d576e18595d9862e0c22aebc4c70d953ceeaeb8f331e523c5c1258f1c9e673ccc12882431e753cce7998f5eabaf575c12a8249049e429aaebd5d52136093486f55d584a6091489455d38b8616f488b55d18b7e17142e592069e67091c799407d849a01f2ae7d0fb213e093479055cd9e8a091c79755cb8c2a18faae4d5c91ede3c7c1238f34ab935724877824d213957261228253226d571e1a88ca8ab530e54ad454cf97962f242788bc497d3533c5f455c599520d3c56855c3804a085c97c818cab37566c66e55c197962f2427f8a80ab7f56f427d84fd151956f6545850117e556ee3258686a23f447c12682532131447e85c8245223d56e677882831dd956de1418fc2ab6b0a048b74f1b9e063c6c79555b3a1fa459c13f91d0ab6300f495f55af80763c3aad6c5c504453d067a082831e3956aead58b41073e322aad5c3ab07262ce2ad4c1731879569e8e0828f21bd5696802828f21dd568e8039161050243c2646c39f1919032e00980210195555613093b69287250caaa48a982ea14fc4545585998a13e45654943ab0a0d4c4a155a1884e407aacfc4ff0a0232c2acec15920d91a263258688aaa34be4aa892d6ab3713fc568559996aa565e27f8a6aab2b0f941f1843eab27047c26755218d2605d42a28516a53b548435e4b95a7d24a745ca5581a66215aaaaad58111751f1e1d487c72aa952ee25b94baab23151c2c254b7a96e38d2ac7ce35268b06f41bd527d8aba1b128fec18126c147ee0f8927ca02315345254851a02247ec428847708e647f2994d329258949f605d854926891f1e2a6927c846b1f1c23e405580aa08d2a5bd4b70efd56361cd839d1695562e3978826ab071bdcac1537f876a4dfaaabd557198156260f581e113d54c9637c9324a88f511c2c2546380aa518aac3c0410115304e2798c12982313fc27c8c10a933054ca4c558592860cec45155838dde3342ac0c9890672253aabfc39b191555f637b83ceaaf714fc65d557988d24222867d04d05ce433aabbc625059d41a61729068aaeb006420f42c38b8a0b0aab9c56b098214daab8d571085e10d47b25571a39e10c47b7552f9c6e5022a06d52f15c95026a04940caa7f5524a9f556f87220e9c1d48b3eaab71894aad556da7b20acc647499b933655aeab5956d09e226524cdc99b139555b627d956a96d713bc5b5499b938213bc4cd556b937e13d44cc556989f6559e2788cacaacb15342a28d0eaac7028c05081deaac3003400780e6aabf0acc9ec4be997e613bc5f4555d815a077aa94c00d2a51556eaa384cea7c70fa49f15427801e09e29a6c0bf269948aea13922b2881556600b841aa6ff1a4c2a2817526fd555e2a28cba9287229c1a0894290ef21dc1a08868aaab07941d383cea6ff067c9bf92c4aaa70d1450c414b864e0c940a5823caaa3061c13c524583a24912aa7c4e52a9b131421f474584221d12aa5c633099d52eeaa485b4a4c3478493091d0a83b52eca0e554987d20f942725547842e0fa431785b4aa8b107c032832aaa871a640bb8516aa83440421390faaa7f052427544b7896e4ae2a9ec4b709c954ee25b924eaa73039c0ef553783ce27aa992c1f3074e4c92a99c145266154c60548278aa5f336c2808d14aa5739749e8d3d11cd9549e34981750d7654869bf819eaa3f15849b65507803e0064073550585924952a7fc14f065536ae6c68dab085a3c2aa10c54b27d20ed4a10510583da07a45024d8d9b1a4414a7d9118a71b13cc5f44f0b9e164e32a7dc2e705f64332a1ed36f287953de0e38532a9cf0b2496b54db83a20caaa62c1371c694c962a49324a9831be499254bb903a20f2882cd8d209536ae6d59104a9671e0418a54a790724e6c9f3549f886610b487a5495807e496aa44c4fd09fe32caa41c3f728db195c2e7527da4fa1e528bad2431fdf45d47fb8feb08ce3fba7c0cf8d1f0211bc78054638bb2102aa2fc46707e9515e0a78328a8a300fc111544f9f1a481c213920ca88f1c8c076543d8bb252eaa18d217206a11a4903541983ca0ebc41c528f8fe21e5278ac1752782) (q (ReplayFast.packedGroup 6 0x117c75c850b08fe0bfab76c28f218d0bfe86690c521920bfc21485d309aa5b96b7287d49c73432c71c90c6add700d40ac828f218a432402684d528ba04343db96e98e5e1c6409580bb00f55b9e21b918684d709ac3a756e58f5e100ab71c2e505ee0bec82f506ba0d60b8c17a917ea0d7420c16e906aacab199cb2a563583de0eac05c9634adc30ed431b86c0ab1b05cc1d181a09e2b151478a556f898e06baa32d4652ade563459b53bf8af64efab6fc54726555b769dc82d2adb702fc61e56d989a238e426741bb854608f207ac4e3083d03be07781bb01e95b5e0e8838aadab1bcc0ba8545187931762c28c5d0a311b5636a837aada71a843654295817e182c14a5095847608e42d2909485fb0e7417e56d1830215840d7555d84ea02a4aae56cf84c242c2b66c35124f55b2e1af96c98cce1a32b63d6c714320d545c556c786920d345eb56c592ea25cc01448af915e22b401441fd822a07f2b61cfbf04fe3f828c1c2911f5d422e830918305c6422ab60c5c30b7a171c9104a6f888629bab5ec59b083958f610a963cab1f493c916558b9c6e4ef4a2b4fd998c606aa37fcfd922ce43f4140901484671bfc1195027848e409aa5bc5d50bd94d16246845e9c2307ac0f789e29a9f050c1e286ed26ee0cac1ac83831a9d0de61bc8e109dbf385c742c4d528b91de605292568c7b172431e95ca86f33a141468ede85ff40fc868924d21910bf619a82b30d2a1bbc31b958f0ef2213417e86b905fe1e2c141837885ff18dc34a86ef05660cd4ac7884d0d721aec29c865d10761a0c2dc877905fe0bf401d9345296e20e438e82d5061a19d43c08311298a38d412385d5038204d409d958b2d7a315c1b68a7f2d7f08040b4558b8a9613ec095958b0bd95af65458bbb03fe059c156806b01e62812a5bc335056652daac7c77d0f0e563ab5dc0d30e7d5ae633284e48c8b193432285b4ad6f3bcc78282e51dd906160c48184ad130104b4456b5828a4aaab59d6a30d711e963d28550ad6312d429853c1a7821aea9cdc6bb273655f2b57cb5515b2049c62456ad86be2882b55c6a30b6a115c29a56a986ae4ab2b53c18b0d560e2ab52c36925995a8e42c879d07a14e7625a84cc830b0614014466986ce05aa22cc4b50cd2500c27386e10cda07440a485b508b214da1e7d39d079d5a860e98536a70f062c9c346a38d461a9c2da569f896a343ab4ed4a108095a362e3968cad370a7c9de4601889e06543de87ff0aa1115625a8d00813f15d42b8809f0c021152b4cc5750ae215cc2b78d25081a347a3fdc44d0ff6153ab4bc0a724ad208e3f48822ad2b0a3473a5693814e031ab48c2fb0ee9113e2ba8571089d5a3e99783f2ad1b0fcc997968b8c2a15c42b984ac8a9f15c42b7854ead13029c01456878ae215cc30a968707e9153e358854ead0f4cbc25656858ae615bc0ac85052cf25a0e3e987e2ad035284b3c567f8fd21eca226c5750ae217e4226547d8aea15cca3e567d8fd21412227c09b089d59ee0ca8550acf315c42b9810d095d59de22787fb8f5a1feab3ac6fd28b90b16026840483fb18741624081810207f2b39c5f908a5588606d9620a98307cca605671878a199c376548581625212b34c0672ce555060098021018d4186b3482fb05ca4182a4fd671293e5502b39c5df083559c67948f21084a3c8ab37c07900ee275ab36c66d09d559ae1f484b901c559a682282e72185599e9dc82ccaccb2c340398a6a8c4f18ac31386ecacc707840f189dcacc32b4451c80731781187e310861f0dd9597e0f183b701720682b2ec3ad07a14dae0f7936aa66b036c99a565b8c1e089c42456598cc619842da535983de4d62b2bc14304020d840b4565586c24ddab29c6650d0d59460f7807326b34d64079564f856a0c4ab26c6e12625592e10283692c9305140b45647887658c27d6cf9305ce3eb2321c6430d0d591633284eaac87105cb20c5db0dd958fe95b81acac7b084c153462389a2188c265563b83de0f42b10c60f2776588414e5249a6b203c2094c03b04464924094537183de4dc40755639ac6e30c41d68c4cac6f0e941d98cb4ac6b4dc407a56339bea059ab18c05d011958be301845aac5b0d8c51054b7837206dca5b53458f2e1e4c3c08787268a0c4ab15c6492c5315a436653f1829e38dc92793bd27e1589e32a86ccac4b050c1b95623a76e4eecb10c7cf0edd4a4e94993f8ac3f002470b41338b960434a2c412d8266000c0965603869e0cdc55955d397ea151458a5467805e519a359c5c10d6556262e595d2ab071bd4ac1553d83d25622a62c341298919a6334953cabfb080442d538b8c1e4e2a71fc0331c7d1dd60188774aa3f1a7ca8f44b78cd212daa2bc67128ad4ef62ef93bca8d70cbca3552f58ae24bd29e9c57527a51f6e08687daabef19541854c7fabfa57dc63f8cbeabef0cdc1a88c8098ff0cfc63a4c73ac0631fc19f835118e5533e5f494ce98ff31fc19b8cb2abc35784b0f95f7197d587e1a88355158d587614790aeac3744b412390e2aa07540c68855f7869e2b9aad1cfab2b4542ce290818c9fb33f64147828921653f667ec82831f653eae7d595f6ab6b445cada90349f570a44143828d1f5557deafb8fb105063f5aafbc28f2bed586689c90f1048e47bab0bc0ad06fe046c0c6561582c2077ab09cbf317ce13e45455611a4b6) (ReplayFast.packedGroup 6 0x25c2814c0bb01e121ee4c4898710f607c423d891107ce0fa405e93ab2dca1c7413087c912aa39b4b764989931225d42b1898ca01b07c40784975a01a182c4ba500d92ea40a480689870a8e1bc42c288a703e225c4252887aa05340344c385470de240a41f183e910122074aa586b6addf07c49f9d3f30b09403680688cf0aca403499e88cea0530f9c1f486952ddd40368069029093e261c0f386f112ea153423d891107ce0fa44bc8585100e20243e4928d103a39b49dd897f270e2554ac6846f2de140a6806898703ce1bc44ba854d031e1abc01183e3002a0f9c1f4887b018a21442c2856b10124e1c946902912a9403624d897912ea063c01183e3002a0f9c253887b018a02ec428900d0886155c4bf447b855611eab83d6e320d55be6b7c81aaa64f4c9c2c25705863e08fab81c4d522215c060ff835d07ad5bfe10c83b31e3d57a61f283e90ae615d445896f513655796af282532bd15bf60e383d6adf75a9443456f982fe0b4a23dc2a908f553a61f183e9099552a61b292ac9de33bdc7788eeca7bb0f9c1f494a892f70ec47d8447badd625e443d83e707d225d44bd898708f625549c3897f08864f7405e900d87c60f941f39019201a12842118970a7bb008c00a80c688f726244bd898710f625d42b1898d08f6078c2b288ce88f714e4b75897901aa11ec46780bb0e7240a223dc5392dd625e49ee897f088639743fa87c508f540a605d958c92f740a44bf898912f61bc42ae898c92f721ecb758979131214e40f894e912f61612a74c87b017a25d23e0c7c10f8a1f2440694e9091140a6b75897912ea110c43d802307c600541f380c7017a442c814828d1ffd26264ba8023002a031c1f183e710a125ee406814d2855229e1f484fb09fa13bc4c488a7219625ea9eec55b27b95bde1f283e92deb051427356f38cca5522b78c3a328815bbe4aa86932ddb4e1c4bf56eb87ca0f9cb3e56e983a207240d756e7a2da48fe8f6915d050643b28b6d16d247e44528b6c27f051a45b29eec18127b95b96a15938f276d59f60728492a61307d40d7414b8cce0c94984814aac5f07e40d7561386c2319a950c1f527f9442e950910aab1f420487882fb23e50b8617082f720d50b86ac7904f05c240faac7c2df05f24342ac4cb9314f613f45c4553b88d2477aa9cd5390a0213ec5545539989213fc54f54ffa5ee0ca2a75c2c906e54bde2ed867128f143de1ae92f6974f2e9c17e8bcc9f6f53ac7db803921ed53ae01b803f201941862ed866528f13d2e8308f4a97330d141998b98a95f558ca9c549b869a2e1aa19c6672865193e32785ce85831674160548185de381a9c6d5d12b1243f42dc90faa68b12e4267531da71a584a970cbd5150613fc5eb52418cca19c41b7519784f209d48cac6050715464e2ed8665083d4646825918f85be43328c6c3e5081e54ec2da518b89e228c28c4c3e5081e12dc2da5187997a13c465c512d8cf644b28c2d0df0cf6438a8a8c9fb067627e2703c5cb1c0d43fe9419254a197051433284e8a18f079c29f8584a15b0354a75508b867e305a7abc6452ca53d460a193fe9e9f4c740964f4d8ce253fa7a5d08b21fd3cfe0ae82da9c4b012c7124eb9ab1e4c0a71cd4af28b9389612494808a47180c29184608b331234b3440b18162181c13c4597acfa1eca055c0ab091e11721eec5232c5d026623a8099051e430a04cc099051e40fa107c4d50ba619ec107800708121bf440f85e8816b3ae424683fb001a003c6e1841a813311bc04c800f016a0f742cb83fb23123ae48c84597886e46221eec47708de026400780b507ba12ac2cb8421087a10dcb758f4a8b2f11bc04c800f016a0fecb768eb9051e43121eec3dd07f65bbc26091851d7246321eec3dd09825b9a1eec437230902d614780b4841f18542e985c109aa19ec25892e10fa902d605a85c1219613041ee809908de4324863810d0c2a135405884b1215a1c1c10785fb0b32174c86640b5a19613042638099232e02d47ab843d05ff005c0079252813311bc23b82ff013213048c786070512454204cc2ff0b4a11bc04c918d0b2e461421b8f3f2481165e04c8e2508560ff4b7591948133389417f859d0b4a11bc23b80990b2e0fec00680b51e9a106c246918f098e464a05ac159021a0f8401a804d085602d22cbc159021a0f8401a8421086e3d3402680b589aa38e42cb859308121edc3978719001604ac05a807a9e9b461c263918a8133389408682ff006a11bc30a828f1e9a026271cc159021a00d402684d509625ba43ee4099a18e431430390ad041e026471c4f4d8b3a169421b83fb218e3cfe006848d083538e61f0804d09aa002c3ee84b09c4b11dc17f859d1c72130426385f508de51d47a78f4d1eae0f84086949b0c0e170430a92411e7e3d2c1078f5309aa174c7124e39a8ea3d4217fc2ff08ee11bc71c50cb88ee0a3c86542ff85fe11bc23b810d268a463c230845f28ea142c23f848d1ea2461cb4ec04d08561354b4e5345821a0bfc23784c72de210849a29475086e3d5c7a68f531e96185422f85d309aa11fcb7284b0ade3131c17f83fb29364d16b78846f051e431c9a290c4ade30434237804d051e431c230845f09aa10ac285847f2d3b5a7425742ff88de11dc17f8e39851e38e2b77d18f1d72461a71cce3921910bfe1fb85cd08de12ac14790c708c2))))) (q (q (q (ReplayFast.packedGroup 6 0x26c429c85630aae24a444889bb1392078c0ba80da8bff114c1d185ff0a3202fc25945198a32253c23487ca8bff13c44d544998d2616c42d092d9093218cc32c86bb05aa215c0978791021a145a1d1c453036e16c42d085ad0b522554ab589bf09fe1bd445989a3137e063c29c83e707d231ec4e1856b270e25741d18e4d0d2a17fa63dc999110e021caca49998aba26f40ba853907c60f9c8fd80bb18f64b6432a893705ea442a4aac9550ac6270a4aac955076e21664d180bb07c60f947fe8ffb0942108c4ca4453836e0f9c22988591382158c2ab89a3138626f44a6849b1366110c7ff80bb12ab129c443494d876a0ebc49b94a910f5245e61e82f520c5216642c8453031e06dc2b1891710f64ab41db85b1004e2744b52836506be22fc49f82cf20c9245e1d78917136213dc4cf84b3094602ec448485988a606dc013801d0046005428c894f0f9611a42b18557135e26c44d292d90c6619444998499024e22bcb52820110f6584c4a38639865e216224cc3e507d241dc26a907a88a706dc29c83e707d2126422989bf137a4e1c2ae895d13861a5472686f1074617fe3c3884d25b218cc35d445389322534229894f0967008c2d683e9096613547dc83ab04fe11ec13c8fdc8967008c2d683e51f6a09fc1d589551fb5114e25984528b1b47e426a91f48967064c1f284b309aa0a2c82344b383260fa4145904888a713bc0f3853907ca0fa428c809b0f9600e423483ef0f421e9c3d687d31036114cb39858d0b2a17fc259932b0c7247a44d78649136112ce26a84b3021a41da3e5c3e307ca0fa43e5494d87c60f941f383e9138a4e1c2ae89651356273c1d18519129e11a43e5d1cb09aa471a24cc1b70ae205d43e5894d139626fc4db84992d4a21ec1d5894f093e222c05d89aa89335bac49083bf117204e427b81e11332126444580d30e1a26ac38e9028929b1f2c0ba81b70a7225344dac3ab2725253e1f283e91ffa1354800494d83ce11ec43d896109e613bc4da899b117624944dc849903fe0efc4a680d307ae0cb41ae908d129d26d6b5288b1092e22aa4b0c87b0b6216842d685a9138226ccb5288b309fa125c4ca494dadf622324a1c2ad110d245e1d783a713a222fc49f87f18ca20d9c18547cb82ea142c0c781b70a7215ac24289cb137e26ac3e5847b10f62484b5288b903c2036a3e5c443075614661f283e707d2475426a91da890b05d41f183e903ce250c3e584850eda26ba242c1e702ea121443d85192d4a036c4e044858886079c0ba86f90b0a201c3f787f10f9212123f8c3e307d2245a28cc47b10f65a9449244858a32145436b84d509091f2e2d88027003a168401185ad0b52005445988af0886036c44d847b0df2161462e88070dae1f243f7848509aa145206dc443077e39b430780db0f964f4c3f884d70a29250e1f183e909e6245e4e0876d8c92133a0dbc53907ca0f9c1f484ed2a92139cb7996f70cb61b8409a81d10392076429b84931286228c18987850efa1e4c3b688bb138e26e40db88e703c205d473e892508f650644e88563135e272c22192fa836f5bcc1f283e909ce07641f39549092626e40e886e10a6e271cb7b88bb0cb604d445183130efa1e4c3c287cf0f22203c29c81ed1396158c4e889af1cda1a4c22189250a3211ec0db86f307a507b60f68569285a27423b6c3e507d213b4b7996f709ce07244a181d10eda13fc48b81ab1129245eb7b84ff07ca0fa427381d907ce552424988b103a21b8429b88b70cb604d445183130efa1e4c3c281e702ea39f448e889a8edb1db4aa4865b07ca0fa427696f32dee139c0e48943026a228c189877d0f261e140ec83e7092607443708537117227144db81ab11c607840ba891d1cfa24823b6d6f70ac61db42b288950a021e0e25088d08eff159446c476daa920f941f484e70392196c27696f32dee250c09a88a306261df43c9878503a20f9c370853703b21db41f283e70926009c00e8023002a22bc4d289a103c205d448e8e7d12291db6aa483e507d2139c0e4865b09da5bccb7b8943026a228c189877d0f261e0c3b6877f0f121e143e7879103b20f9c24981d10dc214dc29c8917116e22fc4a288b0922f0f941f3849307d214dc28081e1123a245c4a68e4d267e26d49ab8960a67f39b42508990929b26ec73689c8923b392c23d49179252245c48e894588864aa2451c3e507d25bdcb7984ed1146253c28084ff128a12844a64943865a250a97dc80f0f224cfa972c3e707d24bec0cf895d270e26f2864c6f30799067e0f28175033d237e2b288de90b314e4a6990c510a621643c0879d27b250644df856511b9431634986f30d75419647589c3024e30f2831c3e507d2432426a90c4987b0f941f4906509aa418a4c6c6670d1526261278e06930f02e461e497f83ae1bb24bcc5cb28a125d60bf838692e3040c9724129821a04a24a1c3d71285255623d8278864b0b2419283230dc25b5a2ecc6e10d1501562ec80549223008c00a9262914f1b84363487b9312261c453887a919f14eca95487b90f6009c00e8023002a25c424c96c512ea2634467897f0aba4f72467c98912f2261c4ba898d08f6244429d84431cda54ac3e587c912aa1fc4403933f119e4f3c12f9622a67f20c436790c6931321ec4ba933f131921ee00e8015004e008cb628989130e21ec4bc8497114e) (ReplayFast.packedGroup 6 0x720f6c3e307ca0fa480d8423201d06de24d89908047155c06b802311be110c06c83e307ca0f9c1d183ff004f47d423a849880470f8c1f280bb01b2110c4cb83ff003b402c2339020802b0f941f3849b094e12842b28557002a007427b8895116e22c443483ff088602ec80c401d894200542ab84a70936265c1d1899110fe110c05d80d8802b009c00e8023002a263c27b88ae81b30f941f383e92032135481240d7836e5bccb7b80d703da1dfc013801d0046005406c88ae83db0f94aa483e707d2139c0e886e10a6e063c0f6856b2dee009c00e8023002a22bcb7989af0a0212844c741ed8ac65bdc013801d0046005445796f301b326ac27f89ae81af0f940db954907ce0fa427381d909260744370853711460ef409a96f72de613b406d853903da03642538211116e22c443481e301ad08460db83e507d2139c06c84a1094e036c0f688a3077a04d4b7b96f309da14e40f0821101ae0f941f484e703a20f9caa486e10a6e5bcc4e38501132d035e1f183e708863edc06b421187ca0f9c1f484e703b2124cb7989910a0226e206bc1750ae20f6406b87f50ff21f343ce873327760354438888d10ee247206cc0db036e07b41f2954907ce0fa427381d909260744370853711460ef409a96f72de614e41ec83e3058e078406c89cb138e26e42218fb701ae1fd43f787cd100e4eec2c289250df211ea06cc13507c60f9c27f89c5136e110c7db81750ae207841de83d901ae1fd43fc87cd0e664eec06a89210556222a06bc175042220c428a86d7022a514c9e987dd01ae036400542c784220f641f183e7117222ec45b88b12bd21bd40f381750886431c7db88070fde1c3428a80d701b20454163945283db12141f2954907ce0fa427381d909260744370853711460ef432d96f72de614e40f688b9112a22ec45b88b12bd21bd42b48443117e1a4c9ef879b1032183c44d847b03e60cec1e941ed87ca0fa427382b103da13fc4718519839207440d541ed87ca55241f383e909ce076424981d10dc214dcb7985391396239c4e389b903da201c3f78e5d071625a2242d6f72de612841d184850a02159444a44858aca239a1d1c56511a106de1d189c1036e270c2b184850dea26fa0dbc51910f60e8c4e081b711ba036c15885b10b4216b42d489a30f0617fc459850109fe265425089be8f071abc4e085b10b420f8c1f389370cb20ed431b922523a618e623491e28bff0d8c1824519934606dc46e83a313821bdc24289c3075e036c29c8519137a155c9c989be8a331bdc158851928320cb41a38305126d14660ba83af03ca0f8c1f3879b0f2a1cec40e81a127ce12ce1478f88890b0e8c4e081b711ba16c42d085ad0b52158c4df899b134613fc63d88b2874706dc46e80db0a720f941f38675074621ec25989c30ac615744df89bd1346121437c89b31332221c06f849289670ac42d885a10b5a16a41d78891126e12cc4a492ff1166049ca008c2125c912ce37983af07ce0fa4159832f12ba50649c3879b0f2a26f439d881d0d26067c17386ba874719d40db88dd0b6216842d685a907925a9423d88b312320e8c4e185190966071c1eb836506be24dc47e930112920ed4093822720a5146646e86f1137e250c4a68858896706dc46e867507920e8c4e1847b1232036c1588539004616b413c83b7070e3eac915895c874714e42b1855d137e26f42428960836f036c1588539004616b42b485650abe270c4df89bd0d2606dc4488937074611ec43d96ad12920acc4ae817f04f20e1a1d1c3a9272506de4e189bf0de216c42d085ad0b52146206dc5390b6216842d685a9036e036c1d188dd0ad2270c2b2855f137e26f43788693096614664e0899b09fe22cc0fa81ab25b2074495b817f0c6619640b4808712ba0cb41b1888710f607c41cb939a896715a41f183e9099e15944df89c30b6216842d683e30b520f9425988b309fa26544b8843e896718cc44889370abe26f40fa96a52c2621ec4a483a90c710e8e06d84b3074623642b489b08747036c22984b30bfe14643c188e3074613c4473478381b6114c25985ff0a321abc0a987cb25b226bc32888c7126517fe013801d004600544d584f3115d146629c851911c613c447396a5272621ea28cc53903ea157c4d589a525b206ac37886930c6605fc35d895b24ee2132259c0db08a6146425985ff0f9622ac27985b10b42227c45d89d103ea4b640d5865903a205fc0b4878312d1227e2ff80db08a614642598891118e227c49f81f52d4a06ac43d817f072e24ba463c8910b62009c48b82cf2d5a21ec1d488bf03ea584a455c9cb139e22441d9893a9123194496c47cb8b62168433a84f909e222e44e781f503564b640e8817f0cb205a44b2878386c60e5c43d45ff81b6114c28c856909670f8c1f488e309e213cc473889507461db4475449987ca0f9c1f4849888a715942b18453112a13dc3c14499a4261354905445391d6236428c83a311ce13d43c143a387c60fa4b52887b0752231c32884ce81b7114c1d184f909ea17fc06d88ab0ac612644cf83b5075e24c443d84a386c64ab206dc0db0933114c1d1894f0f9600e428c84f507de1eac39785ff09f219d429c85630aae26c44d286ef02ea126206dc5ff0746036c2598193017e158c49989b1075e4b6461e887b06064ab206dc3a7076a11ec25184950ac6)) (q (ReplayFast.packedGroup 6 0x16b444588f68b5b16b43918867042a01dc46395a290cf004c00d808d10da21f443385ff118622fa391c26901ba16b4009801b011a008439180c31131237646580b910f11c8e10b821512ea004c00d808d11b2255c43c809503e248bc39186f1285a161429c895f09fa060498488a491b3025410a83a104c23d0a2d6c013003602342d648af911e008410a801311b909a64578269094216b62d688d891bb030c47480b91de12366aa08898915f236445742698036004c13448d9812a008410982150026231c46c80c3076e0ecc1f288c5044e5aa446448d9918e085c00d8215002625d4aa088b72c5a02241d088d190f222940398898918f085c10a83b7074223cc4ba88c09187085c10a8873073a0ed4446c87912ea21aa443c217042a221a06ec9cd01ba085c10a83b70742258c4ba88e081bb240401082150026084404a8217042608544ba896304c2447485882270432252c43f8938812b025444680dd2c7922fe10995c89113084c10a88888bff085c2ff488d812a0aa444648a9842e0d9445448bb912613fc47248899112579c142911e917322e41cc83b1119522e6496839f118922de45b892d074224f245bc3b3073225aa446c095115e084c10a82a7111a5504459c1d3039606aa458c1452c8922be10a95412b4522ae324868e9153194418348a381aa4d6244fd12b2382091c870488d911a226c466839f12a5226e1c983ab1195226610a8484912b0354441486780ee01e4433489193160e844a9488d842e08541c381d32c79222e10982152b6d22261098885abca3bbc776486f9f8e3ebc1228ef490cb03549e246bb869e59422b3c2130ace3f242f2c2472009159e109821505020c8e88e82bf848e457a04ac095042a568caa08095042a0404ad14095812a243c1c983ad121a2214493426989420232133c2e7111504962a49392812b23b435d88990ace006c0098095055a049443740958d76159c00d8213042a004c04a911d048a3d0c1568088812b086c10e8865012a24342b38323121609a413385e5048e222415f82bd1ce5222610b917a8bcb1aec44c85670036084c00982ad10de02240398f3486470c8c1ab890911da086419183571212159c15685e48647085c10983230dab07241eb46bb842e084c35d90f712151aee9668567012a243410b8363121223b415982192181159e04a890d0d7602544868567073e230a2b3c2ad1112249c36a836311320d9449184ff123e159caa081b2911302541d0890c910f3d141bb8f528dab085c36a830512111b5604a890d0736288446146bb873224220afc1e900e6057a2f2c8ed10de025448682170036004c86082b312160d7444c8125811201cc78f41238daa0c4a04ac217110e509410b821512ea230c4438387038e0e241eb83631132084c0e886e10656242c442892706ca248c476832d071e246c43283b7026e078432e86ef077a1a4c2a281750ae21aeca9393c110a6215c426812502461e0441f8791038a205ca6294170d064aa499680950bfa18742f28e72910f085c10a8975118616cc2d1890925f20e1c49381c7076a0f5c443888b0cb222241b481271131222e10b906b21e5222610b821512ea4be41c381c707120f5c493888704260744370832b1216230c48483b5071e246c2a2890910ca085c010821320fa420c82f904320a6148c26382b7056a244c83c9075088e1124476803f0b9639ca443c8c312120ed410b863712460da444c81272dc6410a1c7c18b071d221610b821525f1220e37b93588d9f05140ff836902d11b06343868f0cce0daa35fc6c10d9e1afa43fc357144121ee37096fd071521de370868690e30e2c1c388698c0a548a42cd2f726ed1f8601e87e09033198c2f047f5807a04343f0d2b307e51f36624885f18611f2e021808c8f071bcca6883cc8eff1be49ac476d818a0104a1d473387522d922d8c54b10bd16b6483888f00ee26722d4c1e703ca078c519438f842e0854355838e81bf039406f45a181ca0da406fc0df055d16362e383f28a2b3d047b044ed8cce0d843464499817a03c2242d5b91e3511ee3fb938f1091114e333832887df05d42a183ab2db50fa690d902b23fe11bc80b43e79a0e47848e8846523d90f967e1960e87c7049c45443d98fa6514a1d1c8332b950b1e1a483551431084606195a283db0d745104015802a53a20dbc3af2da900564888014833f07d40d580db83a205a206cd2c309aa045430e96830961035e2848027a9aa0fba00ec6f326b1005600a801d01ad008e1ff938a802b005406b83e307d226ac27884ef135e263c3b689ab0a720f8c1f289b10de210fc24b84a500d6268444180d503e24c9a00ac4a1002900761f183e507d2007406c81b708de07b4807401d87ca0fa4013849908d240bc26a9020802b035c00a80db003a158c158898f09ea14e42b2855711b226bc4d289b125fe251c01184a71105008e011849b1341008e0f1865f027a0ef434981750ae603541ff92f50e661c343cd88570fc21f4439a84dd2716122c08a861d122a1b4423d83af283243140cf926d034200d4a35401d81ae007401141ed89aa402a0dbc3e307ca0f9c1f4858c81b311d423380d8804f0f8c1f283e9240213548fb402387c60f941f3849b094e21fc44283ff0aae2224221802701b1007606b84530046035c1f183e5017603640db81ed09aa) (q (ReplayFast.packedGroup 6 0x3fd2191c1d512fd06462cf8190862b0eb486442bf8a82251215bc69f24f909a609d964e828303549b540eb81d63cca07ac5db01e902060a0808084c707cc70842318cc2190a05ac4370169038e00a8297012a038a027c571009d088637987c6842307c4a2341918b4e556a092c6f1284103ae12795d481bb170c3064013842a004c15b40c3a30202647f340138026040407580130186085c10a80dd25f200842d784a7093e0ab422f951f11e602541c98973130625dc467897c81d7004c0818888803707bc38e814d0ed61e6442486d107a5004e13480eb0186025400d8213042a004c092886d04c20e64439962d10fe022443a822721321c8c118412581ba030c0fc96d101d602541df80d3024a23fc13083990ae205dc477962d10fe22a444b88f1120a07a409b81c50ede4edc28088fb092e23da092c0c3144203ac04a8213042a06440928399042258b4131892a84230e6404a82610036084c10a80130112084443f88a100e63cbc78c8247110d084610b821306de286444e8f4d09f224d20c8c0c301d6006c00996a511525ab40448191073224aa0c8c09504c20e64110889c81d7085c10a80dd25f203ac452826901ba085c10a92f9012a084c13188f312820496113954107c903ae10b821501ba4be400d801302a65504479808911a1032e33293128187085c10a80dd25f2030c465809501d65b3c07580c30196159c46040eb842e085406e92f91172030c0758125055a2332092c217042a037497c889a81d7085c10a80dd25f2030c075889b119903ae061886b042e085406e92f91196049404a821307824ab410296a9264606444648893057e2302061c12501ba032c0618217042a4be404a82131f5603ac10888b911360f944a982272d522502108c2152b4503ae04a821504c20e7c8b040c38186085c10a80dd25f2025447a88f31136098419140c3855a03ac10b821501ba4be404a80210026030c43c419181ba04942bb8095052e006c01082150026023404492e9092a05842ac80e72b86077a075c0eb01d2085401080130421030e0618261071d03ae1cf8217042a037497c80eb1136254a075c0dd042e085497c88b9024a4ab419681e3012a034c0748217042a037497c83bf0036084c00996a911524c8c044839f128223cc4b388a50cba089c0398137062a35343c28725038a064407542bf844e01cc11083771e61088604a8213042a089c0398f2e8413199c9894125824a085c10a80dd25f20254010801304c2258c10482bf0506084410b821501ba4be411042bf8412025413080210026379c10b821501ba4be44658fb1017e2562104c217042a037497c809504c2232c1d588b912a64c8c45488a509fe259a092c217042a037497c82091196258c15f8953113604944ac42bf842e085406e92f90042004c15680c311ba3eac7f0420984120e7c10a82bf0647032c47c80bf1fad0afe10a90b104260c8a104c2bf11c2085c10a80dd25f2025415688cd11364fe43c9876b276e082215fc217042a037497c80210026030c15f838f119a238443585a311724c8c45488ba8b4708547eb80bd11a90e3e10a839f1fae02e405f8880857f004c01080c3042e085406e92f91136568a06ec0dd042a0adead181012a81082624f88da81bb082406e8217042a0eb41db889112ea2332104c0dd042e08544c5820907260eac44c896a8413025410a8907056e089c4a8820912d6098415f90b0856f084c10a909d223a0a0c89c42b58f360f2a134c095052e0aba133c1810abe4d82132c5e51f6108be250856a8443025410982152b4644e4878916101f609847b8824511e5037615680dc8413085c109821507120e1c37094da81bb08242d982170036168c01082150026088406e88bf01125a942ff82630cb208bc43e8975042108be04a8217042a0984117905b229e099c49e4263842e084c87b422f812a006c10982150026098446c911d216202241218227043217fc8a9835d1255037613480dd042e006c109801310da241c0f886f104c623cc46c822f011243dc478426390da085c010821500260e3c4ba88ff018623047d580b91e2908be04a821700360854009826111b2453c04482b30bfe23ba110c209012a006c0098221116e17fc044822f10fe08c41318227118e241a131c95107422502118c213042a3c5c13f8f2e845f008410a8013018622bc77883a111b9088604a82170042084c10a801312ea0e241c380c30dc207441f2832b0442241c11389508443025446383b7044e2322104c217042a08244478221076e0e844464221911621b2104c26901ba219c48388c70412225c11088a9045d08864338907118e082444b826901ba1bc40f885ad0842025410b8213042a23bc1178675046223cc130911d229e42c48af82b30442396c3a985f28463231c10b8021042a004c1c7897507120e1c47f80c311821a440b885451f56049c94e422f89fe2412104c90710c602542d982170b460824109821503fe5a942ff83d7120a23bc32c835d0c6e23c4879917f2276458c11782310062088415a82b704ca098c3844867842e0854039888b10ce22f42ff893d116e0ec444cc97511d1222e03588be90fb0254109892d12820864113909c90cf0edc1d983a110ce23142ff889290cf085c10a8975116e58b445247238426085413f911e8b5b5504009801b011a) (ReplayFast.packedGroup 6 0x6b41bc85cb263639ac26194e11ce20b9c729491380620914a1b44d98226385cb0f84d90ee90b9e2e382e6921f044c6b092bf1b0523ee2bd85791aa6531c6b946978d2e385a2b6c0310ada508a34bc421085e23ea2b6d29f0cf1136693286788227044c26c82f52a311366089856d1d160a3c1418d970ef2391a089c1130ada587c26c8e0b1c2e06b41bc84c71bf210bc2de9519007a0fcc3d086fd09b6244a2b6c56d1ab6352c17a8d448adb385c21a81132c3e093430d81ad06f2131ca8c87770e321eac1ed8df905ea39da089c1131c463a3c1468ee88227044c2b646798062012c122807e8adb37cc17d8dc882270bdc17c8db8821f34e430a81ad0ada359c487804d258612c4202850500f619e4087811301aa07c434b44d9835a0de425584c309b1245600f827a922738ac6ff490988522422488c9e313be13c44f2490f9c1613546b342e785ce4c3a486c90d007a00cc6a2490d9b9a00bc6b0490b9c1635d46dc490989aa136ca509452920b2b5c56c853d15b9237e2e582ef11bd2406480834906862b12480ca81068a2ec247fccfb0e362b7247ec583291d23ee214857b0afa3a5421a94bd1ac123e629e8b1291ef00f47a744db89aa499a26cc5790af61364a6384db1bad23d627d84f119e122de30a8617116e382a479c57b0af23964a638ec091bf52549c88978916f53846f648878216398238dc4f309fa33c2364c9790b964e44a4a450d82b2056c6ab444b844a54941268d4a880f0894b2a41ad8d9215dc20381ad18aa14e437194dd0a72073c0eb81af110d06b62bc857b035a531c2bb850c835b13642bb84070d9215e468789a9134e15f4681857b1a1214e40e781d7116e23cca7a871b098a06b408380191c3e237c2bd857d1c3a37e46dc8e05007a0fd422587a10df610046ff84a5083123ce2bb85790a1b101c3648d0f0a1a23d447994f11c9e37a470e48f3aa2a0a3c479450d8aee15e420386c91a1e15f494b951511e60a3473f850d1d0123d66d98d8b1b4e0a0c2868d90916f22dc44348f39c0a143470548f1aaf62d0a364c6c9080e15dc2bd85791ca223c4a6c84f3105923c6373931291df293c29e8a48916f14e4a6f46c9916e1b22476c0fb11cf010470c808c916f14e40eb88b726c1239665d853d198122de29c81dd0aee15ec0e785790afa059c07e8e1f116e12a2470cbd90a7a2f4a3a0c01701191b263a088870a721b8c3644741880e1b9c2bc86eb0a7e1d0427893131a2120b64168ae28d931b2420388e1110e19242788b6291bf08645ea4887880e15dc2bc878f1a2e343c2a28b608f1f1bac5b2853d16bd1bae29f854b1a25136e76c82fb1c15136626c8de11b720b946e044d989b239841718e22880f15dc2bc857d09b6116c2038e170f1e3b2c08088e50b7212a42108437087a3ab46b686eb04a63812375c04d1c2e160c2f688250e2e1ddca8c461b8096013453a4407880e15f42bc84db08b615dc30d878e880f385c232846b1d4a10f46c0840704a63872203c46b09b6119475284371d7a10f46c080131c2e160c21085390dd61b8c37384070bc2221c3628ee91c3a239c33d80311dae4ed4a7088de880f385c70e85830842101c30983f70b69101e1ef820b0b7e17b4203881e91d72fd431b8bf291d3003470c48d1809a2342473c5770af615e428684d51a52151c69248e38c2a185c74e94e11ca9136e37184db0c121e3c47188e51d96119475248e588e211ac74c48e3808a167492384a524951e3e3c78db308da3b2a3c7c47708d6368a26dc59d0b4a15e42be94f5252e117400b92a711c614e40e781d7035a1e3c6ef8ed71b663af426a819509b51e3e29c81d7039e06b40ee85770af611dc6cf8d871b4e51d426a81671a8223843c748e391c63a9423b8d9a91c711c42398db291c31d0426d487b86520cac1ac82d08dab151c42f43e59af20f92193c35710f61b5419348dfa19e0bec83448dda0720a048b84089801e005c056808902c6585246dc3c10c4d23669de8e368e0b1c1457784f115d51c16279870491a313540ac810d0a0a1f8c37e87d329492336a5a82d29197062c35594b5071602c4464c1b5270d231e14d86d72729231630581f12dbd230e05c93f49183589419548bf8a8e4e4a45ec72501e122ee144911a917307d406d9360916f10f431148af896a139a454d28d2cbd22960f180b9276e4e3c9d548a18846407a44ed3d1057d226e3918166913301946f2489781764a1a449c0b9270122468ef846b23d5223e06a81ef017a4e5c22180f10da24f0c38e488da6964aaa445c4610c061b2a444c1f5256a06aa443c2252c3e4b72440d0f305ce430243ec35918cd15860c08561261121e62af8181261121d6379860b075a529a439c4b526621574922486d80ba1f2a000c001000e04ba2f9c5570b1207249984055a6de01522f8c5f30b1617c23bbc02f0eed005600a8f568c8b0054322486b802a5a22433c0152d551a8e00a86a288b3005422c4185802a0612431c0151fb11f1e00a8c628ea70054b2c40cd802a0332391c0152465052600a81488053005401445b5802a16d2091c7970f261e043c381228c870864315d4c9143117fe7d68fc08bcb18ac28f84be8b6711bc23a913e8b5f199441045ada0de091c82045a38a7e33ba2b3d11f2b9a3c621f2c2411c26092c6f7438f8cca1a321bbcfc7048e)))) (q (q (ReplayFast.packedGroup 6 0x15e600486268aef002430f450d8012590a26cc0092675120e00496708897002475443d980124ee21bcc00927f90476004811c8423002497741df8012212a0eec00925b9075e0048ec4839f002493a41ad80121bb2089c00903bd021e0048627262101465b8878e809f16f41f94009810e00240eb84231c2e0144a8c81310f461c0402781ad06f203f49a381ce80a354640eb80870846002426a80511c2e044c09887a7103607741088e230cf6112a108c28b1d1e075c04381310f461c042de842311f9014670b81ad06f2130cb0f80511c1507760d683791b4e130ca708db5291a364a0e7c1d7007a16f42c18113035a0de42bb85790ad6063c2f484f91e9d021e0278e2b1c2e075c2178a751bfe01460eb8113048e381a004c1d708460144108800903ae108c1f5808729ea133c70b81cf03ad021e70b81d70846021c0e7d61f24ce1bf43d081312a31021e70b85770af61b9c3438ecd0cf634aa004c1d70846014410883eb0aee15ec04381cf1c2e077498e8e05048e00fca1180090f4e133c766881b2a3212aca4688f283bb15f42bc81cf08ba005c00794cb009d073e0a98e172a32075c2de85830846044c09892e729621e82043c6e70d1a075c21180510422044c2bd8921010e30dc1af8b8f183a073c1548bfc839f089cb104087865a06b442f4051822606b42bb857b0dce15f462d8d1b19c20144328868b065a0d9442f8cc280a315ec2be85771a36044c62d804f035a07740e78d1d00a21bd40438a5117b607c40b4858506c6204c661879d2d9908460eb84230aee15ec241821107b239440eb842309b2013c0ee85770af6073c2868d2b19da021c52b8169009e01ac2bb857b065a0d8c44a8cc48a1b075c21184d9009e01ac0ee857b039e335c0438a4702d20cb41b1877f19711366089857b18a10f660eb842309060844089857b12423142108c1d70af615e4234844319d60844693857b0af2044c4908c5e842315ec2bc85771a4a013c03581ad0dea13fc1088af3010e29520ebc1d70b2101462bb857b0afa014468d41d7809e15dc2be843d2a11043e62484f1188901462bd857d0e09013e0d6837903ae013c1ec8d60809f075c028804f1b050146087803f03ae014426c8113035a0de42618d7328461eac3978e671a890f6626381d709b20f646c144d98842014419681dd0aee15ec0e786e702da245a0ebc05103ae043c0ae850d09b237847198e1689b3014408794390c36385a0ebc1ad06f2130c028810f049e00c4089850d098e381c0898e9d03ae373438a872b1ccd075e7128f3f0b01043e6dc8d4b00a2057408781d71c2d043e6a5802f0a1a01440ae8113035a0de448e8e0b1cce1c9c39486fd0fa61c4c3f28e25021e131c711444b916e56c20ebc113035a0de46fc85bd08664c6c70584c329c2388c1738dec82cb16fc732405180a20594027cd4b0c66075c1ec8d61007e508c3d3881b0f421dcc3d58d371a8a133c25588fb0c2e0b9c487804f1d110f666a585c9022606b41bc84c11a8a35cc01d8615021a0f6425884d52a5a385c2c1867b08964ed21ecc113035a0de42bb85790fba1f4c397883324a253b4ae541d783ba15dc2bd81cf0dce10840b38687281105960d683791b06131c6b086971a96360c0898e071c2e112cb0f405182ca238c1ec84d912262464371857b03ae014457b81591bc219541818d2f1b920e2c1d08c9e80a3143426c89131232044c0d683790cf2221c7118db91bf2130c181815900a1221e371857703ae221c0ac84f31bc219541818d351b920e2c1d08ca2910f06b41bc86e303ae221c261865506062c14491838b07422b0233cc113035a0de426084c71db2388c6f0810d09aa00c40ac867887b314340b288e3022606b41bc83d909f2242c26084c71db2388c6f0810d09aa00c433cc12f29fa1ca438986789217059428688e309b2244c1ec84f9123213c408981ad06f2242c7118db91bf2130c181805180a24b9c2de8e16921706b41bc86e30aee075c44384c30caa0c0c581892307160e8455f43d989b2244c48c85770af60f6457a81590dc615dc2bd81d71bc219541818d2d1b920e2c1d08c9c87b3136448c8113035a0de42bb857b0af215f427f8af315d60f6426084c71db239447118de1021a110c018812f1d9a1c9c05a86fd1dbe3afa1ecc50d09b2244c48c8113035a0de448689251c46130c1818e0b121637b41ec8726924b06b41bc86e30af6075c44384c30caa0c0c57c838b157a0e84491c1131cee3a046e485cb2635221e0898ea71bc2133c2e592e729c2221a48cc1dd039e059a489c11303ba15dc2bd81cf1432059ca6448e3822613644718a190cf6385a471c8e3122615dc26c857b03ba073c0b3892312324c72491c1131b7200bc0ac890b0e5a20dca5f8e16922718cca70830891c7143408981ad06f215ec2bc858f0c2622dc30b8615124605644898925097e130408392e711c52496491815900623ac470b8253292d248e2bd85792a2d24863739490923f18cc34344d98a1a1b9c343951902b206b41bc84c31c2e044c26c84c71bf2382ca8c85bd2635246e65684f31589143621a8e1682cb07742bb857b039e1b9c0b2850d0842245e34694088a1b371c6ab8df10a1a00c408989171cc6246c38a872b123a35d4735491d835a13041bc491b806219e471482db1233094c70b49178226) (ReplayFast.packedGroup 6 0xcc9c6837102a634e4adb9669047227340248d6900f534e6a1d94ce860f040c08083068d171a2c50c835121150c1e0ea816b10810756afc81d5051258720eacfaf05063f52040c105055a040c15584a7094a02041b683e52c1234e4a674081820a0ab407c81030556040425384a5093e02041b881d51a9a31ec6a78307287619ca183c3c3042a06b45fe83810b9a0c220eac32d060e07541e18d511a26354c4e691c91a790c1e1b8832d060e355c2d28279002e061c11c81130fb2354c6fa90a5139a34f26abc371060e08ec6a98d57070a1f64a674d57865a06b498a8d3d139a138c0b34d53ab9257746a0c28d052257947764d3d97622f045e48b0d0a92217a183c2770b4a18146a081ac8103127c25284a702020aac08180f9055a041410a83e50102353463d8d4f0786582469c867317fa06b42e68381060d34e60828103251502061f292431a7a344c1e18d39010216943138279070a005c3ec84188103020420d4d3990823fbc97043e59e760f9469c8c71070a29d26a7c27704ea16746104c7b8b36169463d4d4d8b56167c63d4d4b99b6337c5a6854b1a8b336c9c98ca89a8309dc2c885ab028a19ca69ec9cd1a7934e679d83e51a7134f66398fef17812736a4f8991051e273269cc1dd047534de68e94649a5317942674b3f87260eb459f4d1d87560edc1cf8c929a2709dc13a85a52ab1326664c8cb50742322a64cc3ad07263262688c3a507620ecc5a542fd95d22aec17e8aae94df182c5374d079596567c6674cf189f62b32677cf4b08623c2a4dbc1d9039605a24d9c9b7136524be545892f150d33b64f380751619332650380751795330e0938a18834b2b5c37a81a498f7509c1fd46098c1216d2631c0ad04f5317e53f84f3176d305625d856a952f2a5c6088c1498b72eac34a8bf4988f029c2494c3d8aee15e42674c21801e0fea5fec3c3035a272e0e789ca972b1b845ca4bdb8ea61a1a5cac6090cd52dc608b892a96bf1aac9eb4af78baa174c893499b802e266a57ac32103592bce00680c695d719e420f4ac1824e4dfa55fcc3b0c6e333a55ed30321fe493a53ac0630471295618d81ac94a319ac0d649cd939a57ac21995a093770f1c0d6867113751a26333835b0d11289e5878b951751277e5478bcd09fa2fd24e8c1dd047d273e0f381e3140927368059013085a3be24e1c9c319a1272e35285b493934efc33685b4938f36342178f4a9143228480584292025228621788a0938b271487a842921f5271621784232201270e56784f31991270620785e0937f276c27f8a42937b125c98149bb878e189c94d49b982ba056c78949b79f32056c77549b39f323bd24d8c67b1fe926beabc908e93573e747d384671f4126a6313841a8cd719bc33585b49223526448849a784f616ac16949a58c0606b24d1c4c70d1d26862d58672933f1a140d6499d886a10a477d499b803e054248dc91b1961138e03284e2933302a4073498393061a0433e91f0932f07d40d54995932a473c21491c6932b108c21791d69323513c9908f77084a3dea0abc1572349263e05f80bd13d9262e05c8b409307469c33d91a292ff289c1d08a3692fb0294438827492ef1774b82497385da28624b8c0b9168525aeace8f5882af055c8f7496983a6072c0d7495392ce254c5a04967875a0eac5ac49658352069c08947e182b2519c3f087ab000e1c643bb4963abb20dca4b0d19b07560eb458c495f85de51624aec0452495256e0a8811292b307d43ec4957a34e0bec83648fb9c7e19ec47d87a292ab01140634953876e32d24a8c5bd2959253e87784331e3d25360b181610af5252e0b181610225252617d9008928f0bcc87949458af6031a07fc7c7022503de07f80f7022507de0fb8fbf0b723ef20fbc5bf0b8a40d20d8c1f70361250e49b8aa909de2a7a4a0c0cd0d8924fe3919258927b54e450c493b822e054249cc5c90076530a49bcc37154a0ce460e49358292139a499d67f0a0524c63f48502821f043c50c492f89de13cc540492d940a27f42778a0092570f6416744638a5a118a48ec91d12564084140916892570a0c1478fda925313dc69644638c06118a493c38504f5006e00d8140924b1a8c29a427d870a09f2491d28326ba531a087c10f09f613d463049219f5e43740ca9040923b3ed488182892169246685b8fbb0512445248bc54b0a7a2d4a489c11d0051243e0c3890d830600a2485cc31188e2fe4613934f189123f62778c3691f71c042f844e389c64bf200dc337044e006a479c3c50286044a471c36128652206b8388812085236e0c592c688af115c35396a109250c9e1648326916f13c427f8af291334f9c9b2932c912b155c2c448878ab21622425c5cb2929204e07182a68fcb0a7c058406380c6017c089478f823e18bc9d94157a10247647b8878f0e321eac0ab813123a1055e3c787110dfa095401781571d0a525c8f384c523e51e3e0268255085a1e3a3cec5bb246d1e3e0ab802f00fd1ca61bf81128ddb50bc0a384be8a27172c28946e7815a044a371c1f9262914ce22f845d0c0614ca34bc69702ba056482046979e3a056c783468ba44e2e0c50c833b170d002600488da8cf3002444c462780125902044c0090111187e00496668c370024a57461780124a822c8c0092ab9160e00496dc8b0300246a7457d801234f22bdc0092ac5)) (q (ReplayFast.packedGroup 6 0x398627d8cbe88234c74a9f84e908224f8a72cc11b0225395665f86371981289e5138bd89ca72b1c19b8aae8307060c07b4e4f961a2f341d78bb09c9b2e245868bc9264a2ec2597cb49067e2cba1e7c6f3079d391e37994e3107138ce56584f7198938ae27b8d089c53149c2b54e2587020c2261ccc33187e0afc61c4e23829213a2678d48919e22b1270ece1d1dfa119c7814e1d88ea11a47c14d299a52134270ccb2518620ebc6264e178a3e133a708c5470a922d2a253c4a709de13f457044a7894e2b42705c67127c127264e481ac9bdf1a846f74e058ea64c4a6ffc0af08b937be32a86c69bcb23cc33585809aab0d0c1a88a189a8f1924453c8a72625093e6a38d5521de093c7b74d5584a2095478f4d47a346434c1298f58879b0f34869909d049643ba1e6cde504a2090c89b42498dee0f32122cf6f08523d9a120c241048a09241218d46848b09046aa82451bdd37e69de94fe9be719c42254df1844a08ec0eec24103b937b62d285ab0ce6073a6f4c55f08b9236646c8f4c93bf277c562835115b5379e5e68bc90a962c326f2d123048e468a0c2c1850a613786145827f1fbd377e7e781fd1f892cb66888b23075a2cb26ebc53b0a922c4a6e6c39f164537261c983ab167536462a38d909b8f0e0c08d82d296430e4c1d58b209b834574801828121d936e62b481b29b6b0dc416983049b675be41844daba37a094c86e46e58dca20ba6d3ca8b17760ce45d04c5f98be2eea6d1cbeb151e13cc5fa495b8422256a6cfc82d15c9366e37b95a89b2f150c29f8cda9b272fb42a18b149b23153458a48cf97162e145c68b9316f2233c5c844b3978212cc6034d7399ae35cc66e4b3f8b7a2cfa6c5c03d1f2535d61638d7506860d2c5664d759aea28624e0c66d1381361e89290d5048e46ba6c1c24b04a2427a6c0c2511af3090c8a54d7586aa0d4454e437786ee3eba6b9c4f119b535b61e181128d17489c3454d69a47a0a3491e828322bd2bd657a8f2a96132c5c584833b161517662ec90a89acf358488b499b93360a0c146911c9ac345bc13f91ee95eb2bd47a34d5ba2a6434c14191a4823b04742674d51865253ac1954d4f807e175412389509a7b34f478c82871e3d34f6141828d1e85344eaef8f24850b568cb618285051642ea63ec28f0522439a132c2651f9131ee1238fb0967f4e642f44af584fe3dc24efc355069e32ca4cdd099050e4272485d15904fe46922ecd12104fe44e2259c22718f9129e2798cd6893f127c5e044a58c0a09da24fcca92b8a0cdcb2a8c7c8833347459f8b3707422d2a156ccdd2b8e2f02155c6050359061eaf78aca82af0a44869414b85163fda082c28d051e3fa207cca19154213fc62a407b820203e4155807b02ae129c2528103055a120c08283e52b4658e4350869f12160e641d28c8a820b0d6c32885d881f3040424f825f00f6055c33383c5094e129415682ab020603e408284830c0a09dc13c8381070a356c00b81130832052c25981871aa60c7434644b3842a273463d86450d0d052e1ad86510295055e080815685cf12cc95e415780f6129c25282e702ae0aac08182ad020a0f94242899b03aa0dac4ef8af5002656dc11c800d002e226a57acbc117622f2436a86491799277e3438663047656dc5e08bb11792217c36a853925e62f324cdc2890fb32e245d8832f17350f96242843505933eacada41b18d0e1ba4164415785ce01ec25384a5093e040c15582ad020a055c12f818707ca0dac57a81b1039a267a0d8c25f030e1a1c331823b1aa5061e5c48bb117922f0c5bd83a52525055e1738103020a0ab407c82ab00f6129c252849f0fb20f0c0ab836b030e06c23eccd131a9e27320c3c99f0c0a09e413b800f030e044c3ec8df5139a192e2e683fa83630b9c08182ad093e1294253807b055604140ab836b0d0e594c3748663082e08ec6a9899b1b562dc40b341578d1a0f9434786630cca105c32589cd1a9e131c324816b036225840ab860b13bd266e5c784ef17250a2612a824f2b6a3ef414490b885cf266c08182ab05ce01ec25384a513260d9c32886872ca6198c286823b2b6d2bd63028d5304f2005c11c499b855a040c155849f05ce01ec25384a513260d9c4cd86e90786076c6a895bb1a263264b2295c90a19266e25284a700f60b9c1558103020a0ab4328899306ce0cb434396530cc608ec4cd93151aa634f24cdc27513361642286cbc9150213cc5e242e780f6129424f82e702061432325cbd509de2f42286c485132610ac1b3891d0ca2524c16442e780f6129424f82ab020603e4156810513260d9c1738d4f0ca20f0cb29830906fe044c49d899b001a0c1e13c859d07f50b9eab889cd2cd2344c6a983c30592192c98a896085931a1cb2982c8810302042598fe51ff60b9c4d54081a3a24204173917c80f7040c080849f094a129c15580f9055a041403d8081060e54bcb0496692b6d0b26370850c810302041648307a56e23ca164c30706e60b2457a4d5b878a053c3388113070a06b26abd669082e37d4a174d399e9a59a471b4af5a81254bcb348f4c860f0f1413b85910c0a2bd2040c081256a23ca074ca7b14fe0d1c5464081878a0204a04814f0e524952040cd132a5d01ee08282ad02060aac08084a7094a127c0748081060e0dc403d8d4d2b6e34e26a6c23b299a08e203dc6ff090a) (q (ReplayFast.packedGroup 6 0xacc630415582aa1a3a159c4c302ad03ae07582b3125b03a41548ab485670acc0759609127a08647f0486f97320b1c56d834b153d0ace07594092c1224f410c8f3b02ae12d434b8adb15b22b5c1a590dd0a762b420abd24f245a139427385dd27fd03ae0758aab02ae055634686650cb64aec241807b0a1a311479d8ab10432089448d8f1d0566098c1d283cb00e605543cb94b3143d0ace54f8f4525761a342bb84831e3207743328aad047648b400c8ad5053e435cabb84d5217e436c15984bf16be2ae2075caab02ae4aec03d868d090619947f0886f043203acb37922d1ebe10a47ae486f925a19344378075156521be7af842f1eb6491c4374ddf8782377a558cf3b25765b2c1548df09557400455587c12d962ac46834aaba00224de95d8aab1fba24dc3464fddad961a343328fdc95570cc41a4834315625b245554ab1ad961a343328ab0954b13bc27e8aa4a00340041c7850ca00356241a2c3451fcf2a2c277838f150d0d1627e8333068a5b2c5d04345868a13f45dd4fe19e3a10d486f4b9997322f2a5cdca8106662e6a7eecfdd29ca2a927eec4f7067a3072559d40f15152ac61a48331155a2ac42778ab29a0f306454f833d171124de2418665126d255e4ab90d2928743748d0828d237d055e0ab868f12863f740648a21127a58246838219074a434a4a1c68f02ae03a47ee89429fbf045c16849439442032249bc93709ee250a7eec10102ad3f1e7f490d3051e4692683ccf11a0d3d6649180b12969055e347815696e32dc47854ab5a812582449e958b05af0b1c1a58ab482af055ca04893d2b163d6416b415785520abc34780e902ad3d660da84cc90df3c747ac828b1de9055e1429609127a0a7cafd821902ae21ba486d055210d0e261c4838b04de24327e1c4cf0a3a1342295c52b099938ae7e38cb5076a2d0252aca551bbf0f1c157c07b055d2dc62108e2a94ab040c74a8091084210f421d84970942495c5b88a551bbe3b5e92182849bbf0dcc18182d506e238dc18682af050a244498e8e51053e02f488588512c16515426187a10ee6377c1238fc3200929560818091087a2dc41b9843b06e238dc7728d2914aa0c225b8c103012210ec1578e9524ae2dc4328836b1e66004c79a828496e3040c048887709061a1c330843d00261b0476b9653055e3b94184858304e22dc27edcda30f06317a7ecc2e322ed3e762bb8f9c9faf56948f74fd599be32a41d78b4c9f8f0ea41d38b589ea73d4c20e4fc5996a32c429e8cae873b323c1ce8cd098f731ec7e44fc3851a40d27dbc041011e204a1cbccbd19360e5c68b4fad87260eb46528ca709fe2b0a3a1c5bf048e17543a14fab95de4cd454c4fa18b924882142cfab05093e2612391ea98b33e246198b27075e31627cec6ad133d3e664ee8a4b09e6291a440c2e11101313e2068c4e9f131ccc66083b516851cce1d387329ef70b748774f57a19a514c8874f53a562189a57ecac909e22b3245bc8b715f93d3e2cd93189e8f28647748a1917060d0453d4e59807a4c7a08bc1171cb127064e080cc9e8b1ba43464ba797362e9c5e54f438cce1a1a7a0d6c715053cfe53e832f14fd3cd677886449dd30d547744b9997120d3454049af86922e624d5c9ab135e11bc23a9084824b13cc0928a669e6708dc40c445b934a116a622cc49153e13cc6224f31899e1344b6c851d29e535b6abb86250237046c08b8d6d05993cbe4d28460956b0cc455a4f1b858e0ccc5d14e6b86920d0c1988aaa9aeb14a4265490185ba463c87747c19cd624043e08c3081d335d40748f1b06a6554a78dd49b17793c6624189d09e2f0edc1d58c3e9e17129c66d4c15982a133a77dd5e317a93bc6302899e9dd7120c1b54ee9867e2a6a76fcedf235e108c8d94edf885210bc8d44ecb807e3b2a76cd1430b6716cc7e54ed78c9e2f6a766c54916b1370e2468dc3236d29461e28a509adf0dfc6b782d29c57129c7158ae49c4b1814712827a9b1700e46c54ecb806e00ec7ce4e539ca657fa4efc9df2be53b1668c8cbf075e2d8a16ecec505ea0b748334ec5a2f60b8c83f4ec18de6228a16fd0c3208a0b7c87247f38fe61c9a75fc5bd2a1e0fca5b8c4cf0612047c46684be8fc310c43f048fb885e23ea449c3ab112521ee0a1887a90eb150443a420f8852083a431c01310c52c861d28b2083b7076c5b846eb8a921baa14ac3b7052906462d5819080a71894029486d887221b26e3c62d1b8d03d603280f48467004c2da41dd844a0772106c20d0465083e2dd820e930f0eac4c34ebd83e242b2758c6ef2dc13ab633893f09d5307d4b1f4ea7849a4e8a752c35514693a7692a82372a8d3a6617a82f720e53a5600792ca9d1f039c089460980261822745d187197d022605480889d13133c268855f097d1d060078740944f289c5ea4e53a4d6394a740c33317392b060f08ac09ccf05cc9f54e659cca399c1d483af16511f061a78a9e88f31f0423c4e7f9982152c5a14e71ab061bc46694187830e39c273ece7d1cfe0d1c6aa8bd69cff2ecc1a58cbe9cfb2e2c6aa8c32824f2b140938b409cc339846544e778b4a005c11e4187830e0d3c1aa8cce9ce32eec5f98353151539ae4808b889ccf30ec1da8b469ccb2dd466883a718d5398e2b58521099d366e65e8b611936366c68a4abf957e3342492c5370982249217ec2fd15cd) (ReplayFast.packedGroup 6 0x32cc1a58c3084e709cc15349d780c627424dec4371c6d1ea6a2b84171bea176c1944757817e02f44f3407daa1a01f43ab80bd0f5122de20e8017116d250e332841c86830d045ce492f81ca0a9a45bc07b15e61072382c9d5140e0d4c4fd4515948202e45aa4485867a3202199c4cf14fa1342075c92f01d6145498e8f3b06660a2423cc29f15460abc19382771cee09d2199c07b125e1454a04931d1e761a5c06480eb12aa28841578497014e2b0c05983f71ca20fac4888ddf0026250c11b8b9517fa06b406686a3090a0ccc0c388b70e0a07c429d844301aa11e2242c911090a2ae430589c315fe2bc47d6888e928701ec497851528124c7479d86970192288442089d68d2f26f421f4515925e14544a189e315520a24b04869725c12aa614f958b1545278e79d892f1286582497085150d2f01ec0098497058e2a2c4ea8a8503e202f406a83f907ee0fac21b8459151214ec2218478858f26cc163828f0d2d250e075892f0a2a250c4f1958b14f30a7c14249e38a2a03ac4978943154648b421f960905130a240ea49439e76515cb04843f081a0b5414292e12b7e01ec12f92431fde210455a82a914f1145628a894302ae03ac262830a9287011403d80eb12aa032492580a101460c2c263962f120b0a9c157451581d62b545618515061603acac582a91c6e19c4a8281571bbe24bc25a946d0caa130c74e89a5120a2aa4af090f907ce4bac14686811acd24164f18ab912862a2c544853b105914560758ad502ae12d4185892f245a10fcb0480eb158601ec32a84c30a2a210451082a9270608e228ac43f1dbe145455c89051b552b560598ddf125e01ec00980eb1e76515cb04843f081e51b40648e1f144230f415788410b6a2b541538ab9019e2a2c4ea8a7f1896403256ac2711b692b36acd8cda95970c9c13a4ac3853e2a8c157832728c12af60398a4a95730b1c82c82830d2d2ad60ae815b0d2e381c7874a7993aa29e45458a85017a5b92497c99301d51436286892f09fa13dc5f34ab384e2204a556c3ad07262b0a554d69b02ba056c1638f09050e3c32553c3d7038e4b22551c29f212929f626f95808ce706b43138672943f005c00c90b30cf1009e013850691773f0445d90bc93c73cec12784852d362786143828d215d275e1278485050e0a3485789b982022572485cfeb233e0a448d8414b92164382082c1051f8e052c8704931822e0b4a199c15d02b60ccc34b46418f4e19ec49841059f8e04148c1463b9a6a13e46964485a3823d8412990e08667094478842c79372506a120c6410b1e18ea092d535025903ae092824101d203ac15482c706963ba4ac5862a858f4c74199958b066903ae092824101d20b1c03d80eb151a2c044f2849715ce2bbc05e942b0e3a1dac50f434d85522a4a120c125058e03ac24b8a7d13c61bd403d834d1e76275c0f882410432190c5508aa302ae02f4a1584b5029a2a9c406853b0b090906092807b058e03ac24b8a7d069a278c79d89d7048246148708485017a3ebc4f08045098e031c86e80a708d643624f0c43f21aa3ae4916930309be119c55e927108b64362242d1851a76055c25a84c509862b8c21f90dd0a7e48b4b4d882d090a29b24ebc91113ae27740ab8219096a46144f084c30a7643724f1c12500f60b1c075849714fa0d3455489e315da035455649b193623fe2556c07b13c62b9405e821921be3ebc33f80c914422b2c1d29380869b275454592e1150a07c437a80bd2856053440687990b0a49ec2a4834d14fd2aae10c87e094fb01ec5468b0113ca2b9c57780bd28561c740a6876b0f3249ec5668a1f9e760aa41128faa858f04941638aad14fa01ec09280eb143e3cec0ab8aab00e63d7c28a867b2d3655347b14aab89fe2aac50b4aad94fa13e427f807b00260494075931d220a281424b92e117be02f406a80f10e421c740a687810f921e64556842107fa10fc71b83f707f22e8422c941717da39b4a1e4aad80f6281406a938b09162dfc36882a907a62eea53ec125143229f4555c2190d2d29f6092807b140e2fcc882931d01d6125c9708be1017a0354078871d029a1f243cc927b177a0aa45c096e51cda4eec1308bef08822eb425a9386858f03a4163931d06660cd4154958a943f4c744888643262d12169e78abc869b28845334335869a2a3419a8a7c869b0d3478d433394322e4c27f8a7a824b12140928b9314f613cc1c78b8e824b121434786490c660e3c3468da30cce287c4d7833302492a6e13882ae824b2a2c5438a830c16049250fc4850d1e19241c78da3076612143478649071e368c77d860b234926be4d78f3e86670ccc5d084f3173d04965108124926f39ac49b8a9d066e2a6a49bc34f067a305a242cab1126d0a261448484926f03ac03d868d0dc21ba479d82af053e3c6400b930512aa0a12496c0c91de921be91693ff2c890d1630382a682ab1bf4933909a81d70554b048155127a08640aa80eb125a3f82075c155043203ac4378345230a2b6a1a2c15510de086403d8f1d25da01cc27f8a4081d70554b04815501d6502426181571e75055650f8155126e56240aa8a1f126e0d12552c15726d1287e0aa87c12d96341c5cd833106922ab20aac68f143e56240aa80eb1fce13f432484c717ea0eccab84a1f8d1e05540758fe11e76086450f8aa905662a9250fc4fd09ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c8214f89a26a3e248764f17ac06581274cc7530d1937866f08c8d032a3a625a2cb470a762d120b2c165105d3a661718fe49bc343b417191789a5f1c5c003807e8dd31ba4a5d4a99a70634ba375c6eb153135be0568d6e9b8710ec6e144e58cda1392415c55f105509ce379965c81c303841394463815e118a6e6c53910a110462089608966f078c9bd49258d462492445c0a71115251e8a395ec80fb01f47fd4919928e2462590c3b116420e6459b4b2d9e2e2cb2649c3a507320ecc6494aeb835e05ec0c084be839b07345754dc1817e02f44f8407d9c0e3ec478f909d00fa43ba6d9d2151b652bfe62281ac95d74adc21f943b15d527a65908dcd1849255e05e89e8928f37846e042ed8106218a175c53b15fd0ba64ab82e905d6251c82142eb85da0bac827495792ae3a6487182f920813f1e0428fad810600a27d5c1f1141d2dce5b985431a613d860f8953696df152429d8b6e85d30bbc17482f121053d7e1a8833f14393d1608b82ca9533559454c44e5881e13926adcd5b21cd3d06aab8b4296973d147a08b4a9ebb225c3cd4c5198aa13c46284f5b80b61f2a7a3cb15162e13c45884e77a45a59f473b4f458a861534666412582b204927a0c541168919ae335836c9e7f0f14a264ca5a766169ca37416f994a5b040b74913802602244cc89129e3b0f0c1654de5a81a13ec27e8ae68c53176c3144d2f8026380443541838786060a609c3731bca0db2608cb410a8632ba54ccd170a8634ca54bd42d1a5d2a5654b8c11152a2a62608ca971822304a464c8c9059901a60348028824b049403f4f1b97ee13c48c48bea93932fdc5f9854b162d27064e089c8952b13c427f8a949e2308040b346398c7219ec802953b239d18e631c91d28ddb169ca6386ec9e1f00cc01e8f069cff309c6188395164939367268bc09c23384473f4f098a7615245a9466b8cd62302747c063063a3a3a77ad59306550e0e27b8d0a86330c6418d83830646044a774d5db24593a968778e9d8cf643ca73bd3bd0472017c2494e6b90be2e1a719c4151c6d2ce61c88b389c5713c45e84d939bae364a460c8c106d918e631c900894a329449164e278c5a4fea1c1c11307063f7a652d6c125450e761ce83a90722329270cd0cb249e0db26e3c1810a6136b66d68dc68c3f1a8430f4df5a60a08e26e4c2cf027e059a0edc1db02cd371e11d8a751b8e07726dac3bf2d7536ae05d80ee9acf19ec7de4d5ba3ae091c8984d558a52188a6a5c36506ce295269dc4cf036a2202374c6e10dd2272208dc11b059d34b61ac835714a9341e497922d2cf932368769043032a3ec2640cfd51a95318653080bb16e5311e30192888c3706a40d3861a924f02b44934c458c0a0e0448a8582965f2f043058bcc96132cbc5844c179b9232345a149719796217c4b84aef809617545774b35852e3a9a597cb2f06a20cdc59a4bcb949602e45b0498b8cfa1a0481b48c383e2230a28ac98b272614525e2cd1509ea34225d4c0d327892e7e305863e973700f40198f0c9733033436340698e4601a2373cb87172e2c1c0db8b90815302a4373498f931e4b021a0cbd706822a0a5afc96b1e0210bc77c496b886210d4809428980f60a22382c96b0e09250e3318942960b2eec1d48bf492e325c4517498b931628b2580c6f32d651ab61c086ac956b198c55a47578eae2c3c05c89fe95eb34f457a4af3876e2f32567c9a525010fd60508c4681bb03741fa4a379c563862155d471055629c2071c0e3022527864f08b96866b0cd45df83a5172d28ae58a83b717e926ce4d98a2b08e611d48df4a2b9fee11c47f9434bad8e3d04550834b15cd25fe4bf83ad145524ee2f08bfc8e5324ec3944a2b946e0e4c515482b897a389a19ac3b3075a2e1a16bc33505ae3d1a06ec82b01b927861db8b0682ab1e840aa90d691f3152c47c414b829627846ad4ac989fe33d248dc91b1c6613f42778ac8956f2be458184f116092ab65568acf07422ada577d2d10bd92ac632386530b690cce26784e1066527964fd94c11409278e05d8b1093af158cb1349cd97aa2ecc5878bd30a7e217a062c57b018926ce8d891ad08ee3faa4d7cbcb150213e45e2496b92d60d3c752496b93b20d444f2473797162ea45878bd90e6e2f5219ac3351e8d24de1a88cf8868f278c5d88b89068e2f2a40ac937135e2052163cbf317760d1c5c94289a4e603220fdc67d2a1503ae16380eb0d1e07ec14484c725d10a260758aef058e1a3c0fd8417287e5b241578289020a26bc3288814882f131c62b41fb82d607ec16380eb0d1a199433196c915de126c20b89cd12d60abc96a828903aa45d45e0496b80f62ac45408bc113fa02f44d941fb858e03ac34686650cc64aec7a296c915de01ec24d80c9255a105c9a981fb267a069c4c8896b13ae3cea4c8d57113220a344e2496ba5aa2a045d88bcd075a25aa578c28b1e052bbe25080ea95db182c5474adb867e2aba356c6050d592b0ead38ff4858f05ac03d82c68f5359a43d442c781d649cc07582c701922b0c56ac5630d992b0e07592ad020a195407442c781d64ab415780c9051203ac95680c90936041416395e114fe2a3c4ea886515090a2679d829f051103ae0b580ea89c7138c24944a980f612a255cc1451c6e59b411f4ab58dc219843044aa9a2a2281a53ecb8f143213c45c949e39aaa) (ReplayFast.packedGroup 6 0x46a5d7cee12499019e109806700512e568aa90dd050646fa4d3cf1304a64132296c2911e3d0dfe2968460822f02b408b837f134d2ddeabf8b4096df09fc146916696cf3f648724b4587622c32590c3a507622d02534c91d08461bfa0fdcfef07d207ec8854a1f8486450216ec2dd23223dea292c5251bfd27a68f58f6d049a44d24f0cd45169a365c66c49cd9e4210d487d49c19a6e57224b8cbd71c562f524adcf391399245605f8b0a85cf0b9c9304913a01e27822b6d0f123a23dc42b6913891fb2c844f448f1a97a46dc33692b891830eb41d58b768227377c08946ed8d82445c2e091188d8316fc2dd85b9223519be42f866e8a5f50d4963827b0d4e14ba337c8fd186118e61488fbc8c130a145518d528af310d42148f22897b428c854846f1f5112ee11195ad1f41117608981171add0f1e12284350856475a1e0c14302cd0cce1e084fb09e20cca1e0c3c12a0214fc5b543c199ea13bc693433396a214fc67543218afe2dbca81416f8a9214ec5b341198afe23c42a48b4481c7385c467408785063f8a040d4c71eb24a0a03ec081064201f41e38f3f187a021c97896531e7e004c1b6867103be173c2da408780fa020419083c71e7e30f415b84cf092e351c25f801f08ba046400c8f3f0026531c157836d0b9e05bc0b1808705420a8c071832a80fb133c2688321092e1284040801300fa15ac1e08f3f03ea0ccc041808502c20abc2e787c702260a8c05582a12cd6531c07186871181038e55a8b9506d901f626784d1064212840408421096a157c06483c71e7e038c34b843f09763d0c15781b511020a5c03e40e381c60aba25dc4d1099e147c0d6855f09763f0c29c832d14d215e418d8d37110218e21e3c32101020f06360837281c70f1c0714321892e020400983c1099e12f4190944b056e0f541548c3d0d8e1a743048ead1bea173c4e04609810e541c25f44bd89a20f0424b8081019223a470f82a9187a186c7448145029e594c1b74321899e13441e08497094202041ea82a9064215ac37188b3010e594c756836f06660bb604282ec8643020415483d5099e13441e0849709423f0c25a855f097a148428f81ad0642232c3048369102219bc21f82111d2a039c4ad466f943e107a190c5790641182626884cf0a3e12d461e836f0ce610fc041808512260a12190c66f064216442e786088af349c418d96a682df10fc0b785db083d13868c58a34866707d4b5a9379039a04742d38e88845f314450c4207942601cc550419190260aba0a3c393075a2eba044c28322b502060a3808103ea0d641b18013055e377c0c893452d6a49a40418085011106466ef8c3d03ea3a2470f921481c7058c0b0808501c502060a384cf09a20d642508081096a15ac6f784e08103051c2688539099e0d8c1b3815309420b541968421055e377c61e820702c6058404280e3056e37bc0c88087097e02ac1508107019202044b88c171b364e4c745408193560fa47ba808124523be2071ce63280a038a103c4cf06b20d9c9bc843f0d2e0a9c80c8fe71bde1a7448a8d2882df10fca6386970dda55120a3c2071a5a10fc1ad83c5028e13442b484cf031e08bc24b842100260abc2bc82970666103c33881ad0b9e46345fe860502de0b547748e17203640847039075051a4222810d04b20763a9c783501b82de406c8108159155a2a348e9867b239d408669e8f76a037381c3f08d3d1e550cce21f84d10abe133c34b8e890dda55d2103c147045e125c1b896530d0e204452a8661087e55d47444147840e0ccc696843f00261b1c370869d028e520c8c641478d2e051a199c207045e351c1b84207845e125c250901b078a34b4103843e80fb5a9c03e4207840e13442678e630666501433c8d290c4e107a03ec4192b921d5c03e501b845e1284103849709a2398c1b886872892295421f8679232508be117962728961b1c2b480c9055236ce252828489c351cc184422f86ae0f041ea84e11d2a495c1178c3d1b6508be2708e951dca0d5c15483d5078208ba394c275050908be24b84a109a2133c1848e63045e160c10884b5296a039c39444e186ae0aa41ea83c1092e10fc80d84d1099e30f42af8db3061223a430d84e1298d406e21f835706ca0f042509019987a29a270bd5dd0ace0a1cae44c15a0324012304cc150ad6385c3044f75ad824b9a176d3cd03ea0bb278ec4671a253be68e79165050e481a711cf771eea11bc77c44b9803e12e47114ef5819206a44a24147878a06b469481471de9359e2de83ec960b359c7e048e591ca151c58243cf875a0f3a596cd11165924ae78e892aa0333bdc1268fc8811300a400f80891025405e05080e6a01f0ec41d98b188323133c2ae81912b2612fa7f3c5790ce529a619984d11fce133a4e9c9d314d140062b785730aea346a3e2d3e50f8a34627fbc08311353eae5258a4789e2291a666c54b17b1293e2a58549149d27d64f889ef0a8e27d2076c1e901d92dd62ef843e96db332c2a08cbc960b239429d8ccc94bf2c145c949999f5630ea375cd9114be2c62028c6eb00a22d845ba854116d923be4778a5b1fee292a477c99911dd3fde2a08a629fd716ec2f647c5a7ca2ddc2a48d348d7b11f435e87c510a93f9e2b5851f0ce518e650c86391fc330cca608c5494bf15245fa49998a8e14ec52f42a5854a26627eecf0d20fe)) (q (ReplayFast.packedGroup 6 0x2344235846f206204042339203008a492c8b6889080c32344235911311a2119c87d88d108de3ef403084c1098e412c79491191c26443ca3a843d021a18542cd806528f2440426a84b10fa620cc35990ee80cb03f421e882d008a3b32030c8d1209601ac2378fbd098e0be42cf91191c26388c09791010982443c086806529f6218439380610fa6134c7ab4065898e4464260910f0c2a0434709802f00c2134c92784b10fba1cbc430812b05aa063c16782cd240a060c7004061886e01145a4806500c22594a94412f898e0be409784c1221d04be2159119021a185409782d51b1a0bcc86f83fd00d615e426a84b10faa1ebc26d8dbd214d0be62378fbd098e491c2608421086e443c88c9101025e0be4877412f821a00bc0ac84d50fe604ba3b6c1450af61db2468d109051a477a3edc2fb0b82185492687d310662e7a070c74d10361d3c01d82fb0c2a1f6ca8940218042038208dc363023512e600884b88cdb10ac46843c382060f0a0ddc43b1f8d022e021808a80bf017c0dd44eb8cda13aa69dc3eb1b150a9602f82a4973307cc03d8f60920f241c78d4a5185aa34ea44ac3c51d1d084e1098a508edb01ec3b6483180262e621c4c01307111cd61008894833b03540ba8443033a1cd43e487ef09121b5c4184bbf815209e22fdc5fb01b92e9e5d38b8893b307840f181e513b10ed61da8bbf172e0e9c58c44e984c20e7c9d744e789d2139c2ed841aa0cb1934347504fa09e1bd437b8cb0a09f33e437c8cb2943f287c87d4c6b98d6413a7e3c48d236d219e93f886684ab0954340815d24753eb606380c907ea3df2766c14500f63bd2706c0a70026010454c882d0e4625926cdc05b24a534869a980c899270104b494c6ba12e0a348414c63a4e6263a617cc2f0a9a151c5aa4c2f9d9a33ea54dc4152d7105962ea8164905b561c706805700b22592175c82d0a8e0baa4f2c54d206506ae5388c630355223e0fa8013132e48547e392b68f97324c3e5888e835f07d400981af03664adc051817b00823eb2447cc3f072630ba3e5c3a1075a3092371cd9b18a915b6009823102d61a3c95d93fb0ef21b8c3468663153619121e1c43d0f9508c60bf8997046201ec0fa81610c2e0f0c82a423186ce07d4b09856d04624fda2b6d2ab027e07d4b09888f00a615b44ba48bf83de0f2c3cd872501e203544f288bf1a06150468f48bf917e14f468049e59a0a348429d8d228adb223c34281cf0ada5ad4955836906ce0cb40bf81f5031e004c0a9867524e619142e89271055e0a7ca42826f2bba06bcab795c90e4614e49c6802b13ca1084635828d2b9e23dc75f904a93cb2794635c28d074a0eccae78d1308ce33024f2c66f18760eb4635488f90ee4aac09f836703ea584c0bf892b071515b69bc836703ea0f0c18c888f03ea584c955813f00a605fc1e1856d14ea0a7c4ba48e191c22fd42a08bd491c314ec470488f82fe223a2b6d3f702fe15b4447c877071515b6939807b06ce0da419a832d02fe07d40a9868524e206bcab785392ae22794afa96010ada125c3058be317e2223c5df50638d9e2e226c1cd831b0d417e1b880ea87b3091c53d431987b20c6253dca7b051e0a347e44a7ba2720a2c7e9493185d228622dac23f0b4e24c2070c0e10b691b3e367905f14311b3e5c59063172e49cc5c984fd09de29ec5c781f50d9e59245c3832d0da9418e9a98b9309de1924b298b8ea0bf13ec9398b9284771b840ee823aa0b34aec78c505583b225140209378a07723a430d80c8a05f290c51e84f1148109be00f800f04de204a815c32d01d540a60cb812ca04b34b496f41fd85c607f2045c05d0872022a810d17f21a20a348ce494d929a495a80dc05b1ac540661af82aea017056421888f6961735f496782da929b253474a43b596160ed41d78b8696172c1c1d48b0a9fcf3a3c53a4fe396de0f9a7ecc07513fd2dbe87c8b6f22da09fc146846522d5138e0ec84e282370d740ff811a8337078c05c819a9f874614340867d223105260a495029f73040c0754fa1a5ee124a18cc319023536f62cf859b1b7901f603d807c9bff0de46ff4f8f88764da2478c8f12de93df693984a89ef71ea471b4f7587fa38da7b6c06b01d53d661238fb89eab09e41424f4586be29526c5cecb1b153d0632a82b68be70244075455b8ab64cf22c4c557096a17cc2c486e129ed02360088019011913ae20a84ea96972d2c7a04ee9882a1ba211dc31f047506760f180bb03392dce7748429086a3df22bcc57916e63ca279fd59916ad3be61fc80469de70c8c129910a9dd3483c2158f8e9dc32bfc8cb4ead896a014273fc7d3095d398e13c82750c0a4b8a628c60504f125267cd89491f611a9696b96a70ad5187e30f86c6871b3d1408d817f0d4a31441c64e2b92fa05fca304b49ad7a0fea460c8c119a60edc5a44e239e520564825415180ca054270ec5190b2214641bc4b7388564402190d00b23ea11bc8fb414986422dca08ec4d1099e04742af8965029212fa6ffcfdf065537268f584351ed91ab61ec86ad0359026677980991ea9366e9c98c329adf0abc1ae823a9a5354c48ca8590968b2d145c44cf58c4e1072675c431085e3ca2118c2311b912dde7a6942f083d2ce673f837f96ee0e9c59c43239c3a388a13ec493015f02bc1bf8322815b02b4191860504f93146a91897d0b56) (q (ReplayFast.packedGroup 6 0x153c3f387bd051e380a3decfc70fce388405a828f1bfa1ff470a454f9c421f9c237857508a21ef42a787072d163a6c22a846f093633fe2b885730ade5a7c684454f8aea11443de87072d16153c1478cfe8a9f11bc2ba84510f7a1ffc2a782911d0524ce2ba857328c5026e04d85750ae211b4b3b8fa68fcf38843f38ebb1dc61ff62b9856f085224ca3f3cff71d4602d476487e7169235fa3f3cff71d461f9c21a8ee28fcf15cc2b790011daa37740ac85050fce1ff47d384c11db94006b428ddc9fef388401c858d1dc53f9e25a8ce29fbf11dc2a74e09ad2a37da67fc4c11c1111562ba85710ae6115467f4e97896a4002724c5750ade01ec24b84a11a0602f452949338cf624cca3e409f9c92027c74b4fdd817a34526b3c5730ade19ec217850329aa359a7e8c481080916362b9856f0b193f1e73a828b1bed3e9e2b8856f08da59ea300c5710ade35ac6bb846d0c010bce2dd8e0904a60bec21a815905e5190692f947c8b1b10bc320858c9dcf4d8c09648019002154a746c42528f938867738e8d1c41109e2ba8573009a109c2024f9d88ce1132746c28d1d1926ee370843f232626ec82f45178f921fbc24586d70a2d3e6e2b78cbd0ae632e42b885891975394e1968a21055d2b6e19695e1090b5b247294355890a0d5456d4485890a2b9a567cadd069e32d24d0d2810b4a4a044d08ace9f27003400b8ff69f1707bc924486383ea01ec9558083010a25144314f61932e05f44474b35acfa2cd27abc041034e136207fc0130922017407f4f2f9e5e287a733c14524b1116e0d6869f08b5274603189d087370e6c7334f5394f63ea279fd3c70bc2033225dc82f0975361e21a90349b0705cc1bd426b8eea00c413543779e6a0dda50fcd871b06287a79acf3f048609447e84f2f9e6a3cbc79f8475222e092c8544f3f9f7a092c7d44f35913e11d41bb4f2f848609447e8847522911fd682687f52221377e7ca8f93048e3e923b6cddf0ed901966ef80648c7f377c31f43c59bbe0f12055cddf0155252e6ef894a8b6b377c2da4e0d9bbe383278dcddf207502a66ef80a89e33377c82a4f0d9bbe3f9a6ffcddf1bfd3bd66ef90588b8b377c2e24ee19bbe3b8230fcddf0c3d33d66ef8cf48633377c18c438d9bbe0e32694cddf1a51045e6ef81168d5b377c3564ef19bbe3cd2766cddf1de911766ef845c95ff377c57f4acf9bbe2b3a30dcddf0c3525966ef8964928b377c4a24c459bbe311274fcddf1ea519ce6ef86729d1f377c7ce4e1d9bbe3f7a709cddf1e5d38466ef8ef0934b377c4d2445b9bbe116a700cddf1e3130f66ef8c3c9353377c4d449d19bbe27424cfcddf133d25666ef895880c7377c03140f79bbe03da33ccddf0cf1189e6ef86268b23377c2c845839bbe160a2becddf0af915ee6ef857a8aef377c2bb44d99bbe1362108cddf0421077e6ef81de835b377c0d642a1854255822d1c1750b45084e45a82129bcb0aa49de4dbd80ba358a6cdc43d01d504a684490fd025248026c6c237055d362e21794809a9f58045e68bc10a8e2f224e5c6e113953506563807317650d4e1a9957c9a5f078c0f28a2f80f628ba636cab10d990bf617e8aa081ff377c0fa80fe977f050c92c4baf9c2232f25b4c66526612b366f28acc8a57377c021843d28ea1d0426c859d0b9a11845b4852a9693010c21c4b35a80e124a55ec7c72add218e0fa8862906b2af45ea4755a08642043aa9043086641d45a490810506257482d443388663c345a4908120860a3c7cd804124962eba3aac28f1f3510ce821803300d642042e1907f1fba10cc141905b166a20d43d087ab0f461bf438c87010eaa41dcb4d8d4f20a52cd6840828320b641fc21985c308ce41e43f280b1166a414a5d7c28320b52e7e22582aa969304047cd9081051e410a37dcddf0df51d56a2e8de309f21d52590c07b131d2bc65908c3107562c9253aca7515e243cc14791f295e30a2c148911a94eb3f0481c828d201129ce6ef8bbe859b0b3488b40c59bbe011406249d983ea07e41b549d39e7e504474f8a72929b0bec17948d18c2a0434430c4d510c122464ec953d13a517be2f7842f2a210496017812490c3528ca2d41dd8d8607722d6c5ad20a10a1e143828d04fe4172143d04d050e40f2416d0190471022604495b28fe73e2c21a921c8327064c8408fa7033242423cec04b0fe619ec3ce47f3886a1dda3ced2cf0f3901e6b30807700f227723cec24d0f3916ae2469288832f01f4254411d8a3a5212055c1a9014e1474a3d80ab0b5604720c9c7f3032e064c81947f3a00e06548f647db821a2eba3acc1e51c951d1e08184212c622652393d66513d910e602e843924a51bee07d894c8c7f0c7453a45c591663872044c759051a0222296cd412b91136e22484db15e231b226dc28d051e3bda224ceed0a5a3caa1efd0350516445a1e2c0b10b22129427181ac87474bdc195422d878a19c40ef420b8086366a066c0cd0d9504be7de828d2009018646883df0bf2119c23780610416171409782cd2026182c16484c1098e3e94816903700761f6c086861501c2060c17d84490c7e24e480f88332d361bec3a3822d1fa10b364688467059a018414691ce85f303f406442f3807624e4a2c8d2f0e9d060e26a8182859b0184141828d020225748af418385f61714086861509621f4c30583a2825f) (ReplayFast.packedGroup 6 0x1f4c3d384ad0b1e0fca003c11d013e02ac00383fd1322109437e87a107e616f46ed82f31af5047608e8ddb013e108c74686fd0f420474a2a8db6823b027c08e8e15013e0474211809b0b96515426787a102a61bf4499808f1c75027e0038131000e3a84214947d013e026a0ccc1010135027e3d887bb013e495a098cd5f05e6372a04ec0651baa130c6ec4007800e01942e692470135001e21e8065000e13146ea82f31ae1001e04e80070faa1ebc4998131000e1f543d7809b00ca1734923947508421092098ce2f026251f4750413181361084215901b1abd001e04e85750ae215ccb3c81c3095e12b400381070b26184c20587b70f661c3c3f481310852376a098c0650ae615bc2818dcb1b7e17346ed94750d02350c6e2805306064ecc18681159cb636ea04ec5750ae215cc211809d095e12b400183dc813b15d42b987d50e0e1ebc3d38403080a162c240409b813a026c2138131022a00e42ba85710ae6108c0cc84af095a0f76003858f1aba10120ccc1150136109c2118131007215d42b987d50e0e1ebc3d394ab0805027604d842700ca066426181151baa0474769409b8136066404e8587091a14941ee8679094226a2213c0650332130c09881150072373c75784271d6d06660988115033211d404e849b022a0fac22a84ca833304c408a80390ae215bc0cc8edd1dc612743d2804e813704c423484730a9e113c3d687a1022a212c04d8db68a9f11a42398115026215c42b78ec31ba606542a887ff0f4e212c7014469813a155c09881150a9e11a423a8ec88a9f02742ba85710936340204ec54f013a04c42b7858d80f62f2a2a7c54f017e04c22a7c09d0ade153c2a9c07b13e1153e098856f013a02f45b0449d826237740ca8edc813b06cc24e809d0abe045409885710ade343c679846908ea3b2424684231d75027608a81310ae215bc2af8d0f2d3211d46ee8ebb0ad25a642b785710ae63494210853900ca18cc36c86d31a66130c92796b92dea1adc04e8c871a62507457d449d895239240984473822a04c423484731d85066608a813108ea11cc76e409b9c1e026c701411580ca06642e68115084204c471e84c7093a38541458e86893b10d42148d431aca02d4300444d80f6296a08ac11503333f1c098411580ca131c0d980650b9a04c4a3a844d086e066426384c5022a350c6b28d712d02109208ac11505e60b16b428eae822b00b403285cd0ae215cc2b78dcf1bb637646ea82c51c7204543d9858f0c2636fc3f487ff04aa140c2a98dc50cea1abc18186588333019426380650b9a51d40988065098a0662226c0650b9a51d426384c5089a066624e8dd903321d5208ac5750ae2045472f969d0fae373c3dd80b51ba611b4227449d832a35dcb428ece889b15c42b9856f16aa2d442c48b52884b51f41628d7a826304c46c241c38c3a04546fd4131826236640e186d3089a36842a78da90b1a1e843e996791b4a36c421284710d6a33fc22a8c57093a12542468f9b1b3a4e042118a388b1b04c46cc803d0a9e36a47218db08a9f04c46cc803d00ca130c6d296790e0e1e9c6d7804f885e013a226c1311b3200f43f38db0884f10bc2de968f2cf104c60328575098e13146d48da52cf21f5c3dd81311b4253e46d8413180ca173405a9475026110962b8856f007a170c2389610826334fc1798d9c823b109404ec641026101962a780651b62027471084271b4a13046d4811d1b4202d46ce87fd1b5d109e2a780651b0a38846d88571249a1f4c41986b31b29019604e80650982163471087fd0b2e109c6ec8ddd1b9e047405a8dd2884f388422687ed0ea21f8c3d6809d2d221ef405a8e031c36109c70747bd9c4211343f687512d221ff46fe45979c42027403284c10b1a1ff433d87bd0b2e373a3dec09d00ca130471080b50f7a35dc6b5811d1afd1ef604e80450871165e71085710ade35947598ebb01fa1ac408e8dfd1d560bec54c8241031e200441b458d813a38847718ddb1db6047476380b51d6e0bccb4b8d7a85e715cc2b781590856165c16240659c4215c403282f31bb63b4c01781590fb60bec70a42f39c4211343f187d32d160bcc6ea4065899a0274710858d1da635c43fe843d28ea3abc2cd806528f1163604e8e212d161f4c419858d087a23b22c6ce210c2a35ec6a194bf05f63522226c5730ade1ef2162c5750ae60b12213c46b0899027604e84d0823b11ac3fd409f814e029404f409d813a382475140ab8066362204ece21015604746c7809d1a8600f42c68d7a813b38840198e3f0862359c3d0968d0dfa109c6e78dd3013a37526c7ce211b1e00cc6b387e71bb9363e6bf87e71b1300fc6a444cf8aea15cc2b784230a0a1f8c3f486fd0f4e3f42055c11d01561084267842f1d8e36246ee87e7007e36da6c4c03d0f731f9c77144cf81fa2a647069273091e12a2055cd891bba02ac6e98f9d0f7238b2055c11d01fa004c0208a990156133a6c4ce21023a03f40098041007a5a342c68ee31da61f9c76380ab153104762a78db11b32361401e87e71b42133c08e8d8f050636226b3c5730ade38fc0ac843129ad1f9e7ce87b928bd153e71087e70a9e00e423a96871d06359c7694e839c421f9c2a780390b8211d492d87a70ffe3f7c1478e0f0fce153c23a84551d06155c67f4e838ae215bc24d8d0e8f7b19ec21a85028a9f)))) (q (q (ReplayFast.packedGroup 6 0x11cc2d280f5083e4aac26f85331e36259415489ba804f10dc01484a1092e10ec00a809d0552009c20796b506e20dcc927814f0ce2039c155805f25c211540cb405f80f60aa4b5a837306e219c40a7805f02520a8c4b293312c4e5b9c57a807311dd04a67a6830300f9017eb5a83710ce2053c1b9812900be57244b48569155904a64b293312c4e3f8c6cf96e681cf06b40098d511396195caed402780f60aa49c68e1f11d2063c196842100261a5c20f859b0b4a174431380270a7206a42f280e703b20a9c60981ab05aa0dd43508381039e054c09495dd2b920a34ae78d1311ee17e481f8745209104a60a9938d084257d4118860b0252381c3fa4231920e2fd20e7ce51263a5774ae48151851a3c74ae740e7831e259498683da804f5ba4955802706e24c741b9942f1c2e0c0c712409d886e00a424b843b013a4ef403d88e901ce107c2d2952300c9039e15783d500f623a407393bd031e05441bc946107b505469de818f03a203d40a78ee107b502769de818f086e10ec05283da80cb063c1ed4027814a003c9558ecd004d00a621d80ea804f3f8c7284015804e0054923943f0b36594c45b40159a8e009c2408c3d00f623a40648943035a1a1c32880150abe21e40324015804e01ec4748943035a03240c780151b7a00a4154886907b500a6013807b11d2250c343864d0ca211cc0648f7d24e6387c6a38dbd002600a404e8623082a2ff2014c02700f623a44a186870ca218cc0d6869101923df42399273031e387c6a38015090236f41968675002614e40a886451d1e174420a823108d200a20a8c60507b50056013801326d2177cb348de50b321994b298015093606b40ef8651039e1a9c6de82b30139009e33a8013084210ec21b849702a209bc9828de52606464c269838f2ca6005423981df1de219440e78eb90f96130c3aa83e701122bd45cd8159004d09be0a88e69031e10dc25084970876004c07581971de20f6a0a8ce69086e30f4250849708761084009859b0b4a2dd4408840f08263a642d586330ca2054426589232dd22bac5bb89d882a30cb431386910b3601ec00985a51c0a198c2e8818f0cea14e42af92b10462387c01496cb0552054430d402980260abc13780290056125435683dba71a0f6a24ac495066a3f6a24ad5dd2b920a34ae78d131d7e119c16e8e2315410f6e70b83da89031a3483080ea88e726942d5446988d211cc146957088e711cc218842f1f1911ce90384351eed11a667589cc88cb267480f842b1e0111562618fe2889f3c0c776828d1ded10ce03d85f2884f015c2494383884e14041c1442795ce13d457044259ae62f1427784fb1a15102e01895ae880b00ec49c874f0e5a1d243e982fb0c7a49342a29250880727d4527901114c50f7605293ee868f266c2ec432994d20d1a168ccc52ad2331a10bc46d08ee3e0a066c6530ad25b4c066962728d103362b496d312d25ba43128217278e0334168864907ba38740fa837306510f7618183299b1a0ca2168c62503f20f5cb69830327960b421edcaf501121f84143843285e75b4c15542c5ab0a2bf427984ff198d000e0018db4838b000c39f41c3800607120ccc0030e19057600186de8263000c40b406380c608fa08ec8e516d904562d48515136a32d451693e9118620240df8c68820f30bc66d8c2f020e152c66f4107985e2d3207fccfb14822d5465886f301fb224c055c1bf130d02763e583e72ae2337c66c8cdb0a7a3512032c4cb00f6045493884b50a52032499e8aeb07aa1f2c1f395711e15013e03d804f00ca25a40644065a48e01ec032409b8d0a384477888050bc1019626580c91c3e5ba47be96451aaa124a027c6490c421a14196807b002602cc24b84a1019223a470f86fb188e10fcaa7804512ba131455e8dc707aa013c9d9893b0af9013e4ba87cb247e23bc45f88e516da270a003c3191101000e001804f1c29000e02780071af6000c032843102b20472027c0070006013c0ac8d491afe0a346ac4007813a026c00380fd022a054c70a804f8006019401e85730ade10bca6b804e813f03f400981150876010404f409d800e026c04e80a71b85027604d80070006019401e80fd022a054c08e842f0f723b1a003c0071bfa39ec1468eba80cb000c003809b00ca027474985cd248e51d42108d65098a0b1204fc72327de49cc07f84a8813b027404d80ab1abe03f404f40ab813a02ac750410183fe50ea055c09d1bee027400184350156000c0ac85730ade1d3c3f5850481571dd417a8e74813b026c04e80648007001c04d80650006372c6e7809d8b9a10dc9234003813604040018065098602740558ddd092a000c6ec847108a902ae04e8ddd000e373cb4c80031d2e001c6e785730ade12342068dd308ce342204ec0ab1a8610c40038dcf000612ac2ba8573020e33842468dd3013a335a083c0ab1a8610c400185750ae23f9c0558d430862001c6e78003095615c42468dd3020e336404ec4650139041e25a80028157001c6e7809b013f0104b234003800e026c2b885730ade37546e78199015604540a98ddb085e027c28280031cfe1f8a055cddb1a8602ac6ea842f013e041c0ae8dc4822b10ec02e9586820f01942b8857307b61e8491c87d3095e070c0838dbf00a60c3418b8114823b15cc2b794d728a9027e2b9856f0a0a15c42b987e30fd2) (ReplayFast.packedGroup 6 0x1c2c2284381887a040c7ad833923764704a3b833b0b76438444f80e112710cfe87090d908de3eba19dd1a7238a0cec1488ff886773db47b1820b8206010c05541838416060a19cd07120820a34836429d808a498a110c0410157492c0a54039931e254c0649005007201ac4c780c912a608845d889fd179a2f0458686f326e2153405542218122054c7d8808d18f6094402d8f5b1fd232947fd87550a263f9201cc0c912a6263c8028ef701d60cb419d829d1ffa0ce42e98953165e2ec45e68bc117122c3401c8feb04410cee4a982af052e03244c78ef7200a30547e48b2f17622f345e08b89161a3a9c2dd8220853b254c196898f01924a647f2829d0673094c7d8429d931e254c5978bb113fa2f345e08b89161a1bcc0f7822105ca4d4201cc04d104a1c5c3bb8754806700e4019803f1dd909a678b8da682f31b0c0d641738ad2589a038c17304c2231a011c2a90161006e0118b5d003613d4278840e8047006c0118b4d07fa006c0388b4300462d3419d817880e3008c5a6801b07fa008c5a6801b00e205e62808a6c80e308140388b330ce2053c011835d27c24a2c1548df880e3008c5a6801b00f627bc0388b43161e0aa42f384fb00ee0cfc58e8b61044e126c12d8b5b0eb61dacb2d4071804601c45368b4d0872006a038cb4d0a02006a011c01b09422d8401183db00e1008e2508b610036008c038c4ff14d9008e58792f1083e07fc3b682a924f24a2c58e8d6f0819006e5b1802300365a94536401b80362d6c24b815302f210ca00dc1791eda01ec4f7801b004607c45b192a50e3a1dac5878071166609a42768a6c84d3008c0bc807b13de006c0f892a50e3a1dac5878071166603541548b1d0c1e0a74112945709e62d72038c07b00e227ba0bcc07b13de008c5b18b0f06d229b4039835f1666006c0f884fd169a125c5ad92a500f627bc38e876b00e3596c1548b1c8047008c5ad817900e2006c5b184ef071e2d720bcc02316b62d0c00d8b63065a125c5a684fd09de29b422a8b5c80e3125c5a6402380f627bc06a801b08fe2d0c37c83b903e22d8c46988d7161e1aec5368023169a0f6c5ae840700d601b4038833924f6217c7c587970f361e043348b270702093c1b08b33027a197ca1493d92abe09a40e1824d05622cec0b880970e0605e41c385112486477a203cb6301aa006c3bf8339865a0d0c4c98b268047035437c86bb14da01dc3bf84ef08e62d7200dcb6316c201ec4f784a1169a126c5ad801b14da01d40f492a50e3a1dac06a833916ca008c5a182a92d962c74599965b161d008e00d8a6d0de64d6419680228673006c2508b4d14da13dc0658b5c80470ce4b648b3280372c3c03d89ef0942126c5a68b5b00ee006c58e82a91686050438e814d0f921e6401183372cae2cca011c07b13de07bc06a83d308261b449a08b5c8037126c5ad84a1169a2c3c03d89ef00362d0cb258b5d09da008c59987d10ee2596a00dc60f00f627bc03b801b08f6101c5994473865a0f241ed8b4d071e2d8c21cc33b07fb13ec5b043db96860ff41ed441f81064bc40a281ff0eda0aa411e816905522c74587835d081b0d8c5998b27044e08647d4909d052242a21fecb0f07fa0cb41a8838f16c50ff603d89ef010601ac2098b5b081a2ae403d89ef03de104c5ad841f07a61e6c392814508721fdc0678b1d092624bc457948487b712845b0814502d6059c95b832d03fe2d0c42f8b43065a1284978814511aa14e49b9805108e619241ed954d2de90f6e5b186f700f627bc0f783d30f361f3c407833b16c20f241fe840d16b6104c9c58dd11d7a01ac58e84410a724adc58783db2d6201421edc06b02d64bc403d89ef11aa11cc32a8ab1045a0f6a239c07d07ee250219dc07b13de126c2508b5b169a0cec2098077161d0cee196833b1ef62cca22ac66509362d840d6885f2a665934028443988262d6c9ac841f8df2126c5b0441383de035445192a511061b4438e8b630f924f24458440f96c212845a643db86da22c491688d500d601dc9bc8b4d054e594c9788ef08703351c39942b38dee08c606a8f8a81b7071c06d4183898e060c6c0826e83073cec02184c70d1e10e4159867d0462040c21e83c3236647040488059098216b40b496f5237208040c18424856718cc3478633079a0bdc155c30b143109beb0d91c28463091c89641d9849642aa0e2c1730389073e2dd8253129906ae2e98860835309343ce41298cf600ec17d8939276a1d342c9881b297d0196aee82830acd013e2a38bec802b0a2400a804f00ca12a2073c60b2bb9019603d83f5018e011470f80c9187a019404dd6531d11019603d83f5018e01144748d6301d6004c342899f01360194416967d0a4635d4709406580f623a46b183f5018e011403280c8809f0a240738015002604a402780a50136495c075404f8c9a01ec0278685156a324c075404f8c9a01ec064868d035a1bec21f84c7035e013a094c49700f61a3c3438197008a25741fb9693156903d6254874124e64fba073c99301ce01ec70f88e906ca0d9c52a8015087e01144ae82af10263804328887681cf01ec064927300f623a41b2801509520fd415780c72cfa0394022864f002619443438bdb12ee0d1204ed2cd0121017e37b8f8a804f01ec01380c8805319540cb4027804e01ec4748437092e10ec2d580a7252a)) (q (ReplayFast.packedGroup 6 0x596c1a642fd8caa01f41fb96270982139441842eb80f6277406a81411442006c15480b911862a4cb728ae904be09845538aba82832b6c0a08ae5158e49ec3cd880f082a1be403d89dd03de118c72884850b0a081e456853905d64e8425a84e5286a081c17e83f70cae1322242c14115ca10542318e51158e1be403d89dd092e2b7c451806b092e03ac1b98371137a00a2231cd4702822b94563927b08c614e453b80150365118e3cd880f158e050457286f900f627740f78584882b05045728ad1082a13ec573441580f6050403c846309520244563848515ca2b44456885f094e2644b2986650c9a4c4c20a820688c701ec4ee814115ca2b4456386f9115a0e0419684fb10be228c57384a715be594c332864d098a4c4c54d8206828301ec4ee8ac703de118c5738a832bc2392c3cd87250281118e03d89dd158e1284568849b15be1444332866715c22abc1ff84631505144603d849b15be12842428ac713ba035403c801d0a222ba4add8aa08a2303540f792a5003a0534574879926a60f2c1d3801a890b0cb4242420785d6081c53b414189422b440a0849b15bd016603d805887030e0403d80eb00b312841e1809100b25afa1c0c0eb0a2201ec1c0843d28ea0f0c25487410b3a01642138425115e1182288c07b0a210e066cd83808a473a045c543818d1e17341c043c186e60db410083c08a2b250c343416582ca3f22288c86d01d5113e7d58a4c8893113c224828f2971141600f80a51025133e47380ea88ff4f641588477185650a4112856908fe089c5ff82a9099e07bc1c983cb0f261e1c282917323fa2414632825f26f914161128569278e25a4179890488ff4d4c23f44cfaada30ea23fcbab2abe2e4a23bc6550611118e06a8077066e05049ac871d0da24cca22ac5bd0bdd114639c81a2865f2e2c5d9832f17390de621f8991174d00ce4338622805b00cc72b8f21005a3eca01acd3b047a488c21e80351a7608f4015864b0d1d038659680c4806b488c2408d3b047a352c1bc92df00f600ac33a843d011a4cdc929886d1256054c0b194750a5616dc21384a90afe4ba4260845108aa00d421485d301c100d682580351f7911567da8035208d114601d80371f2a3e8c7cb8fa512123e7a1f8ca1709de28521bcc07b087a3d6c4368818847b3b2c7d98035208908463b5878700e1081e3518e3081ef1bccb5190c4815b03dc0e993bd06ba023c1ea831d063e0c5c0568af506ae01ec0d682110842125c2508e3708c63c6c4a288e901925b9c0158045047a063c1bc818101124e347f185d125620fc435787a70ffe155410382dd1cde3afc523807309e22b82103c207119d084657a835d0422126c623894500f23c6c0228fe284230d741af952e81ef4ef41ea831d0af60d741af80f71e1a125c24d952e815b0a7c056897c83234cdc0b081630206031437d8191132a09944c788b3132e0de40c082851efa521459a41918df6040c3a080c51b86591c1739087271a5864132802b24b61e843d6819108a2569423f842f18c612a20c8d0e92266091c8ef40c5808610f432580c4823711dc00d40c580f6115421e84a9099e10f499b81630026010c3a0872324e6031456a83c30422015c0468f5b16920fec2ce859f0e6a3f5c003811b061249cc0c882a91ea9064601c81910852356a0c8c7570dcd046e08d96170321140e184866a893b0c5c24e44f3a8ee1a3a267c043087a0fec2e6849488ab10f499b8e3d0b9a12540218455095b058c03d852a892b0c2c24a449d8106058c11c82a3129610342da449593061a3c498448186c23d1223dcfd707bf0f7c239c28d0c711156929842780ba109a21cc16b0026067c020893e88631d54480842f16cd107e0ad895e835310d40d444138d1e25ca207c4311311030621180c1265e5152206c083010a243a203c957003510165cc85a9168d0ff6013843e85c30b841848a1887c300fc78743db807a00ec9aa43bd840250ea03cd66100f23f6454143bb828a4dca1c0ce3d01d50cfe57c84ef1605013e4708bd3009e2fc2174c06124390b2e1658e27059d001e16a800705d10cee7758372841f320ca148d1a81572aa47af80aa8417033c7c54147828e2e920c1c51318d504b61de83b9077631ba070c5e91046142205ac3650be502ae5038a35066e2892045c08b0156082c7d740ab8116040c21e8043067202d42638183098251d419d89390b6e03840558ff0816b10f405a812d287e1332096c0b50672022c21e81031eb60ddc7f98ff1080a51dc19d40b58672022c262833b087a040c7ad84c50076172417d80b5025a0bec01d828d079a12ea096c2fb0206010c0968ff524960a0c8ab412d8e9a206c33d82410d623fcc9258b94816b13148e0912b113e1754417874b0e02504c2f5408b867210f405a84c50676083c26081031eb60a3c17d80352382227c8df882f025206543a784290e5a46d409681530115083e05a84c121c202d4107843d098a0cec05990dd12421ac400d868f1f86346445c93531599083e87084c108ee437205ac0b3087a040c7ad8339070251d42e6833b07b6436c87090df067e02d410790d687b751d42db82fb051e46ec44f810d017e18621c0d477087a0e0419d81031eb60f6c14790da87b71a3ca3a843d0b820f8430a828f21be3f0c84d8cdd135a175421490d7016a497486c847f0bf2) (q (ReplayFast.packedGroup 6 0x32f2005c695074202dc3ae800b04b502de390878b26be03ba005c2290436087434a83a10cba1e0441f86830c6a04ec73c837d0f1a1e1c3c487250f2221340ae80ef017a02dc147800b1ce651043ee88030bfa1544258851a82770af409d8e34803b07d4035807b0842105409192690dee01ec0fa8421082a02340359273096e0b4c23b8281028e2fd45028c5b1756092400e88a30f2606fc0698bdf0f0e0df45bf825f125d0a0623b86f70842105403585e70502288c4bf865d04921e5c41f94250d050b4606781bf25220a9a140c1ef1106392c06781bf0f2e1e6c3c981130eba1c943c3818104ba03bc140828b017a326c1be937d0d2a34ca091c2d524e607d403d8be9024611cc16885e709ea11f46628c9d0f2e1e6c3c9888307261d743928787019e09740778113050206049be8d2485a349cc6958ccf1912328c0f7839307961e5c3cd87930f021c943c3847f285203cc69a8225019e06fc34a92911209048e21084ef09f60b446428c9f0816296493d83930efe1e6c06781bf0382203c089812303020ac46938477152d0b86210927303ea01eca1d92b717d2109417084ef05a2217c29c930885c311cc03b80bd01de1c840a687810f3211f46958ccf191207bc18a93d9079634d4158865505c111f627a8cc503de392a239ca6109ea295a231c8ed135510569ed8f57262909f60e9892b04f9102e0f981f114690f4637c8e70876b192436343858ac649ba1c1d2f1045a1ba455883f700f90d4e01388b6869b11ccad2433384a2362a193c1d10c7d0c76331868c839701ec0e542fd81f64b4a15bc00f0a0908f669d823c8537192415b4295807e102a081c1032c8d07ae0f58352822f074c08b4025804a12e213ecd29022509ce0e9827c84df15fc199419d8a8606720ecd0651d31072e0e58f18815f26940574117838e045a0d1c26f034609440ec41b980f62e1c4fb8b890d9e2e5c5c581ef0de60ed458383d10a9a3d720d1cd792231050605c8a12826f02fc2034133817a02fc4f9412f825e40d2084c757021204dc97487350a7204cc5048b1917e205d40a08b3701aa126c5f14141a01e128c5cb413380061bbc064814113ce27fc50183b70c161a4c0ba8f1527ce1af444c81b910a6215c42a87810e761da40d1829502665c0417782e31c6a27e20a0c0030dde05045868b0f1626182c349827327ce1af442b83eb0e4a25ac07742738766128c5834141876e078c94388570282182c5e982a902ea2df40698b3682831bbc78a8eb109462e4209bc109000627545478a6703c61bbc1db81371e2a2a242ab8a830192279209bcaed0159042600180c902121404597410982a602447818ced1b0e2bcc803400397ae0bf458b80bf026e01ec1548a071702078c9d580d30e3e4a343b387c3103a000c0a9829b17ee182c1db854d052a1afc0d18b3708fa171c17d810928b1000e17e8b1700f6281c0f18bd7017e09cc0018bf3026e0aa45c093ab0e3a1f243b580c9151a0244664849b1e062f843058e6d277655540a08bf685fb000c9398bf28537000c5f9935b026d09ce00184a117e504de0018bf3026e49cc58b4137826e2ef20a0cbef08822eb42ac935c826f01ec0c780c917ae04dc5fb8a070172000c5f985632bfa2a342508091199258d40778eff0da21c7424d87c91e062f842359348826f01ec5038bd703de09cc3cd80b9075615349434003853615fc00189c917ee2c5c03d8a0700e3230c9f481bf11522022001c29b162e000c5f7807107623d0450c407180062fbc03d8a0717ae0a6c58b8549136a2ef444b876f0f1a04dc99182a91702034c0388bad2e02232a09bc00317de01ec5038bd705362c5c2a480b903ce04dc078871f251a068c7a08140826f01ec503857f01aa2f8424b9608800701ec5038bd705362c5c2a489b5177a02e40ba8003166e034c17e400385362c5c0ba807b140e2f5c2a489b5177a02e40f383b1073e28645d69323064e2a345d1813700060bf214dc31d05362ef41a68bf7075a4e4c2a38bd6869b28847dc8a07250a2fbc5de86f901d601ac1a6923517ad0d3629d8bd6863b15fc1968bd705362ef436a885f17ee14ec5f792310ac24c7214dc07b140e2f5c0f881f905522e0405e80d327561c740a6876b101a0c745fb96d117de14ec2c286d10536097c13093cf17590c76378959085fb0aa45c04141951a330c58b40b5a55e2ac2056c2fd016a2a840a08a8304320aa454980ad00f6277418e82111576098485881f928c2171218ec34d00350bf605680b515420e641d88abb003608469fb80cd289502b605a8aa1028201ec4ee8ae905fa084454183b304320e0c00d81f914420aa4035807b2b920c7447480ad04710c7603595c9047601ec24b81ad0c120a142528385112a0c740544383831e0d3605c80c91f61084657480b51542050403d89dd1506084474a82a924ae0ecc10c8fb10172006c0fc85c52b450bf603d807901220842175c6ab090508465418ae9016a5bfc550420784221c7205ac14100f627741038ad100f20bac57282a918ae02d4549849b0a7215942b1855715ce0e0c1df80d315be006c5748ae30c1e598c377869302ea03cc38e87ef026206649ea932c85d715fc2538acd06ca16ba103c4a115ca2a0c0a0807b13ba15fc0f8849715be0bac1b2835715ce394455786f505fa081c2c288070ed6) (ReplayFast.packedGroup 6 0x27f45408b0d27da2f0c5e081e101760354228420383f20aa400a85c5002a0a12038c54b00e107ae0f2853f1d2107163308630838732cc1d78b56838301ec522418389fe33ea0b1c605124d021e45d828f010d050627d8b6a81f7488488d80fb0282091c8a6901b038240e207dc183244203ec2148b49242103ee07d9039028201ec4fe80bd178103ee0a080fb178248840a084291b7a484207dd11b18d603ec8e294130d1e0bbc15540fb81f60504048816305f201bc7ab921e8307446c9048a75030631aca4086fb2389060e21792208283446c0a0843d241105069108141238a070c6358153002610840c19021038a12748a64141865a48841288140838710f453a808f229a488412384212412070c63541c58842091c0e1ce0705ea563a0e0c28b23e50506a09868f000504f6319867d082504e62a68896826f150486241118ad2006c03d80970ac631542ae8c530b4630cc50980c905522fec2b18c550ad2006c2ae8c5309d230a4350944b076a130c50c828509f603e4117825f18825bd4b728c4e812f101c09b8140812b0efc069813d038901be29c80ed00de025410193c7002607e49a996e9036615ec44586cd012e1924022821d0821025e9e383e705e62dba04ac07b01da01bc29c80970366387c15793c7173e04447db8969120a02541b580ea812b077c14b8095046e31b2088d3c7035a1a6c22584772bee0b4c4b483171209025e29c821d01d901be29c806f18ae03b403785390406013a037c1eb0a8e01ec00980ed0a720a040278a05177606040e0820704d20adc1d68a8b012e2eec37981ef10721e5c3cd87df0f0201ba04bc13502722da45f3406f8f9e1c94545865117760ee40f78903058e125c2688811099a594c5ef86871e860fdc49284ab17ce035432d8ba1088213740e180f309124f64a1493812776175c2008097022201bc10642c7a73a1432134c651065a0adc4c68268856f0054133420783d6151c14082b71792000c10395bd17910ade03d81eb0a8e0a045dd8a05092e21945ef41c18a7203b403d81eb0a8e0a040278bbb0de6004c52f81c10d221b5c62d936d105638c422082b7263a533c0fa8267111a04b443542b7977628142b6963b0f361f3c286849726922f7a0e0c28103d6151c52f807b17761bcc1dc8a0503de070415b963b0f2604c432d860b123e2c0215bc1eb050201ec2a38a5f17262eec50281ef056d070614081eb0a8e297c5c9807b009e2eec50281ef03820ade47582c70c16391a0e0c5471726281430586db17761bcc0f7963b16021e5c3c987810f0e02f49a8939705e20b940df81c106260dec5d082eb17550a0693980ec83d703b4939853901da013c0f58203830258ba0f5c87903d62a3c5fa8da309fe4e84001836b071d07ae5478bf51b4613fc25a80030ca21332076c0ed0dd607ac58c854104062c4a0f5c0ed0dd614e42a6854317e24ba40f58a8e84071cd4533850b056e128427b8b0c83d7142c14084f709422f32076c0ed0a720af46c940ed8a72080c29c8c570a720b8418a8543094203b40f58bb12bfa162453f84f7176d07ae0f280ed2bfa16240f58a8113aa2a1c05d8887038e126c9a18a85088203541ff9339090d07ae07695fd0d3e49bc0018501046903b650180bb0936280c5e395fd151201d45ee80d509ee03b45f2814d26b61e645dc83ab03d6032c001431585c22c5418a800309422c34afe850114cd0c561708b152c9a0e12170c5391bae0af634f86ca840f0af403d85390cea13ec5f48a0505c2364c6c88b15096a0eec5fa89cf01764c1ca1a815703a62eac297839f054e2dfc069820727550b8629c821c857b14e497442b796221624589428197e216245f54235979226bc2c48bc68453213c9479366822749cc5dd822900f6044c267807b24e628cc11480b3022632c403b80ef0e421d741408ccf0bce0cb4005825d043230ea089d273050208a40fa82af004e32f415e81cb022625644798cc518f2251c11a81610ef2052a11ad273045202cc03d843f07d625540d782b70a7215a41128cd12852182c11a8784857b07444314281802a08a64cb817d087249cc1148c3b132e05f4447800b196108a693981f5262a06cc2b4839d132e06046658c8f02fa14e40cf888f065a32c45dd822919a20b5434c8ccf157e560c96285e710a6215c41f87910d0613d4aa1865b198a12ac95c4229932e4adc062817d111e067c0fa9613032248b44ca421d80f606ccb7481af11d2358c955421b8a9a50641d78c2c82ef1a04001415da21a094c7c2413b810a3be4042804507f904b60098f928247296c5318a53003b0eb4537400b88420d641b38363065a07d403d82e100d6058404684150246002c27d840b003a324425b885f24f60b4c29c879b08ee02dc4078ca7285a328200ec07b06c60d9c0fa8415011a0d6400e8a35096e0b4c23b8cd307421a544628e60803b0d640fa807b082a02341b3832d10be14e400e84b705a611dc532853d14ba02de0c083ba803b0cb493d879b0e4a217c29c806b01de02cc0d9400b83ea01ac03d8421082a49cc0058a61199e328c0f7839307961e6c3928fdd01dd002e0fa806b00f6108420a812309a604b40469273003a2eec6478c790bce12dc16984772b063344005817102ee332c2af83ba801749cc4c0898500f628cc0c7800b04ba1d8439280ef017a))))) (q (q (q (ReplayFast.packedGroup 6 0x2324921890480d3131c43b802113460d9c70083c326f20d840da90cb06d20cb429c807b095233d41fd84930b3a118414d80690f9a0fc4232827b0cde0a043714069865a01a451b95c91c9901a65b983c705ee15e201ac02113460d841b3892a8043131c45389a3098e00541b08369098221dc34381c50cc600d421b843d07f20fdc95b9379021e01a401082ae821f29e46f8403593460d9c2638877006a0804939836106d222040dc80e1256e0e2c4e889c0806b01ec4d18367098e005401a965309820da4196853902a612a444081b90f9a0fc403b810f03ea4f341e1852b084d043e2b5850b2d4e34dc165810f1ee61f6c7b542dd9cd62e4a16bc5391a324d0c0a442d38d0a269474742cb9a6e1d52093c127186105fe596817f0f950b1e21f84a8856f142cae988f90a7e2c6215acfbf04a640d2155c9a721250a6655b941f0c750a2e2378f7e85134c7492782d680ab4e2c02a9334850f3bcc141c06128610a0605d8b2884fb029413e427f91fa58a43e5427d98a206b213dc66f1cc909e62628308842b0c5ca224107842a4c3413c827b0552041c52a426da20e44542378fba84d70dd41364269885a09aa132c08d09b21d040c6400f802e003ca65426186aa0d0212dc07b1d2a2b6c1a582a9159508de056852306920cf460d412180de5802034c01300d21c8c09042278026011455e420d850e1d520e8c3db208907369e381de8397120c91641678a8e48d20b2c6f10a8e4fca08acfb102ca4012088c8ff067e1c6c494410f9a6e0312084cbc1176227f45e688651785041e206894a8207017467a410191fa1a8459640ff808e4ab2071d287056902a642f8b14812b254c08380ff022a217c5a04063854623cc031408183a646aa023c1ff012a011c154807b01020a144a2828506d207fc0a28161064e385c14494ce810307fc1ae8363012a02040818101008e0aa41b4807b154602a40e8814502c225f428c86090892533c21a841701c502a603d801302ce29cc14080a92c621674160893509863cfa080c10101020d8c04a835d03fe0b74081c07b00a635b4046937882030204319809505520d8c1ae8369065a01ec50c8101171227dc5c18b790cba034c27d8b930206211434186ef2bfa2e5a081c07b13ee49cc58381e3017222f2080c36906c628640408633012a0aa41ae832d00f604045088c1917f21974069822702061a0c41d883d108e1dac3be881d0ec6212414c831104b21b5c12f827f04c20a0c1588c270d724be4626410386c60254080836914321bbc37a8c4d2bfa3122080c36906c628640408633008e0254154835d065a01ec0808a0d0cba040c34186ef0dea286cafe8a1682070d7403d8363141a0aa4505822703fe0cb441d88470efa1d8ca14825b142a01aca1d4101943218cc03b81090206096c3af88430d0619740804103821228643198225021e13ec0818bff24e62c6c14480b9076e0992087c07701a6089c08088450e4a217458f927309f6307a080c07b09ea1a0c60e865b020258c49f0410994321bbc37a81090206089c61195fd183d042637a86ef0da201dc12d875b0ed62124081cc032bfa2ffa040c10902060d8c04a82a906ba0da40ff807b01024de4a1d8007021d04260818363012a0aa41ae836903fe01ec47680c9039650ec1c68881021d040e03d927301920d8c04a82a906ba0da40ff807b020602060b0808d0101040e939836305520d7403d8103050a182424d825f13ee2de458388a51719040e0ff82a9110236b46a99273020657f44894103a4e601ec3ab8948808f0254154836306ba0da40ff807b001a003c0088239008e058402080430552020402982850b8a02c4628827905821b2c07181030222006c1d884308207118c173910b07be29ec146824705ea0a2c595901481c70a14058898f1ea612cc173910b168a091c1ef4081850a29d413e8007143219ec23d4047808e01140ff943b05520d7400682390022003c04a836306d201ec06488790102014c7318975041a3a7c70b83788103011c144804503fe50ec1ae809506c60da4528810e808f07fca1d82a906ba02541b480472bfa003c2548285078a37b413c4047808e07fc154835d001a08e4008809506c60da403d80e301024de49e681030212001c1344103801e15ac465872881030044154835d008e038c0ff943b06c60da497481b3099a020415b40e383fe50ec1b1835d06d2131c0298417279a0ada04ac09500fa0d8c1b481031e9e125c0ff81cd012a01f41b183690206038c15481ff02c20b0411b41db85ea0b9a081c1db010a040a0edc09506d20d7403e81ff087e191ca1d81670ce604fc361869f0c45040e04a836906ba01f432982a91bea038c0ff801302c2040c79f84c30555025621e83f701c60d8c25082a906ba0da40ff807b00264f3421b81db287604b495b8239012a3cfc15b4095898e1a944408097110a025215bc6091e8e29f44898de10ea90aaeb7a82810509038e1b184a105520d740ff807b00260aac1fc86fb019223a470f924b0f8e125c43c82cb04722af4438888101c50aae37d83fc850316446f68a7284d3025c442423794e60a12106c569040f5ba495541e786061e3a04acb07170627dc5c98b85171e2de40f3809483c3080c03d84a10122126c62b8757040e2d140f04207802a126c2508b5f08ca105c0d841e18a72) (ReplayFast.packedGroup 6 0x46e053843721ce043c2e985b9084220942f484c71d39043e08780e981d23ec2087c421086e439c087807b21da029c0628f1f0eaa00bc0ac811b21e61314875810d09aa3a1433687b70f661cbc383812b0a7e12ba08dc0a70b72031478f8755005e095486990ed008a18cc33d86b103524c2c266909d2182047c31783170f1e492c46682d5097e090426996751065043e05385d3018a3c7c26390f309821d5446890ea81eb43cc05380c51e3e1d5424a81a92616427494c90c081d302cc87681b3191a046a053c0a701663f5a053d00523de01ec05391cf008a492c6b440a7814e43bc052807b0192495c0c78f6f01ea1d52053cd6923dd027e8f7834d013e47bc196807b01d2048a04fc755021e473c8f78475200a018405390ef05de11c48f585c3065a12540ad840f09863dbc8f2809f132a4c6a091c10f239e1d5419690ef049e237a087d1ef021e0cb424a85cd248e0d32087d1ef018a3dbc21b91d7009a10843aa82c321dd03a60748d6881f30a7c11d827c81eb172c555900a81d3031c1ee40db97922ec46f38e4f272502ae05580e91ca602ac0fa80210552319c34540c78156008406380db01ea4b3434540f5815603a601a801505d9036e5df80aa818f01ec11081048157288403d8e95239a02ac99b8021092e10f40638fef1bd226ca063d337087a4e3421d807b1d2a47341578421003e023c9708e4501f207544858219053e05541f6408fa66e10f421d84210cea1a34333890b1586023c57b8b3e8157008451080e92d922052047c08f15460752044c1f118964a92010ca21055e01ec01a80211cce3a54772808928ae28844c98841092e134c19c80ab2996204c024805d087a031c9218fef121600d4210879f0f421bf406d912924ce46ca06dc03508422bdc20491b518fa3fb2055c0410209008601a80db03ea054c210899314420b540c7801f00f601ac0d7887d0a7215a42af8497021e03d40558c7f0042251a07ac3391dce03d2087c1131d160f4491a84e081eb217c284958301ea048c45181ef1a4621d468f40f5889e228c68140db806a10f400f89931ca2007c4c9808914420b1406d8f2f2639036e03d8911008239449258e1f102605cc54a8ba90531022604481f5144201ec00f806b02d22efc7a885dd0d1a03d44a380ab01b606bc2b4853907a248d463f40f588f2052a044ca2108f2023c0448305061606cc066853900f6007c03581d50e0a061c01095e08113016c77a40639966070c67c4035806a036c0319337259a03d40a1845310b203b4044809c81eb00cc01a813d050a4cdc966804300c6007c076868b01ea0c144cb8aff013a176c0dd810e827b00cc03d9631006a022499b92cd00c60274076410f860a2bfc622862909be14dcafb856b0995027623d842f0852228463e91f68113031401a80631c7a173453a830b027900d603d80410112491c7d688e9006a166c1a9408980f602243a093ee8113018c04e801501da1de4044933703ea010400f964900f65a4c212842f00c2358416640f58d16045c18240db80b6358c03d828500b60a7c3a0948680c723b4082405991b65212019c4f300664cdc00f801509521a3483089b70926067c02c4033803e4cdc18e868f071e01ec254801301b60234326803280b3016428e831d0d1e004c02c84570c890166455856a803f016400f4037859210a448e401fa55a1284175807b093603d41408091003e00dc4db8904806f4ab402d8ef514d203b200fc07b09420244100849b003e016c152829f0472036c479401f80f61284048849b24860804140808d01ea0bac9568063006e5b243289577003e127c4e2832f143e090c12884232289007e1418f2f22161f6400f842f05b2030a01bc0ed006e39f41418f2f02ed00de16a801f10fa31fa00fc9c5114200dc1418f2f085e1a04087801e85cb450c9039181204e42220fdc6ff085e0b22031c07b0942126c07a80910d1e07ec93982010e820164956806308be0a0417280ed114221f458480b901550a0603d84a10122080424d96492979018e03d84a101224ba424d80f50d1e49cc1008059255a16948db82af136e018c14082e59fde3b7c59089b119b90a0624d807b0942024410092e9255a0abc07a868f136e018c2d291b724e6016407689c511421d5c1288283050231fa031c5a50a4a018c1a241fb80b201ec250849b01ea4ab417285a5236e0bac73e83290c0e07ea175c4a1093601ec07a810485cb4ab402c807b0e8249cc9f7845f03f639f4082409d80f60272170c07b055e011c04842cb83ba4dd2156c29f18e10a6e05d8c008503050cb5f427ba9ce56aa076c9df18e6050c19680ed00d60b2c827807b050209ec0b481f52c6a0a6a076c2ad0502277c6398143065a4b6c14d82cb209e01ec13d80fd01da152449b42cb98e6277c0a1832d2d7d0a6e586835116ad0a0663989df02860cb4b5f8cb1196655a463989df196632c414082ad065a1a0471b848d02d62d246de828285030cb43d48e372ad109ee4fe83511485070e0e1938916ad071639a8cae836b078c0f78b40821f174c2ea913c80d3034c06a8c08806b0324733958680430f4491a401f8b7e1b92008c035003204fc1e192ab006a004426388770042268c1b386870cc2006470083c3027e007c00a83611e2201a424b810f0c3e15aa087c9a306ce00849bc836106d2)) (q (ReplayFast.packedGroup 6 0x32cc3338689186204e41f1891b10e632ba031c07b0792018c06d832d01a603dc44880ab1792290456c8b5500e6067c0a6879907960f4c1d3904f06b63122055c3c900f6034c07b889101b60cb424d8111023e05cc09b814d0f320f2c7258a3706b602aa09bc07b026e1c9c9528b4e826f061c6d5411f8222126c1e4807b01a603dc44880db065a047c333835b026e04e41e5879b0e4a05dc0c3807882ef36ac0ca413988962ce209bc3c900f622443938b4f164a4a940a687990796112c1bf411f81b603dc1e489d706e504461e4807b01a603dc44880db13da28e4088811f14861bdc9d883ef147d047e4ed832d0792199c1ad8a11074e0f2c3cd873b0676112c34f8a29147e150c1cd41119472276c4f68a45109e15343cd811f0e7628fc088866706b628441cd92711451044651f89db1486162427c8a3c81ef034c06d832d00f60d8409b849b01ee27b451c8a3b14861d643cd87912bfa291415f8735147d03de09b95fd01a604dc1e480db06b228dc19681ef07961e6c03d849b06c21c9408886f7016e05dc31b81ef25d21cd429c80f716a604e466c4177964a04e4620413781b60d641b080d3065a018c03d8a4116aa33e46248759074e1e6c09b8cfb0272336a09bc06301a62d5406d836106b231241d38cf9065a1d643cd813719e601ec5208cdb1b2e225a09bc55d0579034e0bb927300c6036c66d836119f20cb403d8a4103de392c3cd8725093205dc939806301b60d64624818319b604dc67d8211192a0e441b08cf9065a01ec52081ef1c961e4c3c3879b0e4a07d406780d311e630340c08cf30d3202f416880ef063e01ac0ef82732d6a4da209bd27306c233e4196807b148207bc7258795103a0d6462483c9209e07d41d48637026e33cc13381810166082c479418380f6018c0bb927314820f2406d8361209e050c1968ce5114601ac955417780c649cc66d806324e62f2403d8a4115b201cc13180db065a0f240c18373189258ac67d81772885060e0319273179201ec5208ad900e6098c06d832d06b633e472581778f361c9405e80ee82e701ec03c8cd51d82337a06dc0db177e10ca06dc3c9030619d407686f702e6018c03d8433270a05dc15881ef1c961e4c3c380db16aa07bc66d80bb1f1606fc10d8cfb089606b464a8691072a360a06dc49b01b5067e5aa8dab19b506569528cd4830f0a6c56980731785060e0b9807b03061a34521418382e6018c0c1868d19f1060e939818281570f2407680aa830707bc0b980630792060c0c380ed19f22d5c24d8111015605342258799192e0e541e5418782e61a320c1c68d0286060a0b9c06300f6199c219814302ee05cc0c1d6bf19f105de0a196bf148105ce2198bbf0792199c076806303de05cc725849b0f36336c5aa87251b5601ac0b541738866036e0a196bf095102ae03d8003148633f49768ec119cd018e05580630286496406d40ab8866018e03182090156217c29c8063079201ec0b9817703060d642bf844b035a2ce434f8f0913c1060e0f986f901560f4c3cd880f10be018c2bf940913a621cc0f5854919b105de10881772c4e0dca0bbc1ad0d36050c955808d10f6406c0d941738156217c29c93c700c5036e055885f0a72018c9e396c90a724ddc0d6869f1e1209bc70588b50ca60e0426840ab87920cb4b6480ec80c7018c055814301b60cb492c40db815601ec37c80b70afe1b540b9842500c602ac0a192ab00f61be405b885f0a7a14e436a8e371b7a47f466c40ab80f61be405b857f079202ac07686d5159902ae1e4866701560cb441087c0815701ec37c80b710be1b5429e8cd900f61be405b86d50afe4e84785406380f61be405b93a50afe0f2406d8063015629ac1a786d51901018e03d86f9016e4e942bf83c901da018c42f84f1122e4e845a840ab82e60cb400a807b0df202dc9d2857f01565b240bb40ab865a02ac44441778792036c19b8b3082e7005403d86f9016e15fc1e4885f0a7205cc8fe809482e7217c29e86d519b102de05b8a4482232d5c66e829b19cd02de05b8bcd03de0f2466f817315ba2b3c03983d311461e6c6748725093636ac0bb811116b233dc33284b52806157c2468dc682e702dc5e68173065a0d0c0198669189905ce66f80b7002a07bc1e9879b0e4a05cc67d817710be33dc1338c2e82e7126c9398ce905362d6205bc3c901da05cc05b8cf724e605de66f949d19f502de0b98cfd079203b49398cfb02b2217c47a8539016d05ce66f81ef079203b41e9879b0e4a2d6414d8ce902e6126c617417383de337c1e480ed07a61e6c5ac8967112d03c603480f082d316fc2dc90f082cb15a4365415999fa060c56e415583e206d49398cb0827b32d4659807b145a03b465881f10dde13c404a8cad02aa04f4b778cf10d2602cc1338cae82ab14e4a058fc482973f1409ed329274d04ae51c860b1489048e05e8164823f07940db8229075e11bc9cf411b856a3c0a087c291032a4e4a07ac30d03f903a687880c51e3e047c07a84c7021e03d42e6924701d103d608d90eb014e43cc30a80c51e3e1d5407a810d0356439a08dc11b098a03d208fc435014d046e26290e7014e16e40628f1f0eaa00bc12a90d302b21304876842b021e43cc75286cd26161ac40d48cfd21822b7484e86690f1d043e08d810f018a10dc87380a71e3e1ed474284c121d5) (q (ReplayFast.packedGroup 6 0x522c14240058eaa029c04880c523ce043401e816923a243c401f842f07e61e843d187650dfa1dcc3e98701017e02548ec85d3018213548be840909620c0c31282150a1e00142ca951d052e09ac8b040bf814e03148e8842f02d202d689c9619296d025694c922d01ea45f201ec7550122031405391e7021a4694340815b012a43942de803d08aa427421783f30f4e1fa4961850721ce134c7c740958b7e094420f40918892024416a8f1f0eaa0bec7b9807b1c3e0b8c7a49577012a50fcab880088123018c04880951ee22cbc57a824500f602447b88f1f12ba51fc7b28f6908ce1b2204ac0a71e3e16fc03d842100c6125c0138f670ba602d404885ed104e1d444bc80951ec902d678f80b51ee60bec3aa40b585aa3dc478f8015014e15dc1608659251217347b48f6508ce00fc10c8950812b257457a4091849e57247b8844901f234f2032c69d00262ac432986e101221b0c10e869f012a195408080a70c92052433b867f00f6032434e80131562174435086af065a1a44032844f1d16006c1dc824901721e4c80381310b7217dc306882911263b4406a861080cb03240328dc1200e11ac14292c71ffd025632a86c3043a040403d80c90d3a004c55886530c921a84370900323da025405a846f23ba4b1c14240b5889e02e400d4095802602469f08ee925e212a2043c17908b62142036c1330eae02f405f835113d5019e03680eb00ce1924033865500f601b49668e950552018c04386a1275a0a12043c07b00da4b3474a8ee501220f5c0e382a900ce4ab403186cb05961ca496492d72aee10f4261810504b63cbc144406d80ce011c15483d50caa018c14280b100da38440ef81cd2482131c2b1931d1ca2190c885406da61a09dc18c955080d322ec04388dc80cf0aa4a2580631b661b1a031c06300f64d1a031c05500f6018c064406589e205ba031c9692dd21b3403d80cd26a60054365869f039a4a049e388e900c607e4113865505521bec015832b277a124c16340638d9a1b2c35081cd14e2033400a8013055e589c05a802a80ab01ec07580c7019100ae1b7804706d9002603d80630012126c0158065255a08141ab835f00aa339c6218ad309f23384939885b27422d3c6748ac119c501560328009255a0d7c154807b00c600ac02a80ad00f2337451c8c0703d24a9438e87c909f24e2c7ba8cd680ab019400492ad06ae01ec031802b00aa2a7c033849b055201ec5408069049a029c1d983b115ba4d4c393406980f6276c05e8a91266a58843b784430e4a2b5c07881e30ab61c9a033ca9f00f6276c54092ad065a02f410c80ef0e421d7412b822500cd01560328009255a0d5c03d80630056024402a8069142201b452293530192263c4f683b11ded01b630583b31ee101a69568357142227f410c806926a6291409583b321e101a64fe92ad06ae284410c80c9131e25ec393405580ca0024956835f0552126c18681e900d2000c5bd8055017a03c202ac71d0ed61f2427c805480d307a4004849b00ca0aa403492ad06be0d5c03d8063005601cc079871d0ed6019c1129669266a303c27c8e371815019e10292ad055201ec04895dd00f6024426d807b0122126c47480c9202e0c647158d3c80cb01ec03180090056024424d8cab176228b4562807301aa0554079871d0ed601b404a87ef195203440338cb500ca182c7954067a6a62d0403381270676067434f8cae80cb091caee806524860182068cca91e7a182c2248d21196902561129335180a0a7c57a406d80f6018c004802b0be5019e32a8f41289632bc6088e5d191500ae24d80ff145a32a465580ff02aa49cc5a080bb18021c743f795fd01fe49cc5a08cb5057e0712004c02b00120cb427680ed03fe050c01a816c805701ec004832d0be5009603d89fd161a01c45e44009812a018c03d8009176228b46588025158a01cc27f8cb32c5632d43788167195100960318009196213b4659956700c6002404a8bbf06b230c40a184ed01a6322c1cc8cb3209e01ec5168155196200944ac8181195e1a64015814b196900ae0318181195e1a640be817b02e219c45df835918620e645d8821900f628b40aa896f12da08b42c08e0b044a084c03385b7005632a405e853b246a5bbc2c28c5d00da03444058807088e1d743c3825906f6178c15d82b90e1100963388cb101ee0abc0d682a30d36009443d40f7819e055465a81231951034e61882110c2e58dc067813c801302540f680d3012a50249278e37029e19c443f81f91bca00246ff84910951034eb56809581a613b404a80d306be10ca069c0d300f6025406d8ad9179229040398b55033e1c843988091017203dc1ab892c81ef01ec5208ad900e62d54b578c4902be0ec40de819a81a702540698b572b2e036e02392cc81a701ec06989bf01a6025403d80b9281258242f993a106ae24f41d880db01de1c7c946844515922b5a06dc07b00e6069497640d3812a011c055c03501d502560318cb1168202ac04a814d101a036c82780d281b7018c9f488e31969034e65990c72ad24e84657409580c62d0403d80d300d602ac6588a2d195202ec80681bf09da413c8fd809506b22bc204ac0ab256a01ec04a827b15e1034e03d80d3145902ae03d8063168228b45d88ac500e602ac069cdab195102ae0318ac5168232c438f814d251a20349f484ff196a) (ReplayFast.packedGroup 6 0x13b463a80cb045619d424b8cb7145e32f421081f100d610f421d92a511621c8465c875d0f021fc403a821906624f6412e82b1167e0b7a065c0b3018a2ecc2768c75092e32dc5178cbd03e2032c035843b254a22c43908cb90f0250a419683310d1e194403a40cb816603142768c75145e32f400a8497196e03ac19680cb197250a43c28725285602e4076cf610035032e05980c5176603ac1b3807509da051406592f10cca5ad4437958101da34444f440ed818a00540598539022e2eba074ccc11caa4ea465d40c5945e03146a38cc1197a03a4038c071003503a6059800b01f503167308cbc816702cc02f8a2f197a07c424b8cb7254a05344069607015a28bc27f8cbf0cca07c4343868d01961944660836b285a4e8465d40b3815a32f427e8ca880eb02cc03a80e9186a125c06240e9827a03a40768c3e81d3351c07440ed81aa30cc03a8c3b027a02cc54e81e9024503a603a8c3b01662a7427f8a18818b03b46184075827a02cc54e81e9094230c403a849b186a30cc27b92a5186e1c7438f87ef251a03146a39653071e30fc4cf9273164602ec61c854d2b1a1aac61240c581662a742508c310a022862059c0b3018a126c61a40c5827a02cc9398b2301d230cc062871d0fde1cd461c40b381d230fc09e8c3b016601c459140e9abfa30ec08e8c3101d2044a08ecc3b1a8e13ec50c41138afe02cc591813d092e30cc61a80bb0a920354b7740b3822630c40d78569023a14e40598113186230ec0ce813d187e4e9c406814d2856125c61a411d82263d84618411785da3aa2089c04101f7031c0b540ed987613f454e40e98dea1bc450c8d47187d03960ef818281bf402405381290ea9034e074960c819b253c0f340c583c60a6a052c1c9064d026e07d8f9081031abc08e405f9a8228ba02ec25304d100760058497027607d40b3937906ce0d6419683091ec2029443c8905027607d40b38f61014a02cc158805d035e14e49bc812d2d6a49cc11285b527f61a44040885f003a031402f8d350136345202fce4b00be1e5c06a8781041d031606680f70137182c1e7401d83de0334226811f003a03da040d2ab026a49cc08983d10102070c0f884f101a502062c2880b101a1e040a6830f01da300463b405d80c63d82020c4210017002c00a85192556002c00a8997030222cc0fa92150ada0104008962b24e630f4254809b0d0a0b4c261899f2572124c9589478801701740059273065a010429c80472c0207d404081b5034e12a41ac82af01ca25642128879134239dc68395c92bba26e40a8408180ba002c4cb9273116607d498a84a906b2010429c8047065a58041428609258e045c1568b351692031423b8080818b0cb417381912be902060058c9880bb01040fa808100ba018c0d38679018a04fc0a2841d0b36169c7a792471d110316040805d24e612a4020849112c9017604080410a72011c93981f5242a4c544598519279a01ac02e8b4900564bdc06280df250622040b2904f0272312491a8c4082cb271c50c90630bce09fc05340df83ea3864552841d0b4e37fa062c4c329de2a941d14081a4e612a406280df132e02042ce9475256d037e062927309520fd414e40c5808e0db493984a903ea03144cb9215116605f404084930c0605941608e371e6103160a192730952010402380df12c901060d98063008e05fc00581f527b632641ac82d52796029c0b4930903021d54b7481b3031e054c9558041018a052c80d86232dea51cc47b90e5225e409c8bb417f808e07540bf930883ab06cc1038041018a1d1c00a81cc837b10d4191415f82be2e640ea81bc826f262c4d841118266006c05c80f481a307940318db9026e079403380d1074a154c0af83cb0f361cec08885390aba03dc9a6844c8223044415e844c8223019c36680d10aa6192408886f707de03da0f2c0cd026e03cc10c83b303ca43c20f3c0e921c9079630580f683b33e0421e828282e318843548232823705c4728931d053202f4305811a83832b745e68073038107560f7855283a30f8414a81d0839b002401541c780c23e34215920c80f701ec6e0406d80f601b205bc07b016d004e0098502838b01ec132410980f604220e1c07b081506fe0098382826701ec09941bd80f6101204bc07b012d00e603d8038837701ec41a41b780f6405a0dac07b1ead06ae03d82a08353004c0ec41a580f640ba046c07b0119067e03d8402833b01ec4cc419b80f623ba0c2c0130309065603d8c60830f01ec3ab418380262ac20bdc07b128905de03d88e880f301ec03c417380f63e620b8c07b122105be0098bfc82db01ec4bf41678026226a0afc07b0b51056e009845882ab004c3a9414b80f658c20a4c0130e4504f603d8a0e827301ec508413780f6285a098c07b140104ae03d89fe824f01ec4fd411f80f6294a088c07b14c1043603d89fc821701ec51c40f980f6296207bc07b149503d603d8a4c81e701ec50240f180f6284a076c07b1439034e03d8a3081a301ec51940cd80f6298a064c07b149103065968090817f0244053825301d102d646c9408812b0adc5f888f917d900fe1c38418807b505429a4005812200148788755007a029c06291d10666469201ec0a7018a05a48e890f1007e10bc1f987a30e0202d487880c523a201ec0f3805b22fa0b8c08585131cb2054c0c782fd1d2a)))) (q (q (ReplayFast.packedGroup 6 0x9e17080150066061c196933725d214e40238021003634bc013801300860eac01d829f032100ee00081fa80670054196933725d214e40238021003634bc013849b02c2004c021800d00022284a5e89a909ce147c1d583cb0f361cec94381a102ea0322013c01b1642042c1d580e2802700d400984a924a6015c213805b266e252c02380591209004e00f82e1266e0004013823d24a6015c00f894b25d203fc9c6805b0296054c046881302c606b40098685098600cc59081cd05aa00ecaf881148077582c6ef931b205a3d647e7403380020272009d33724a6015c00f894b00b602344098163035a080407f80270b9e1cd49298057266e252c02d808d038a585c55981550025009e929805700b6023499b864b00660aa440980270952007cafe873512960384b0b8308804f00cc929805b02964cdc000967d004e00ec2568b2106ed00ce71e859d0c96494c02d933705fe05240a5800100920114254842708c2009c25688af03460ddc0198381011619f403b81a48093494c01d842709520116170801e807738f42ce864b24a6016c99b82ff0292052c000845f08c2126c45784ad0066022c1c080271e6a068c33e8195028213bc05d80f8804f4cdc25680330c9600040018187026d005699b800b018d000602a86fb0001001e65a8cfb0df202da000c00707fa00040758063002a011402682a9009200ec24d83d51cd205dc11c8027004609f471584e308ba12444c8815901ce5702024c04d055203ac00a800707fa00041ab800913220f540bb805d009206dc18c405d8936124418c80b4809b03ac00a800707fa00041b8804b88d20022024cd391aad011600a800707fa000401d849b159900ee00383fd1efa39a2017c35b1be1001e0758e6924e6001c000829d13720284482802f017e0054075802f053a028c4dc806306e20c5c1c38aad02da01cc57a402f937200544b192e1098e01bcb7340079cd201140fc817b2dd2159473480eb008a07e40bd82a9014a26e400a8001000e009e70b9608800f39a40fc80eb02ee089c14e80a1000e01140bd82a9014a26e40c7842115ea08341a38e1700960492000c0eb0232000425080eb01fa011c03183fd256e009a000c4a101d603f41ac8063000206bc1fe92b72a5237ac02880451c8249fca8d8185119a09e2000c00102463ce2013c04506b2131c00e83091bd615ac08980930c5a2332000c421012203ac07e835906ce0b540a98003004e0004017803b1e563c8c78385b91afa209439683fd0cf640a479684c71e4d00ee0138421009a00ec024404d851a3c4a024c5bf0e8620bc3a587011afa17b479b85d1023900be00080911f1a0a3479440018942009c210809101d603f416a804702a6000402491172202412c026802f00fe1c5438c872b0f56017405383f321f5029e82582d502a60cb481495f522260184263801d1c8101769c686ed098e40a4889404985aa018c018804905b61c4c3a584bb04460c0c4b095d1137225d40a34049851a4832000c02701d603f4210835905aa054c05380310b7e017441787430e9e1d2c39687170e0201fc2f680490ba208fc0009056814f009c07580fd06ce000c21080a703a200bc823904d0ba616e433d85ed18d6207c26286fd1d0a4122053c027084203ac07e835905aa054c0539047220616e457790a1023a17442f688250e5a1c5c000807e823b3d4411f92ab2a51029e6f187110e321bf4413945d1afa4e3436085b9098a5c0a048c15301fa0b5404880a7023a10840b48755005e047c5778027024644c402e909c824703ac07e80471cd205dc0fa801d2d6a089c34b411f823a02fc1fe411d81d604660058e68819b03340488253014d044e720957281fb00540758047111a39a2059c435016503ee776846f1e49005e058805f002e26a420d8c510b36308200bc00d002e0c1a034c67b00d103b6261807c81d3267c16040cb9a8e2cb2062c201077a58ca05cc4c7287e0202045c08b01d502ce0598eff1dfa11ac78140b3842e0a2c3f9408180c204bc174846d242d01de05d8b5680eb042c66e86f701f9017e0de82828043008404080ad25d2126c29c8cb700be1cd465d405f80ea32a402f8cb907fe28bc06a8bb300ee0084939801b1a5e4a9438e87c909161b740ba851709ae0662040c0751952017c27b8cb880bf00842c480c500be1c7c9469273198232ec0598a2e80bf008402f92730035017e0408a2f00be02e40778a2e818b02040568021094232a46a38501197d02ce00d8b4b02ea597a040c021077a01d4afe8cc124e6006c2c48b4b197628bc040849b11e102060ba84ab2a421fe439e965e80eb1284010c0cb197e461c06280b300424adc5178cbd019632fc37a8497196e03540a296b5003601d405c96ee80eb14e49b98118804301d40628a2f197a0084a4180cb0166125c65b81f100d610f421d8085254a00a40a68e8b198220340ad8081274d00860598075018a32f40658cbf0dea125c65b8a2f03e205ac745806b087600840a292a5003622bc0a68cbb101a431a03accbd019632fc37a80b3018a125c65b8a2f03e201d4035843b254a0534745880d028a382c2c288af06da031c08c407581d6032c059888d003632fc8c380cb005601d40598cbd018a06fc9d080e8819702cc062801501da2ecc07d80cb044a28bc00a80b9110903ee05980c51766) (ReplayFast.packedGroup 6 0x7c0238021065a000424b84a1179e2f54afa80d50df2022429c8f8b00d63aa40c34019803e011c1968007000237348858019001a12844d581db05b9006600080070022007c02380190c920cd41734019800e00041918283271a054c02f802d15de004400f8047065a00ac44681cd0286128401180350002001c428801f0d2e0c7c0bc95808023001c000805d003200440188287050601141f44031803e011c02e8011111a00ac0208019000e000401880431f020134030807700c601ee237809a80ef001c0008f8100db19ec08840619dde3c1418b867b2d6e2862026c001000e3e0400f832d0006008c33d8f04806300c400f801100560c3400c805d02a6001c000804d00c21efc91095dd062e466475a82aa809b00c400f804700ba0044446802b0032001c000824d04a612f418b804d022219ec031805b88de446a026c001160a17fc50c4031803e011c02e8011111a010400c8153065a00040018023025e07dc58284350cf600c40e684371616408a008c0410032017400f8047065a001c0008877009a00440408ea90d8a030421a806d00b610dc090405b80ba0064020804d000e000400880810d823aa433a801f008e0cb4036806f05ba016c10f826c80db21dc36280070002094c59680d280b7007c0238153065a0004037923b00464072026d653003e011c0a9832d000e0004143802d271a0a0c1f4832300be23ec0908aef0d2e3b62020c01900ba007c0238153000e000497483c100220a0c1f489ab22160c8c02f81ce8033017400f804702a6000400c857f0936128497480c50402488c9bc83c10022264418c86751882035c7a54019800200642548f61003212a402e801f008201f400f8047009a006c1968d47017e2f5466695f48083006c00c84a9003e011c010805d005601044de822f074e02fc4b84041803e065c00cc05d003e011c003849700164de495b84930032016c0e68425008238642608dc90d9a3ab202dc01f0016011c1968007002221dc0e586c50a6a01b200cc00700ba4de4249801f092e002c023832d00b60d8402686870a2a198400c82cf09a214e46a28cef1fc1016e00f8497008e016c0e6406d80a2256a031c15d24310176006843d001a01f400f405baae2010600f805b00560dac020804c80b7126c00f805b00820d8462c8c171be6109202dc49b003e02b419d8b71159a13f443b964d1c6619340b8839680b3011c1574057887a003202ac0010c11014e000806b0c1101366a38c58809302b403c84a10375011633d8002803f007c0754043800203ec795403d9a0603dc68a8bd501aa0d44022403380364e940198bd906a23462019c01b10be16c40cf80891a09007e01e82af001a10f4063806b000e000401d829f003e010c17388ab1e5e258200fc001020a097c01e80c7003e00cc45589930352032c13883cd0e6d00ce063801b007a007c0008c7f1cfa0c94afb8d1d144e027c019824b1f91010e0008fef03b21a040018133049600d201ec00d0876007c01e80430092036c1308e371ca101260008104808700f4000804301b6023a021d6cb1326036c11b403d8552019c006843d018e007c035800700023fbc0ec88510ad6010c346868f20ca4aec01e8ab50312062c13a404380021a040018251221500d67e68fd308ce3f2a013c1211781008e0378013122a02ec054401598be368c77d806f0f05001e000828501620aa401380232486125c00692c7290a1aac24d947f0fca06b40558035133e1994021944b002a3c2c00380e71a9d00560068579051e577400a8efa8087003400583671642061c04b82190af100d601a800b1642044427d807b0b1900d6a978370804f009c9214033830e01b408883510041008e9218023004f125c006902a8047008c9218497001a51fc000802708ca2f02011c0232486125c006802780021f94442402381620aa40379243092e126cb009243092e0056037800d00020f94921947f0936008c00980bd08c9004e093885f01e5003601a82ff001a370c99b808d05fe00540098043004e12a4019800d0092011c010801b065a01ac02a885f0a72109426584d11c6e3ab432a802a809316844a58dc3015e22c43428f30801b00cc01384a9266e011c00a8013008600340468049009a12046a585151cee014c3248c8118b2064421881b8809b012499b80470066008400a801b004e0cb40358055009a217a02ac0211a2a03dc37b9634809b14e499b8033002a009c25481610026010c21284cb09d6137c75680e509a1012699b80470066008400a801b004e12a4196806b0926033c0e985a1008a217c3bf93a505ae13ec08540459a2a220c07b4033800200540098043008a26ac8858851004e12a499b8153011a0a0c0248429085e00cc248894b009a062c29385210206493c552858301860b9481385b2809b4cdc00080150026010c0228027095212444a58851001a0bfc046856b031a112c6f78fa1128600aa024c0150026010c022802709524cdc02380091cee00048858283065a37341ec9600808b4cdc01384a9091e252c02380150026003402c80af12ee2412013c00109363b5c99b80150026126c013894b035600ee0008284804f000401380150026010c14182e1093600340e9803b085210bc01996691352058c153403b804e4cdc02380150026010c00082e72bfa254a019c0010641)) (q (ReplayFast.packedGroup 6 0xa8c176894b005238a2007c0010022007c002800906ce003c17681108023003c000800700060a1c0088005003e0024023801d00060d9c05f80131bde2cf2009c01f000a00241b380471181004600f800500120d9c250800f0002001c0018287086e10840a983031ec2004c3e284c7098a0042009c6550009003e00780090942108400f800506b2011c16a8007000200640358057002607641738851221608f4181874300464094a2281d703ba0a7c714803e8047001c0008a7b221500660008003003e001400483590c11005e0018007000219ec031801704a6016c7e04017800201ec7824013800e0004035805703b219ec1f4400f801200047b04003803e00140048367008e0cb4001800f092e128400b806f002602f4009801917be0acc5dd40198dea217cb7780d51769005e007802d0011003e00f800500120d9c001800d001e13d427d801717aa0ef45e84017801e002400f800b001a00141b38047065a001c000805f002e126c0118019025e10d4026401780120014000800d001e007c1b3800309ea002c25480c5077a11944f18130801f002400f800b000a0d9c0018047065a2f04013810d17622c3424d86f7017608c45e14009800a007c0048025002e128424d8d4b001e001c000802b00be00640d8846524e6061a015c005003e00241b28025002e128424d8d4702110096002801f00120d9400b84a10936352c007800700020a1c328887703623df40128465070a254c05f4025803e00240028017094200040078d4b0ca221dc00a802f053e126c7be81b1006e2c8200bc005003e00241ad8d4b001e001c00b84a91cee005400b8005003e00241b28d4b001e0cb400380010a1a0484b29801900bd005e002801f00120d94157829706b6352c33a800f065a0004210844908f6182414285f100de11e440f8013247202f4a868f528013003c00f800914aa0aa4002801f1a5a51140068421000e000403581d905aa015c8858ecb0e8629ea004c00f000a000400484a1002e01bc98e8003004a11e40ab89190592130c0344025800a007c00484a1002e4c74001842105aa0004142844908f619ec53a83030caa3d34911837107aa0aa42e2818703ee3d4c08a8aef09fe28aa00bc00f002a001423c803a8013003c00280070002005c2549609002a11e473b83e50011005e0078007000215fc24d801724e6009402f801916e6071c0368464804b003c00f800700020024590837100ce0aa401282871a9a221200bc49b2cd2003c0028001002a275c224847b002e10d41548108802f001424d9669001e0054000828513ae49cc2bf8017004b08d45bd8bcd178622745864015800e0004aee888508de0a3c689400f815a00140078079094200e432896531df601cc0b9400f803e00040078a550891003e00f80050002019c1ea82a906ca0d5c1428449288a003400784a1020e09d497085f5262a015c00d807d06065a9c11e890d0ad601447c48193076e0372002c01f0002001400a8067055200c414280250892003c0838c5101d2015c03e4025802a00c42508025000a007c01c835f005500e605681bb09fe4b8403980f48057005401884a1000a009405681bb00ce007c015805302562f641018070806300140128001001a01e42244025803e00540028001004a1284006844908f610d400481cd0c120782012c031002a003400f8067000a0004224847b086a00240e681c10c12080c0124031806210f400a82a900620014003800100d60764210801f05ce442c21d8ecb13560bd43a180391bea29ea01cc35f1c6e18aa018c015003e019c0028007000200c4173828710a2244c101802b023603b492740318842005400f8067000200c40158039040601bc0c3891320063ec426380de80730154018c01500ce001400f800106be26f408d4015800a007c1968a5506e60dac3338f430c661924157833b0d2200c42e684c5249e00e402084a1086e3ccc0b787cb017e0052020c019001100e600f800506d60dcc7a186490062131492784c714aa00e45b88079267a0302018c0310942007c002837306761a441b58f430c9218cc52a832d000e000401c828710a20cd4261924f002900e6250801f000a0dcc1b58f430c9229541968001004200e422480ad1e86192400f832d009201cc42f81732742066a01ccefb2bea053c5b4804e8063007c002836b14aa012a00cc4c7000e000405980b88023001c000808104da094c7c3809901b23de2002c011000a007c02380070032003400584c5256e131c29892e9006200e459680511b9100660088005003e011c003800109423d8400c92b70062131c59684c5017e14c40c38095200500c60088005003e011c03295d6803310f4002c011003e011c003800100320014143800d010a020c24b804105ce3d8459680cb020223f4043802b06360e22002c031001a007c0b088630086006c018801f00d6011c010801107560012021c01f008e00c400684a102be006c000823d00d6008400c832d00860eac1e5879b0f2a1c943b380ef01e2034410c85b1052617ec7d9404380620034250801f008e0044319832d012e00840af83a507961e5c3bd801b0b1a0a3c08783008083016400f40318032007c0238001055e00c453c95dc8063006400f8047055e0004142829f0a59006600f8001003200b4006800b1782061c5af402d8256) (q (ReplayFast.packedGroup 3 0x31400a8005050e02fc2638013002e071c4a94005802a004400492e90a72003c00683bd003e002c001800506ce011c010801b00ea033476283af09ea343200ac0092bfa0046004801f001e002c0068003000a0d640238007095239dcae480111bde005460b4011800e007c002800906b2003c2548e77001600340018367008e0054010801b1d8a3f541d784fb1a2d003e001801f000a00241ac80010c1210f4035801f0012011c00780210942125c0028367065a000401e885f0a72045c0148032801f000c0038001002201ac02b81d92216091c00780350002001c24b801f000a0024250801100ae21441ac944503ae) (ReplayFast.packedGroup 0 0x2400f800f001600340018047000e0004008849b25d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34272 : (runProg 6 (evenMask 217) (s34272,get4 s34272 0) p34272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h74 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R Z6986 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),(R Z4778 u84 84),(R Z7757 u118 118),(R u79 Z791 79)⟩,⟨Z1783,Z5429,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z172,(R Z4014 u102 102),(R (R (R Z7126 u74 74) u94 94) u118 118),Z172⟩,⟨(R u22 Z1082 22),(R Z4927 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1989,(R Z5623 u102 102),Z1989,Z1989⟩,⟨(R u44 Z3091 44),(R Z6512 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4238 u84 84),(R (R Z7262 u82 82) u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1314,Z5052,Z1314,Z1314⟩,⟨(R u44 Z2262 44),(R Z5791 u102 102),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3320,(R Z6728 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),Z4537,(R Z7595 u118 118),(R u79 Z648 79)⟩,⟨Z1491,(R Z5220 u84 84),Z1491,Z1491⟩,⟨(R u44 Z2466 44),(R Z6024 u118 118),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3575,(R Z6860 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7007 u118 118),(R u65 Z29 65)⟩,⟨(R u22 Z882 22),Z4832,(R (R Z7852 u116 116) u118 118),(R u22 Z882 22)⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨(R u113 Z2943 113),(R Z6231 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R Z7179 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z4970 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5700,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u127 Z3154 127),(R Z6559 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4356,(R Z7305 u118 118),(R Z455 u74 74)⟩,⟨Z1377,Z5103,Z1377,Z1377⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3394,(R Z6754 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z4592 u102 102),(R Z7639 u94 94),Z695⟩,⟨(R u22 Z1509 22),(R Z5243 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3632,(R Z6893 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R (R Z7041 u74 74) u82 82),(R u65 Z62 65)⟩,⟨Z969,Z4864,Z969,Z969⟩,⟨Z1871,(R Z5542 u102 102),Z1871,Z1871⟩,⟨(R Z2991 u42 42),Z6292,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z269,(R Z4122 u84 84),(R (R Z7216 u82 82) u94 94),Z269⟩,⟨Z1251,Z5000,Z1251,Z1251⟩,⟨(R u106 Z2167 106),(R Z5724 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3203,Z6608,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z543 79),Z4422,(R Z7359 u116 116),(R u79 Z543 79)⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨Z2356,Z5956,Z2356,Z2356⟩,⟨Z3462,Z6781,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R (R Z7685 u116 116) u118 118),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5268 u84 84) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6120 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3671,(R Z6916 u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z7097 u74 74),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),Z4899,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1922 u102 102),Z5573,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3045 127),Z6448,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4174,(R (R Z7236 u82 82) u118 118),(R u79 Z340 79)⟩,⟨Z1295,(R Z5023 u102 102),Z1295,Z1295⟩,⟨Z2230,Z5762,Z2230,Z2230⟩,⟨(R u127 Z3253 127),(R (R Z6702 u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z599,Z4496,(R (R Z7442 u94 94) u118 118),Z599⟩,⟨Z1430,(R Z5161 u102 102),Z1430,Z1430⟩,⟨Z2384,Z5992,Z2384,Z2384⟩,⟨Z3514,(R Z6827 u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z759 15),Z4746,(R (R Z7710 u94 94) u118 118),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6168 u74 74),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,⟨Z3724,(R Z6944 u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,(R Z6991 u94 94),(R u1 Z10 1)⟩,⟨Z811,(R Z4783 u84 84),(R Z7768 u118 118),Z811⟩,⟨Z1789,Z5465,Z1789,Z1789⟩,⟨(R (R Z2750 u118 118) u119 119),(R Z6211 u82 82),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩⟩,⟨⟨(R Z188 u84 84),Z4032,(R (R Z7135 u74 74) u118 118),(R Z188 u84 84)⟩,⟨(R u22 Z1086 22),(R Z4932 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2001 u40 40),Z5648,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6524 u94 94) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),Z4314,(R (R Z7269 u82 82) u116 116),(R u1 Z411 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5060 u84 84),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u44 (R Z2268 u42 42) 44),(R Z5803 u102 102),(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,⟨Z3325,(R Z6733 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z4548,(R Z7602 u116 116),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R Z5225 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6035 u82 82),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3591,(R Z6878 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R Z7014 u118 118),(R u65 Z34 65)⟩,⟨Z925,Z4839,Z925,Z925⟩,⟨(R u44 Z1826 44),(R Z5523 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2953 113),Z6248,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4081,(R (R Z7186 u82 82) u118 118),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z4975,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5708 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3165 127),Z6570,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z480,Z4368,(R Z7340 u116 116),Z480⟩,⟨Z1392,Z5111,Z1392,Z1392⟩,⟨Z2338,Z5856,Z2338,Z2338⟩,⟨Z3413,(R (R Z6761 u82 82) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z712,(R Z4607 u102 102),Z7643,Z712⟩,⟨Z1513,(R (R Z5249 u84 84) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3639,(R Z6901 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7047 u74 74) u82 82),Z88⟩,⟨Z978,(R Z4871 u102 102),Z978,Z978⟩,⟨Z1880,Z5547,Z1880,Z1880⟩,⟨(R u106 Z3003 106),Z6311,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4138,(R Z7221 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1262,Z5006,Z1262,Z1262⟩,⟨(R (R u106 Z2183 106) u108 108),Z5742,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z6623 u118 118),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4448,(R (R Z7395 u116 116) u118 118),(R u79 Z551 79)⟩,⟨Z1408,Z5146,Z1408,Z1408⟩,⟨Z2363,(R Z5963 u82 82),Z2363,Z2363⟩,⟨Z3488,(R Z6807 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R Z7689 u94 94),(R u79 Z743 79)⟩,⟨Z1606,(R Z5273 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2550 49),(R (R Z6128 u74 74) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3680,(R Z6921 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z3976,(R (R Z7105 u74 74) u118 118),Z139⟩,⟨(R u22 Z1032 22),Z4910,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1931,Z5582,Z1931,Z1931⟩,⟨(R u127 Z3056 127),Z6470,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4186,(R (R Z7240 u82 82) u94 94),Z353⟩,⟨Z1299,(R Z5028 u102 102),Z1299,Z1299⟩,⟨(R Z2238 u108 108),Z5767,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),(R Z6712 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4508,(R Z7459 u118 118),(R (R Z614 u74 74) u108 108)⟩,⟨Z1439,Z5179,Z1439,Z1439⟩,⟨(R u106 Z2393 106),Z5998,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3531,(R Z6831 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z763 15),Z4754,(R Z7722 u94 94),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u56 56),(R Z6176 u82 82),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3729,(R Z6971 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z6997,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4816,(R Z7796 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,Z5495,Z1800,Z1800⟩,⟨(R Z2829 u56 56),(R Z6220 u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),Z4048,(R (R Z7168 u74 74) u118 118),(R Z192 u84 84)⟩,⟨(R u22 Z1096 22),Z4956,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2010 104),Z5661,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3124,Z6534,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),Z4328,(R (R Z7281 u82 82) u118 118),(R u1 Z423 1)⟩,⟨Z1363,(R Z5067 u84 84),Z1363,Z1363⟩,⟨Z2304,(R Z5809 u102 102),Z2304,Z2304⟩,⟨Z3351,(R (R Z6745 u74 74) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4560,(R Z7609 u116 116),Z679⟩,⟨Z1501,(R Z5230 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2514 49),Z6044,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3613,(R Z6883 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7031 u116 116),(R u1 Z38 1)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨(R u44 Z1833 44),Z5532,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2961,Z6256,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),Z4092,(R (R Z7191 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1235,Z4985,Z1235,Z1235⟩,⟨(R Z2107 u42 42),Z5713,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,Z6580,Z3194,Z3194⟩⟩,⟨⟨(R Z484 u42 42),Z4384,(R Z7344 u94 94),(R Z484 u42 42)⟩,⟨Z1396,Z5117,Z1396,Z1396⟩,⟨Z2343,Z5864,Z2343,Z2343⟩,⟨Z3434,Z6766,Z3434,Z3434⟩⟩,⟨⟨(R Z721 u94 94),(R Z4620 u102 102),(R Z7650 u118 118),(R Z721 u94 94)⟩,⟨(R u22 Z1517 22),(R Z5258 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2537 113),(R Z6095 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3645,(R (R Z6906 u82 82) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R Z7056 u74 74),(R u1 Z101 1)⟩,⟨Z985,Z4877,Z985,Z985⟩,⟨Z1894,(R Z5553 u102 102),Z1894,Z1894⟩,⟨(R u106 Z3007 106),Z6402,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4152,(R Z7226 u82 82),(R u15 Z302 15)⟩,⟨Z1286,(R Z5012 u102 102),Z1286,Z1286⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5749,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3234 63),Z6660,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,Z4466,Z7419,Z562⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨(R Z2370 u42 42),Z5970,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3496,Z6814,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R (R Z7695 u94 94) u118 118),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z5279 u84 84) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6136 u74 74),Z2594,Z2594⟩,⟨Z3688,(R Z6929 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z153,Z3992,(R (R Z7116 u74 74) u118 118),Z153⟩,⟨Z1064,Z4916,Z1064,Z1064⟩,⟨Z1941,(R Z5589 u102 102),Z1941,Z1941⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4202 u84 84),(R (R (R Z7246 u82 82) u94 94) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1303,Z5035,Z1303,Z1303⟩,⟨(R u44 Z2248 44),Z5778,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3267 63),Z6716,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,Z4516,(R Z7488 u118 118),Z618⟩,⟨(R Z1445 u84 84),Z5186,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3543,(R (R Z6837 u94 94) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z4764,(R (R Z7731 u94 94) u116 116),(R u15 Z767 15)⟩,⟨Z1735,(R Z5306 u84 84),Z1735,Z1735⟩,⟨(R Z2672 u56 56),(R Z6188 u82 82),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,Z7001,(R u65 Z25 65)⟩,⟨(R u22 Z875 22),Z4824,(R Z7816 u116 116),(R u22 Z875 22)⟩,⟨Z1813,Z5511,Z1813,Z1813⟩,⟨(R u49 Z2926 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4062,(R Z7173 u82 82),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z4964,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2063 104),Z5671,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R (R Z7291 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1370,(R Z5072 u84 84),Z1370,Z1370⟩,⟨Z2319,(R Z5816 u102 102),Z2319,Z2319⟩,⟨Z3359,(R Z6749 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z691,Z4576,(R (R Z7630 u116 116) u118 118),Z691⟩,⟨(R u22 Z1505 22),(R Z5236 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2524 49),Z6063,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,(R Z6889 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7036 u118 118),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4859 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5537,Z1848,Z1848⟩,⟨(R Z2986 u42 42),Z6280,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u22 Z261 22),Z4108,(R (R Z7199 u82 82) u116 116),(R u22 Z261 22)⟩,⟨Z1241,Z4992,Z1241,Z1241⟩,⟨(R u106 Z2113 106),(R Z5719 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3199,(R Z6594 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),Z4406,(R (R Z7351 u94 94) u118 118),(R u15 Z519 15)⟩,⟨Z1400,Z5128,Z1400,Z1400⟩,⟨Z2348,(R Z5886 u82 82),Z2348,Z2348⟩,⟨Z3455,Z6775,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),Z4644,(R Z7675 u116 116),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5263 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6104 u74 74) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3661,(R Z6911 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7070 u74 74),(R u65 Z116 65)⟩,⟨(R Z992 u24 24),Z4892,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1917,(R Z5558 u102 102),Z1917,Z1917⟩,⟨Z3013,Z6420,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z318 15),(R Z4156 u102 102),(R Z7230 u82 82),(R u15 Z318 15)⟩,⟨Z1290,Z5017,Z1290,Z1290⟩,⟨(R u44 Z2197 44),(R Z5756 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3239 63),Z6672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4478 u102 102),(R Z7432 u118 118),(R u44 Z580 44)⟩,⟨Z1423,Z5156,Z1423,Z1423⟩,⟨Z2377,(R Z5987 u94 94),Z2377,Z2377⟩,⟨Z3506,(R Z6818 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),Z4740,(R (R Z7703 u94 94) u118 118),(R u79 Z751 79)⟩,⟨Z1659,(R (R Z5284 u84 84) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R Z6155 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3703,Z6936,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z161,Z4002,(R (R Z7120 u74 74) u94 94),Z161⟩,⟨(R Z1072 u86 86),(R Z4922 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1946 u40 40),Z5604,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u44 Z3083 44),(R Z6498 u94 94),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4218 u84 84) u102 102),(R Z7253 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨(R u44 Z2252 44),Z5784,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3274 63),Z6721,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z643,Z4524,(R Z7584 u94 94),Z643⟩,⟨Z1469,(R Z5208 u84 84),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6016,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3563,Z6852,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z787 79),(R Z4771 u84 84),Z7742,(R u79 Z787 79)⟩,⟨(R u106 Z1753 106),Z5421,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2706 49),(R Z6196 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3741,Z6981,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R Z6988 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z4779 u84 84),(R Z7763 u116 116),(R u79 Z793 79)⟩,⟨Z1786,Z5430,Z1786,Z1786⟩,⟨(R u113 Z2743 113),(R Z6203 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z176,(R Z4016 u102 102),(R (R Z7127 u74 74) u94 94),Z176⟩,⟨(R u22 Z1083 22),(R (R Z4928 u84 84) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1990,Z5628,Z1990,Z1990⟩,⟨Z3093,(R Z6519 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4239 u84 84),(R (R Z7263 u82 82) u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1318,Z5053,Z1318,Z1318⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5792 u102 102),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3321,(R Z6729 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),Z4538,Z7596,(R u79 Z656 79)⟩,⟨Z1492,(R Z5222 u84 84),Z1492,Z1492⟩,⟨(R u44 Z2467 44),Z6028,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3577,(R Z6861 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,Z7008,(R u65 Z30 65)⟩,⟨Z888,Z4834,Z888,Z888⟩,⟨(R u44 Z1820 44),Z5520,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2946 113),(R Z6232 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4072,(R Z7180 u82 82),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),Z4971,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2074 104),Z5703,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3162 127),(R Z6563 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,Z4362,(R Z7332 u94 94),Z460⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2329,Z5834,Z2329,Z2329⟩,⟨Z3395,(R Z6755 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z696,(R Z4600 u102 102),(R (R Z7640 u94 94) u116 116),Z696⟩,⟨Z1510,(R Z5245 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6072,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3633,(R Z6895 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R (R (R Z7042 u74 74) u82 82) u94 94),(R u65 Z65 65)⟩,⟨Z972,Z4866,Z972,Z972⟩,⟨Z1873,Z5543,Z1873,Z1873⟩,⟨Z2992,Z6298,Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),Z4130,(R Z7217 u82 82),(R Z294 u86 86)⟩,⟨Z1254,Z5001,Z1254,Z1254⟩,⟨(R u106 Z2168 106),Z5726,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3209,Z6615,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z544 79),Z4428,(R Z7360 u118 118),(R u79 Z544 79)⟩,⟨Z1405,(R Z5139 u102 102),Z1405,Z1405⟩,⟨Z2357,(R Z5959 u74 74),Z2357,Z2357⟩,⟨Z3464,(R Z6782 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R Z7686 u116 116),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5269 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6122 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3672,Z6917,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3907 u84 84),(R Z7098 u74 74),(R u65 Z128 65)⟩,⟨(R u22 Z1026 22),Z4900,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1923,Z5575,Z1923,Z1923⟩,⟨(R u127 Z3049 127),Z6456,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4176,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨Z1296,(R Z5024 u102 102),Z1296,Z1296⟩,⟨Z2235,Z5763,Z2235,Z2235⟩,⟨(R u127 Z3255 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z608,Z4498,(R Z7443 u94 94),Z608⟩,⟨Z1432,(R Z5163 u102 102),Z1432,Z1432⟩,⟨(R u106 Z2386 106),Z5994,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3515,Z6828,Z3515,Z3515⟩⟩,⟨⟨(R u15 Z760 15),Z4747,(R Z7711 u94 94),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2656,(R Z6170 u82 82),Z2656,Z2656⟩,⟨Z3725,Z6945,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z6992,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4799,(R Z7774 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z5467,Z1791,Z1791⟩,⟨(R u22 Z2773 22),(R Z6212 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z189,Z4036,(R Z7136 u74 74),Z189⟩,⟨(R u22 Z1093 22),(R Z4933 u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2002 u40 40),Z5653,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6528 u94 94) u118 118),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R (R Z7270 u82 82) u118 118),(R u1 Z414 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5062 u84 84),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2295,(R Z5805 u102 102),Z2295,Z2295⟩,⟨Z3326,(R Z6735 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z4550,Z7604,(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R (R Z5226 u84 84) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6036 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3593,(R Z6879 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z7015,Z35⟩,⟨Z926,Z4848,Z926,Z926⟩,⟨(R u44 Z1827 44),Z5528,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2955 113),(R Z6250 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4084,(R Z7187 u82 82),(R u65 Z233 65)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z4980,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u127 Z3166 127),Z6571,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4370,(R Z7341 u118 118),(R Z481 u42 42)⟩,⟨Z1393,Z5113,Z1393,Z1393⟩,⟨Z2339,Z5858,Z2339,Z2339⟩,⟨Z3417,(R (R Z6762 u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4608 u102 102),Z7644,(R (R Z718 u74 74) u94 94)⟩,⟨(R u22 Z1514 22),(R Z5254 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3641,(R Z6902 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R (R Z7050 u74 74) u82 82) u116 116),(R u1 Z91 1)⟩,⟨Z979,(R Z4872 u102 102),Z979,Z979⟩,⟨Z1886,Z5549,Z1886,Z1886⟩,⟨Z3004,Z6314,Z3004,Z3004⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4142,(R Z7223 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1282,Z5008,Z1282,Z1282⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5743,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R (R (R Z3227 u94 94) u118 118) u128 128),(R Z6624 u118 118),(R (R (R Z3227 u94 94) u118 118) u128 128),(R (R (R Z3227 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4454,(R Z7396 u116 116),(R u79 Z555 79)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨Z2364,(R Z5964 u82 82),Z2364,Z2364⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),Z4716,(R Z7691 u94 94),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5275 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6131 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3682,Z6922,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z3978,(R Z7106 u74 74),Z141⟩,⟨Z1037,Z4911,Z1037,Z1037⟩,⟨Z1932,Z5583,Z1932,Z1932⟩,⟨(R u127 Z3057 127),Z6472,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4188,(R (R Z7242 u82 82) u94 94),(R Z374 u24 24)⟩,⟨Z1300,Z5030,Z1300,Z1300⟩,⟨(R Z2240 u108 108),Z5774,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3262 127),(R Z6713 u74 74),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4510,(R Z7466 u118 118),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1441 u84 84),Z5181,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2398 u102 102),Z5999,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3536,(R Z6833 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),Z4757,(R (R Z7727 u94 94) u116 116),(R u15 Z764 15)⟩,⟨Z1712,(R Z5302 u84 84),Z1712,Z1712⟩,⟨(R Z2669 u56 56),(R Z6182 u82 82),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3730,Z6972,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z6998 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4817 u102 102),(R Z7806 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1801,Z5497,Z1801,Z1801⟩,⟨Z2912,(R (R Z6222 u82 82) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z193 u84 84),Z4050,(R (R (R Z7170 u74 74) u116 116) u118 118),(R Z193 u84 84)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4957 u102 102),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2029 u119 119),Z5662,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u63 Z3127 63),Z6535,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4334 u102 102),(R (R Z7287 u82 82) u116 116),(R u1 Z424 1)⟩,⟨Z1364,(R Z5068 u84 84),Z1364,Z1364⟩,⟨Z2313,(R Z5810 u102 102),Z2313,Z2313⟩,⟨Z3352,(R (R Z6746 u74 74) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z688,Z4565,Z7611,Z688⟩,⟨(R u22 Z1502 22),(R Z5231 u84 84),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3614,(R (R Z6884 u74 74) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R Z7032 u118 118),(R u1 Z39 1)⟩,⟨Z940,Z4855,Z940,Z940⟩,⟨Z1834,(R Z5533 u102 102),Z1834,Z1834⟩,⟨Z2965,Z6260,Z2965,Z2965⟩⟩,⟨⟨Z247,Z4098,(R Z7192 u82 82),Z247⟩,⟨Z1236,Z4987,Z1236,Z1236⟩,⟨(R Z2108 u42 42),Z5715,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3195,Z6587,Z3195,Z3195⟩⟩,⟨⟨(R Z485 u42 42),(R Z4388 u102 102),(R Z7345 u94 94),(R Z485 u42 42)⟩,⟨Z1397,(R Z5118 u102 102),Z1397,Z1397⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨Z3445,Z6767,Z3445,Z3445⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4628,(R Z7657 u116 116),(R (R Z722 u74 74) u94 94)⟩,⟨(R u22 Z1518 22),(R (R Z5259 u84 84) u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2538 113),(R Z6096 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3647,(R Z6907 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R (R Z7057 u74 74) u94 94),(R u1 Z103 1)⟩,⟨Z986,Z4879,Z986,Z986⟩,⟨Z1896,(R Z5554 u102 102),Z1896,Z1896⟩,⟨(R u106 Z3008 106),Z6404,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4153 u102 102),(R (R Z7227 u82 82) u94 94),(R u15 Z308 15)⟩,⟨Z1287,Z5013,Z1287,Z1287⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R u63 Z3235 63),(R Z6663 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,Z4470,(R Z7423 u94 94),Z565⟩,⟨Z1413,Z5152,Z1413,Z1413⟩,⟨(R Z2371 u42 42),Z5980,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3498,(R Z6815 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),Z4733,(R Z7696 u94 94),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R (R Z5280 u84 84) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6139 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z6930 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z158,Z3994,(R Z7117 u74 74),Z158⟩,⟨Z1065,Z4917,Z1065,Z1065⟩,⟨Z1942,Z5598,Z1942,Z1942⟩,⟨Z3068,(R Z6494 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4206 u84 84),(R (R Z7247 u82 82) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1304,Z5042,Z1304,Z1304⟩,⟨(R u44 Z2249 44),Z5779,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3268 63),Z6718,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4518 u102 102),(R Z7567 u94 94),(R u15 Z621 15)⟩,⟨(R Z1446 u84 84),Z5188,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3553,(R Z6838 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),Z4766,(R (R Z7732 u94 94) u118 118),(R u15 Z768 15)⟩,⟨(R Z1736 u42 42),(R Z5308 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2673 u56 56),(R (R Z6192 u82 82) u94 94),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3737,Z6978,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7003,(R u65 Z26 65)⟩,⟨(R u22 Z876 22),Z4825,(R Z7817 u118 118),(R u22 Z876 22)⟩,⟨Z1814,(R Z5512 u102 102),Z1814,Z1814⟩,⟨(R u49 Z2930 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4064,(R Z7176 u82 82),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z4966,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5676 u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4350,(R (R Z7292 u82 82) u118 118),(R u65 Z449 65)⟩,⟨Z1371,Z5088,Z1371,Z1371⟩,⟨Z2321,Z5824,Z2321,Z2321⟩,⟨Z3380,(R Z6751 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4584,(R Z7631 u116 116),Z692⟩,⟨Z1506,(R Z5237 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z6064,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3618,(R (R Z6890 u74 74) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R (R Z7037 u74 74) u82 82),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),Z4860,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z1851 104),Z5538,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2988 u42 42),(R Z6283 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z262,Z4116,(R (R Z7200 u82 82) u118 118),Z262⟩,⟨Z1242,(R Z4993 u102 102),Z1242,Z1242⟩,⟨(R u106 Z2115 106),(R Z5720 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3200,(R Z6595 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),Z4408,(R Z7352 u94 94),(R u15 Z524 15)⟩,⟨Z1401,(R Z5129 u102 102),Z1401,Z1401⟩,⟨Z2350,Z5890,Z2350,Z2350⟩,⟨Z3456,(R Z6776 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),Z4648,(R Z7676 u118 118),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6107 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3665,(R Z6913 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7071 u74 74) u94 94),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),Z4894,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1918 u102 102),Z5560,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R Z7232 u82 82),(R u15 Z320 15)⟩,⟨Z1292,Z5019,Z1292,Z1292⟩,⟨(R u44 Z2198 44),(R Z5757 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3241 63),(R Z6691 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4480 u102 102),(R Z7434 u94 94),(R u44 Z581 44)⟩,⟨Z1424,(R Z5157 u102 102),Z1424,Z1424⟩,⟨Z2378,(R Z5988 u94 94),Z2378,Z2378⟩,⟨Z3508,Z6819,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z752 79),Z4741,(R Z7706 u94 94),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6159 u74 74) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3704,Z6937,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z163,Z4008,(R (R Z7122 u74 74) u94 94),Z163⟩,⟨(R Z1074 u86 86),(R Z4923 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1948 u40 40),Z5606,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u44 Z3085 44),(R Z6499 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4222 u84 84),(R (R Z7254 u82 82) u116 116),(R u88 Z391 88)⟩,⟨Z1308,Z5047,Z1308,Z1308⟩,⟨(R u44 Z2259 44),Z5785,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3317,Z6722,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),Z4532,(R (R Z7585 u94 94) u116 116),(R u79 Z645 79)⟩,⟨Z1470,(R Z5212 u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6019 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3566,(R Z6854 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z788 79),(R Z4773 u84 84),Z7744,(R u79 Z788 79)⟩,⟨(R Z1761 u102 102),(R Z5422 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6198 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3742,(R Z6982 u94 94),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z6989 u94 94) u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z4780 u84 84),(R Z7764 u118 118),(R u79 Z794 79)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨(R u113 Z2744 113),(R Z6204 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z182,Z4020,(R Z7129 u74 74),Z182⟩,⟨(R u22 Z1084 22),(R Z4929 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1998 u40 40),Z5641,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3101,(R Z6520 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4246 u84 84),(R Z7264 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5056,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5795 u102 102),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3323,Z6730,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),Z4539,Z7599,(R u79 Z657 79)⟩,⟨Z1493,(R Z5223 u84 84),Z1493,Z1493⟩,⟨(R Z2478 u40 40),(R Z6031 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3578,Z6862,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7010,(R u65 Z31 65)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨Z1821,Z5521,Z1821,Z1821⟩,⟨(R u113 Z2947 113),Z6236,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,(R Z7184 u82 82),(R u65 Z226 65)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5704,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u127 Z3163 127),(R Z6564 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z470,Z4364,Z7333,Z470⟩,⟨Z1389,Z5105,Z1389,Z1389⟩,⟨Z2330,Z5853,Z2330,Z2330⟩,⟨Z3397,(R Z6756 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z697,(R Z4604 u102 102),(R (R Z7641 u94 94) u118 118),Z697⟩,⟨(R u22 Z1511 22),(R Z5247 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2530 113),Z6079,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3635,(R (R Z6898 u74 74) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R (R Z7043 u74 74) u82 82),(R u65 Z68 65)⟩,⟨Z973,Z4867,Z973,Z973⟩,⟨Z1874,Z5545,Z1874,Z1874⟩,⟨(R u106 Z2994 106),Z6302,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z295 u102 102),Z4134,(R Z7218 u82 82),(R Z295 u102 102)⟩,⟨Z1259,Z5002,Z1259,Z1259⟩,⟨(R u106 Z2170 106),Z5739,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3224 u118 118) u128 128),Z6616,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),Z4432,(R Z7367 u116 116),(R u79 Z545 79)⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨Z2358,(R Z5960 u74 74),Z2358,Z2358⟩,⟨Z3465,(R Z6790 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R Z7687 u118 118),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5271 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6123 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3675,Z6919,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R Z7101 u74 74),(R u65 Z129 65)⟩,⟨(R u22 Z1027 22),Z4903,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1929,Z5577,Z1929,Z1929⟩,⟨(R u127 Z3050 127),Z6458,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4182,(R (R Z7238 u82 82) u94 94),(R u79 Z346 79)⟩,⟨Z1297,(R Z5025 u102 102),Z1297,Z1297⟩,⟨(R Z2236 u108 108),Z5764,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4500,(R Z7450 u116 116),(R Z612 u74 74)⟩,⟨Z1433,(R Z5164 u102 102),Z1433,Z1433⟩,⟨(R u106 Z2387 106),Z5995,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3517,(R Z6829 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),Z4749,(R (R Z7720 u94 94) u116 116),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2662,(R Z6172 u82 82),Z2662,Z2662⟩,⟨Z3726,(R Z6960 u94 94),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z6993,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4813,(R (R Z7794 u116 116) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨(R Z2774 u56 56),(R Z6218 u82 82),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4044,(R Z7144 u74 74),(R Z190 u84 84)⟩,⟨(R u22 Z1094 22),(R Z4935 u84 84),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2004 104),(R Z5654 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z6531 u94 94),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4322,(R Z7271 u82 82),(R u1 Z415 1)⟩,⟨Z1341,(R Z5063 u84 84),Z1341,Z1341⟩,⟨Z2300,(R Z5806 u102 102),Z2300,Z2300⟩,⟨Z3327,(R (R Z6737 u74 74) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z669,Z4552,Z7606,Z669⟩,⟨(R Z1497 u94 94),(R Z5227 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2510 49),Z6040,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3595,(R (R Z6881 u116 116) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R Z7024 u116 116),(R u1 Z36 1)⟩,⟨Z927,Z4849,Z927,Z927⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨(R u113 Z2956 113),(R Z6252 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4086 u102 102),(R Z7189 u82 82),(R u65 Z237 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z4981,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R Z2104 u42 42),Z5711,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3175,Z6572,Z3175,Z3175⟩⟩,⟨⟨(R Z482 u42 42),Z4374,Z7342,(R Z482 u42 42)⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨Z2341,Z5859,Z2341,Z2341⟩,⟨Z3418,(R Z6763 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z719 u74 74),(R Z4613 u102 102),Z7648,(R Z719 u74 74)⟩,⟨(R u22 Z1515 22),(R Z5256 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2535 113),(R Z6090 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3642,(R Z6904 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R (R Z7051 u74 74) u82 82) u118 118),(R u1 Z92 1)⟩,⟨Z980,(R Z4874 u102 102),Z980,Z980⟩,⟨Z1892,Z5550,Z1892,Z1892⟩,⟨(R u106 Z3005 106),Z6316,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4146,(R (R Z7224 u82 82) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1283,Z5010,Z1283,Z1283⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5746,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u128 128),Z6628,(R (R (R Z3229 u94 94) u118 118) u128 128),(R (R (R Z3229 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4456,(R Z7397 u118 118),(R u79 Z556 79)⟩,⟨Z1410,(R Z5148 u102 102),Z1410,Z1410⟩,⟨Z2368,Z5967,Z2368,Z2368⟩,⟨Z3493,Z6810,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),Z4718,(R Z7693 u94 94),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z5276 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6132 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3684,Z6924,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z147,(R Z3982 u84 84),(R (R Z7107 u74 74) u94 94),Z147⟩,⟨Z1049,(R Z4912 u102 102),Z1049,Z1049⟩,⟨Z1933,Z5586,Z1933,Z1933⟩,⟨(R u127 Z3061 127),(R Z6482 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4194 u84 84),(R (R Z7244 u82 82) u94 94),(R Z375 u40 40)⟩,⟨Z1301,Z5032,Z1301,Z1301⟩,⟨Z2241,Z5775,Z2241,Z2241⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z6714 u82 82),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨(R Z616 u108 108),Z4513,(R Z7484 u118 118),(R Z616 u108 108)⟩,⟨(R Z1442 u84 84),Z5183,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3540,(R Z6835 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),Z4758,(R (R Z7728 u94 94) u118 118),(R u15 Z765 15)⟩,⟨(R Z1733 u42 42),(R Z5303 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2670 u56 56),(R Z6184 u82 82),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3732,Z6973,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R Z6999 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4820,(R Z7813 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨(R u49 Z2920 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4052,(R (R Z7171 u74 74) u116 116),(R u1 Z195 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4960,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 Z2061 104),Z5668,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3128 63),Z6536,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4336 u102 102),(R (R Z7288 u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1366,(R Z5069 u84 84),Z1366,Z1366⟩,⟨Z2317,(R Z5812 u102 102),Z2317,Z2317⟩,⟨Z3355,(R Z6747 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4568,(R Z7620 u116 116),Z689⟩,⟨Z1503,(R Z5233 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6059 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3615,(R Z6885 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R (R Z7034 u116 116) u118 118),(R u1 Z40 1)⟩,⟨Z941,Z4857,Z941,Z941⟩,⟨(R u44 Z1838 44),Z5534,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2966,Z6264,Z2966,Z2966⟩⟩,⟨⟨Z249,Z4100,(R Z7193 u82 82),Z249⟩,⟨Z1238,Z4989,Z1238,Z1238⟩,⟨(R u106 Z2110 106),Z5716,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3197,Z6588,Z3197,Z3197⟩⟩,⟨⟨Z512,Z4398,(R Z7349 u94 94),Z512⟩,⟨Z1398,Z5125,Z1398,Z1398⟩,⟨Z2345,Z5871,Z2345,Z2345⟩,⟨Z3451,(R Z6768 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4632,(R Z7658 u118 118),(R (R Z723 u74 74) u94 94)⟩,⟨Z1519,(R Z5260 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3649,(R Z6908 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7058 u74 74),(R u1 Z104 1)⟩,⟨Z990,Z4889,Z990,Z990⟩,⟨Z1897,(R Z5555 u102 102),Z1897,Z1897⟩,⟨(R u106 Z3010 106),Z6412,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4154 u102 102),(R Z7228 u82 82),(R u15 Z309 15)⟩,⟨Z1288,Z5015,Z1288,Z1288⟩,⟨(R u44 Z2191 44),(R Z5753 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3237 63),(R Z6667 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4472,Z7430,(R u44 Z574 44)⟩,⟨Z1414,Z5153,Z1414,Z1414⟩,⟨(R Z2374 u42 42),Z5982,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3500,(R Z6816 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),(R Z4734 u84 84),(R Z7697 u94 94),(R u79 Z749 79)⟩,⟨(R u88 Z1649 88),(R (R Z5281 u84 84) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),(R Z6147 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3699,Z6934,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z159,Z3998,(R (R Z7118 u74 74) u94 94),Z159⟩,⟨(R Z1070 u86 86),Z4919,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z5599 u102 102),Z1943,Z1943⟩,⟨Z3071,(R Z6495 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4210 u84 84),(R Z7248 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1305,Z5043,Z1305,Z1305⟩,⟨(R u44 Z2250 44),Z5781,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3270 63),Z6719,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4520 u102 102),Z7577,(R u15 Z622 15)⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6014,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3560,Z6840,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z785 79),Z4767,Z7733,(R u79 Z785 79)⟩,⟨(R Z1737 u42 42),(R Z5309 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩,⟨Z3738,(R Z6979 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,Z7005,(R u65 Z27 65)⟩,⟨(R u22 Z877 22),Z4827,(R (R Z7849 u116 116) u118 118),(R u22 Z877 22)⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4066,(R (R Z7177 u82 82) u94 94),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),Z4968,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2065 104),Z5694,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3152 127),Z6548,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4352,(R Z7296 u94 94),(R u65 Z450 65)⟩,⟨Z1375,(R Z5093 u102 102),Z1375,Z1375⟩,⟨Z2326,Z5826,Z2326,Z2326⟩,⟨Z3392,(R Z6752 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z693,Z4586,(R Z7632 u118 118),Z693⟩,⟨Z1507,(R (R Z5238 u84 84) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3619,(R Z6891 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R Z7038 u74 74) u82 82),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4862,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1857 104),Z5540,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2989 u42 42),(R Z6286 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u22 Z263 22),Z4118,(R Z7201 u82 82),(R u22 Z263 22)⟩,⟨Z1247,Z4996,Z1247,Z1247⟩,⟨(R u106 Z2116 106),(R Z5721 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3201,(R Z6596 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4418,Z7353,(R u15 Z531 15)⟩,⟨Z1402,Z5136,Z1402,Z1402⟩,⟨Z2351,Z5930,Z2351,Z2351⟩,⟨Z3458,(R Z6777 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R Z7682 u116 116),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6108 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3666,(R (R Z6914 u82 82) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7080 u74 74) u118 118),(R u65 Z118 65)⟩,⟨(R Z996 u24 24),Z4896,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z1919 u102 102),Z5564,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4168,(R Z7234 u82 82),(R u79 Z334 79)⟩,⟨Z1293,Z5020,Z1293,Z1293⟩,⟨Z2215,(R Z5759 u102 102),Z2215,Z2215⟩,⟨(R u63 Z3245 63),(R Z6695 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4492,(R Z7440 u94 94),(R u44 Z585 44)⟩,⟨Z1426,(R Z5159 u102 102),Z1426,Z1426⟩,⟨(R u106 Z2380 106),Z5990,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3510,Z6820,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z753 79),(R Z4742 u102 102),(R Z7708 u94 94),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3706,Z6940,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z164,Z4010,(R (R Z7124 u74 74) u94 94),Z164⟩,⟨Z1075,(R Z4924 u84 84),Z1075,Z1075⟩,⟨(R Z1950 u40 40),(R Z5608 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u44 Z3087 44),(R Z6500 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4232 u84 84),(R (R Z7255 u82 82) u118 118),(R u104 Z392 104)⟩,⟨Z1310,Z5049,Z1310,Z1310⟩,⟨(R u44 Z2260 44),Z5788,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z4534,(R (R Z7586 u94 94) u118 118),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5213 u84 84) u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6022 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3572,Z6855,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z789 79),(R Z4774 u84 84),(R Z7746 u118 118),(R u79 Z789 79)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z6199 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3745,(R Z6983 u94 94),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R (R Z6990 u94 94) u118 118),(R u1 Z9 1)⟩,⟨Z810,(R Z4782 u84 84),(R (R Z7766 u116 116) u118 118),Z810⟩,⟨Z1788,(R Z5464 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2745 113),(R Z6210 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z185,Z4028,(R (R Z7134 u74 74) u116 116),Z185⟩,⟨(R u22 Z1085 22),(R Z4931 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1999 u40 40),Z5643,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z6523 u94 94) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z406,(R Z4250 u84 84),(R Z7268 u82 82),Z406⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5059 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z5802 u102 102),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3324,(R (R Z6731 u74 74) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4540,Z7601,(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5224 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u104 Z2495 104),(R Z6032 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3589,Z6870,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7012,(R u65 Z32 65)⟩,⟨Z922,Z4838,Z922,Z922⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u113 Z2952 113),Z6244,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4080,(R (R Z7185 u82 82) u116 116),(R u65 Z227 65)⟩,⟨(R Z1181 u119 119),Z4974,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5707,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4366,Z7334,Z471⟩,⟨Z1390,(R Z5106 u102 102),Z1390,Z1390⟩,⟨Z2331,Z5855,Z2331,Z2331⟩,⟨Z3412,(R Z6760 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z706,(R Z4605 u102 102),(R Z7642 u94 94),Z706⟩,⟨Z1512,(R Z5248 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3637,(R (R Z6899 u74 74) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3864,(R (R Z7044 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z974,(R Z4870 u102 102),Z974,Z974⟩,⟨Z1879,Z5546,Z1879,Z1879⟩,⟨(R u106 Z2997 106),(R Z6308 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4136,(R Z7219 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,(R Z5003 u102 102),Z1260,Z1260⟩,⟨(R u106 Z2179 106),Z5741,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z6619 u116 116),(R (R (R Z3225 u94 94) u118 118) u128 128),(R (R (R Z3225 u94 94) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4436 u102 102),(R Z7392 u116 116),(R u79 Z550 79)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨Z2362,(R Z5962 u82 82),Z2362,Z2362⟩,⟨Z3467,(R Z6791 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R Z7688 u94 94),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5272 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6124 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3677,Z6920,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R (R Z7104 u74 74) u116 116),(R u65 Z130 65)⟩,⟨(R u22 Z1031 22),(R Z4904 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1930,Z5579,Z1930,Z1930⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,Z4184,(R (R Z7239 u82 82) u94 94),Z349⟩,⟨Z1298,(R Z5027 u102 102),Z1298,Z1298⟩,⟨(R Z2237 u108 108),Z5766,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3258 127),(R Z6711 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4506,(R Z7451 u118 118),(R (R Z613 u74 74) u108 108)⟩,⟨Z1436,Z5178,Z1436,Z1436⟩,⟨Z2390,Z5996,Z2390,Z2390⟩,⟨Z3528,(R Z6830 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z762 15),(R Z4751 u84 84),(R (R Z7721 u94 94) u118 118),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5299 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R Z6174 u82 82),Z2667,Z2667⟩,⟨Z3727,Z6961,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z6995,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4815,(R Z7795 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,Z5471,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z6219 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z191 u84 84),Z4046,(R (R Z7150 u74 74) u118 118),(R Z191 u84 84)⟩,⟨(R u22 Z1095 22),(R Z4936 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2007 104),Z5659,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6532 u94 94),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),Z4326,(R (R Z7280 u82 82) u116 116),(R u1 Z421 1)⟩,⟨Z1362,(R (R Z5064 u84 84) u102 102),Z1362,Z1362⟩,⟨Z2303,(R Z5807 u102 102),Z2303,Z2303⟩,⟨Z3328,(R Z6738 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4556 u102 102),Z7608,Z671⟩,⟨Z1499,(R Z5229 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6043,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3596,(R Z6882 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7025 u118 118),(R u1 Z37 1)⟩,⟨Z934,(R Z4850 u102 102),Z934,Z934⟩,⟨(R u44 Z1832 44),Z5531,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2958 113),Z6255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4088 u102 102),(R Z7190 u82 82),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4982 u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2105 u42 42),Z5712,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3177,Z6579,Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),Z4376,(R Z7343 u94 94),(R Z483 u42 42)⟩,⟨Z1395,Z5116,Z1395,Z1395⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨Z3420,Z6764,Z3420,Z3420⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4616 u102 102),(R Z7649 u116 116),(R (R Z720 u74 74) u94 94)⟩,⟨Z1516,(R Z5257 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6091 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3644,(R Z6905 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R (R Z7052 u74 74) u82 82),(R u1 Z100 1)⟩,⟨Z984,(R Z4875 u102 102),Z984,Z984⟩,⟨Z1893,(R Z5551 u102 102),Z1893,Z1893⟩,⟨Z3006,(R Z6344 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z300,Z4148,(R (R Z7225 u82 82) u118 118),Z300⟩,⟨Z1285,Z5011,Z1285,Z1285⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5748,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3232 63),Z6659,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4464,(R Z7412 u94 94),(R u79 Z557 79)⟩,⟨Z1411,Z5149,Z1411,Z1411⟩,⟨(R Z2369 u42 42),Z5968,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3495,Z6812,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z746 79),Z4720,(R (R Z7694 u94 94) u116 116),(R u79 Z746 79)⟩,⟨Z1629,(R (R Z5277 u84 84) u102 102),Z1629,Z1629⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6135 u74 74),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3686,Z6926,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z152,Z3990,(R (R Z7115 u74 74) u116 116),Z152⟩,⟨Z1063,Z4915,Z1063,Z1063⟩,⟨Z1934,Z5587,Z1934,Z1934⟩,⟨(R u127 Z3062 127),Z6490,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4198 u84 84),(R (R (R Z7245 u82 82) u94 94) u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,Z5034,Z1302,Z1302⟩,⟨(R u44 Z2247 44),Z5777,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3265 63),Z6715,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4515,(R (R Z7486 u116 116) u118 118),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1444 u84 84),Z5185,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3542,(R (R Z6836 u94 94) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),(R Z4759 u102 102),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u15 Z766 15)⟩,⟨(R Z1734 u42 42),(R Z5305 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,(R Z6186 u82 82),Z2671,Z2671⟩,⟨Z3733,Z6974,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z7000,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4822,(R (R Z7815 u116 116) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,Z5510,Z1812,Z1812⟩,⟨(R u49 Z2921 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4054 u84 84),(R (R Z7172 u74 74) u118 118),(R u1 Z199 1)⟩,⟨Z1129,Z4962,Z1129,Z1129⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5670,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u63 Z3136 63),Z6539,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u65 Z446 65)⟩,⟨Z1369,(R Z5071 u84 84),Z1369,Z1369⟩,⟨Z2318,(R Z5813 u102 102),Z2318,Z2318⟩,⟨Z3357,(R Z6748 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z690,Z4572,Z7622,Z690⟩,⟨Z1504,(R Z5234 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2522 49),(R Z6060 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3616,(R Z6888 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z7035 u116 116),(R u1 Z41 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u104 Z1845 104),Z5536,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2978,Z6272,Z2978,Z2978⟩⟩,⟨⟨(R u22 Z250 22),Z4104,(R Z7198 u82 82),(R u22 Z250 22)⟩,⟨Z1239,Z4991,Z1239,Z1239⟩,⟨(R u106 Z2112 106),(R Z5717 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3198,(R Z6591 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z518 15),Z4400,(R (R Z7350 u94 94) u116 116),(R u15 Z518 15)⟩,⟨Z1399,Z5127,Z1399,Z1399⟩,⟨Z2347,Z5874,Z2347,Z2347⟩,⟨Z3452,Z6770,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R Z7665 u118 118),(R u15 Z726 15)⟩,⟨(R u22 Z1520 22),(R Z5262 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2541,(R (R Z6103 u74 74) u82 82),Z2541,Z2541⟩,⟨Z3651,(R Z6909 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7059 u74 74),(R u65 Z115 65)⟩,⟨(R Z991 u24 24),Z4890,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1911,(R Z5557 u102 102),Z1911,Z1911⟩,⟨(R u106 Z3011 106),Z6416,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4155 u102 102),(R Z7229 u82 82),(R u15 Z315 15)⟩,⟨Z1289,Z5016,Z1289,Z1289⟩,⟨(R u44 Z2193 44),(R Z5755 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3238 63),(R Z6668 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4474,(R Z7431 u116 116),Z579⟩,⟨Z1421,Z5155,Z1421,Z1421⟩,⟨(R u106 Z2375 106),Z5984,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3505,Z6817,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),Z4737,(R (R Z7702 u94 94) u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5283 u84 84) u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u49 Z2606 49),(R Z6148 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3701,(R Z6935 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z160,Z4000,(R (R Z7119 u74 74) u94 94),Z160⟩,⟨(R Z1071 u86 86),Z4920,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5600,Z1944,Z1944⟩,⟨(R u44 Z3079 44),(R Z6496 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4214 u84 84),(R Z7249 u82 82),(R u88 Z382 88)⟩,⟨Z1306,Z5045,Z1306,Z1306⟩,⟨(R u44 Z2251 44),Z5782,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3271 63),(R Z6720 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4522,(R Z7578 u94 94),(R u15 Z634 15)⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6015,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3561,(R Z6846 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z786 79),(R Z4770 u84 84),(R Z7739 u118 118),(R u79 Z786 79)⟩,⟨(R u106 Z1752 106),(R Z5312 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2701 49),(R Z6195 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3739,(R Z6980 u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7006 u116 116),(R u65 Z28 65)⟩,⟨(R u22 Z881 22),Z4828,(R Z7851 u118 118),(R u22 Z881 22)⟩,⟨Z1817,Z5517,Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z6230 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4068,(R Z7178 u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z4969,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5696,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u127 Z3153 127),(R Z6558 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4354,(R Z7304 u116 116),(R u65 Z452 65)⟩,⟨Z1376,Z5102,Z1376,Z1376⟩,⟨Z2327,Z5828,Z2327,Z2327⟩,⟨Z3393,(R (R Z6753 u82 82) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z694,Z4588,(R Z7633 u94 94),Z694⟩,⟨(R u22 Z1508 22),(R Z5241 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),Z6068,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3620,(R Z6892 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R (R Z7040 u74 74) u82 82),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4863,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5541,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2990 u42 42),(R Z6288 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u22 Z267 22),Z4120,(R Z7215 u82 82),(R u22 Z267 22)⟩,⟨Z1248,Z4998,Z1248,Z1248⟩,⟨Z2135,(R Z5723 u102 102),Z2135,Z2135⟩,⟨Z3202,Z6600,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z539 79),Z4420,Z7354,(R u79 Z539 79)⟩,⟨Z1403,Z5137,Z1403,Z1403⟩,⟨Z2352,Z5955,Z2352,Z2352⟩,⟨Z3460,Z6780,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R Z7683 u118 118),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5267 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6119 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3668,(R (R Z6915 u82 82) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7096 u74 74) u94 94),(R u65 Z126 65)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨(R Z1920 u102 102),Z5572,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3037 63),(R Z6442 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4172,(R (R Z7235 u82 82) u116 116),(R u79 Z335 79)⟩,⟨Z1294,(R Z5021 u102 102),Z1294,Z1294⟩,⟨Z2229,(R Z5760 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3247 63),(R Z6696 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,Z4494,(R (R Z7441 u94 94) u116 116),Z586⟩,⟨Z1427,(R Z5160 u102 102),Z1427,Z1427⟩,⟨(R u106 Z2381 106),Z5991,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3512,(R Z6826 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z757 79),Z4745,(R (R Z7709 u94 94) u116 116),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3719,Z6942,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,Z4012,(R (R (R Z7125 u74 74) u94 94) u116 116),Z165⟩,⟨(R u22 Z1081 22),(R Z4926 u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u44 Z3088 44),(R Z6504 u94 94),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4234 u84 84),(R Z7256 u82 82),(R u88 Z393 88)⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R u44 Z2261 44),(R Z5790 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3319,Z6727,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),Z4536,(R Z7587 u94 94),(R u79 Z647 79)⟩,⟨Z1490,(R Z5218 u84 84),Z1490,Z1490⟩,⟨Z2454,(R Z6023 u118 118),Z2454,Z2454⟩,⟨Z3574,Z6859,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4775 u84 84) u102 102),Z7747,(R u79 Z790 79)⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨(R u49 Z2717 49),(R Z6200 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3746,(R Z6984 u94 94),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34272 ok34272)
