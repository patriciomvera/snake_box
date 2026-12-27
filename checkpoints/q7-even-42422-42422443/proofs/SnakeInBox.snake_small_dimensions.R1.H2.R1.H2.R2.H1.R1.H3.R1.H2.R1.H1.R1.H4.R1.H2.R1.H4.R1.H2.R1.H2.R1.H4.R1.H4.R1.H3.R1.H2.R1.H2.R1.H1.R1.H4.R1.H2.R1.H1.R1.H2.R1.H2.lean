import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 972880880853516348) (lf 57349)) (node (lf 56628540153895) (lf 1008923970718318632) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 860290892316508172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 8117414143935113560072) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 927836086473162768) (lf 10403029131) (lf 10403029131)) (node (lf 103365704188044) (lf 927837185984856110) (lf 103365704188044) (lf 103365704188044)) (node (lf 132506252353743) (lf 1004411579561197604) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255135803) (lf 7453223277486374420500) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 1135039055815114768) (lf 1237127) (lf 1237127)) (node (lf 64325255864357) (lf 123153356161076) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 972882535221231672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657838145) (lf 7969741127546529169444) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730837) (lf 94562832187432) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 8855446074954330406990) (lf 33539064504349) (lf 33539064504349)) (node (lf 13060808272824844976162) (lf 122610042896472) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3227973) (lf 8117504232420335550502) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 936859780415881290) (lf 1089541)) (node (lf 2751782921) (lf 7084333445201925619756) (lf 2751782921) (lf 2751782921)) (node (lf 1486246157188947978) (lf 76973062479884) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7852679219) (lf 972852293551194120) (lf 7852679219) (lf 7852679219))) (node (node (lf 11610988683) (lf 100059182432272) (lf 11610988683) (lf 11610988683)) (node (lf 4362461225) (lf 8265006131814288850990) (lf 4362461225) (lf 4362461225)) (node (lf 761939) (lf 1099000915631702052) (lf 761939) (lf 761939)) (node (lf 114852675792889672658288700) (lf 765693307761541140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563942549) (lf 7084324429206577840156) (lf 14563942549) (lf 14563942549)) (node (lf 101717107957911) (lf 9298023806540972556346) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 1099000917242314812) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178765) (lf 7969795170742057713700) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 1008901980485435432) (lf 1319063) (lf 1319063)) (node (lf 139101174472891) (lf 1080987063925211232) (lf 139101174472891) (lf 139101174472891)) (node (lf 893029) (lf 7969624018563054534664) (lf 893029) (lf 893029)) (node (lf 3244369) (lf 6936804531906789441586) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 1080987066810892384) (lf 1098999263142969436) (lf 11074183301)) (node (lf 102815948431499) (lf 7084369473998944649260) (lf 102815948431499) (lf 102815948431499)) (node (lf 14765654156) (lf 1004403881905946644) (lf 14765654156) (lf 14765654156)) (node (lf 66528306044981) (lf 738667311950757900) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 44531361882121) (lf 105557948629008) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835161132335144) (lf 9298239972726016966702) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 48934106587207) (lf 909832139498405930) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056887) (lf 8117396136133673811988) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 85766739230748) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023607) (lf 9298086860234290741312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227941) (lf 9002857874867945439268) (lf 3227941) (lf 3227941))) (node (node (lf 6509830173) (lf 100060390408232) (lf 6509830173) (lf 6509830173)) (node (lf 516155) (lf 747672311309844488) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 7305649318299359805448) (lf 16040911047) (lf 16040911047)) (node (lf 3473761) (lf 1098976173398786098) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7305658333200028598407) (lf 102258474024976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009381) (lf 1008900880974020652) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412361) (lf 1004423673115541524) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 891789699281633292) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 981897974504865808) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376418857106) (lf 105561169854516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 936846585403932722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 7748569341049868779540) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 981870486714122268) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 117655797940296) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890961617) (lf 972892974609006674) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 9002956954059747770404) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 1008911876090232872) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119008) (lf 74774039224328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 7674647250169005228040) (lf 7181262891) (lf 7181262891)) (node (lf 3375481) (lf 8117540271112959230008) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 3539327) (lf 1098981670956924988) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1080983764853276712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 909804096918732812) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 7969885227341442498568) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 1135001672419213328) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 95665565106222) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1004418176631062564) (lf 6107619411) (lf 6107619411)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 819740897712603164) (lf 14429642899) (lf 14429642899)) (node (lf 64325524299797) (lf 864791188845625398) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 1099000916973879352) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952545) (lf 6936741473815424745508) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939732) (lf 1008900880973791272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 8265123247394833252438) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 120959097733212) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 9002983976757023670310) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73733) (lf 864786796906020910) (lf 945870278205522000) (lf 73733)) (node (lf 3825541129) (lf 8264925065921484406828) (lf 3825541129) (lf 3825541129)) (node (lf 13893197963) (lf 860277698713649172) (lf 13893197963) (lf 13893197963)) (node (lf 16443662547) (lf 6789068428839538032652) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611119757) (lf 113254932578320) (lf 11611119757) (lf 11611119757)) (node (lf 7583834159) (lf 1008901980485648430) (lf 7583834159) (lf 7583834159)) (node (lf 679957) (lf 936839988334166054) (lf 679957) (lf 679957)) (node (lf 139105067245757) (lf 7305712375291212873748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416458889) (lf 8043555121041219354652) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 7896134307331279798330) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 972886377539240006) (lf 8389402717) (lf 8389402717)) (node (lf 3326221) (lf 7305739405685070168100) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 100059182432296) (lf 1269911) (lf 1269911)) (node (lf 106115557073053) (lf 105014769737770) (lf 106115557073053) (lf 106115557073053)) (node (lf 827429) (lf 6789068426640514777096) (lf 827429) (lf 827429)) (node (lf 3424597) (lf 9002839868166017318962) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 783712100156669968) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 7084387488397454164012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912858300615) (lf 891794096455729172) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554908754148) (lf 7674611223571009454092) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1204243) (lf 1008911876090232848) (lf 1204243) (lf 1204243)) (node (lf 32439150206995) (lf 1008906378532012084) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215151126) (lf 1004423674591936554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007711) (lf 7453331363877431509012) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 1134992876326256668) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119913) (lf 9298140903429819285568) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 1098989372571549770) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 9002902910864219226148) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 1080963973643681832) (lf 1319069) (lf 1319069)) (node (lf 1564859) (lf 1004406080123928584) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 738665112927502344) (lf 15503777959) (lf 15503777959)) (node (lf 3162467) (lf 846777892263657528) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205138888510980100) (lf 117653515862032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365933) (lf 8265069181109560524844) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412305) (lf 1098959680724262932) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305946681) (lf 9002947933666353479692) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946329107) (lf 1135020364117164048) (lf 1946329107) (lf 1946329107)) (node (lf 31339638579221) (lf 119852807815220) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901719) (lf 1004421476105519154) (lf 8120901719) (lf 8120901719)) (node (lf 1958111) (lf 9002947938064399990804) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 7896134290838605381660) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109995) (lf 1080987063388209224) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 1004423677276291154) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 9003001990056021557284) (lf 3391803) (lf 3391803))) (node (node (lf 88253503491431971867082756) (lf 113254932742184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 178127595175940) (lf 860268902083624972) (lf 178127595175940) (lf 178127595175940)) (node (lf 16846250155) (lf 7305739390291907379208) (lf 16846250155) (lf 16846250155)) (node (lf 3473785) (lf 7674737350748855124028) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 123156241842192) (lf 936857581392625734) (lf 1138821)) (node (lf 1035927981531652258) (lf 123153356161064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973352521) (lf 1004418175020449804) (lf 5973352521) (lf 5973352521)) (node (lf 16040714415) (lf 7748569334452799012872) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 864786790262095888) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 8855256906177794457646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 990896932388569124) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 6789149498030877360148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659209) (lf 963856087935942684) (lf 10134659209) (lf 10134659209)) (node (lf 93091568025196665124454420) (lf 1008906378532159542) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029675210) (lf 945860937725395004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 8117333094534983532580) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 95661001654312) (lf 270363) (lf 270363)) (node (lf 68723839311901) (lf 8855446079352376918102) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1098999263142862940) (lf 1892547) (lf 1892547)) (node (lf 3195211) (lf 7453313361573549899818) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 100059182432291) (lf 9002983999846767853648) (lf 2483200005)) (node (lf 32438613270539) (lf 819749693805723692) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634058124478159274122) (lf 747678908379611156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 8053489680) (lf 5301985295) (lf 5301985295)) (node (lf 7583670313) (lf 8265105211006091182126) (lf 7583670313) (lf 7583670313)) (node (lf 958553) (lf 1004421475300212774) (lf 958553) (lf 958553)) (node (lf 141304224522429) (lf 801722104780570644) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828750302433935496) (lf 9297933718055750565916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 927847081589669952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 108858899685446) (lf 15101305051) (lf 15101305051)) (node (lf 3293461) (lf 9002839860469435924516) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 113254932578344) (lf 1237135) (lf 1237135)) (node (lf 864795044787617948) (lf 118760074371160) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 7748299118475156291592) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969885250431186681906) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 85766739034128) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 8043645201829859950636) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717255) (lf 945860935041040404) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913440996) (lf 9002812825677532119052) (lf 16913440996) (lf 16913440996))) (node (node (lf 5570453523) (lf 113254932742160) (lf 5570453523) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 963872580610506804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1099000916034355242) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105595) (lf 8117414150532183326740) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 8264979100320919928860) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1135012667536113728) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004418179583852624) (lf 1827031) (lf 1827031)) (node (lf 3506473) (lf 7748569349845961801764) (lf 3506473) (lf 3506473))) (node (node (lf 1843361) (lf 927843783054671912) (lf 1843361) (lf 1843361)) (node (lf 4362575929) (lf 936823495659749384) (lf 4362575929) (lf 4362575929)) (node (lf 1884388) (lf 7674593206973476683784) (lf 1884388) (lf 1884388)) (node (lf 3195245) (lf 891813888537444408) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9195012228) (lf 8053391376) (lf 9195012228) (lf 9195012228)) (node (lf 59927477723149) (lf 8265123224305089069100) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843385361) (lf 860280998322323492) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872496543863466033208) (lf 9002983962463372509196) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10537312403) (lf 117655797940240) (lf 10537312403) (lf 10537312403)) (node (lf 64325524299827) (lf 981897974504865844) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510288969) (lf 1098983324385181746) (lf 6510288969) (lf 6510288969)) (node (lf 8658067577) (lf 8117540251321749930004) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 9298140883638609985564) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029098) (lf 8043744299713359953998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005126304) (lf 1098993770618060882) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 8053653544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854519879) (lf 738667311078342668) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13429734148749317144620) (lf 7969822176946659196936) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3219847) (lf 7969930291925018607676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3489988643) (lf 972886378411655238) (lf 1204359)) (node (lf 2751782949) (lf 138546787581992) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 990896930777956364) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 9002947931467330224136) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887652997285959254020) (lf 1008901980485435408) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154485289) (lf 9297996778346138517550) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 90167202013220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366109) (lf 9002758786880050085908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563860617) (lf 1134992876326158364) (lf 14563860617) (lf 14563860617)) (node (lf 30239992635415) (lf 7600923351756606799930) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1004421476776607804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 6936777502612443775012) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 95662343831592) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 1008926171352268890) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 134155384815724) (lf 1990819) (lf 1990819)) (node (lf 3440975) (lf 8117504234619358806058) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000343173) (lf 123156241842228) (lf 8117540285406610391122) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 981879282806980652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832771213) (lf 860285395295158292) (lf 14832771213) (lf 14832771213)) (node (lf 2007157) (lf 6936714439023520940044) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 100063611633680) (lf 13892706439) (lf 13892706439)) (node (lf 4362412049) (lf 8855446057362144362542) (lf 4362412049) (lf 4362412049)) (node (lf 761877) (lf 860285396771553322) (lf 761877) (lf 761877)) (node (lf 1153060609606779068) (lf 7453313349478921994260) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 972878685320429704) (lf 9297942725255005323292) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35737953558581) (lf 105561169920064) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 945866978798223434) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 7748479277853414228004) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 8053489704) (lf 1826959) (lf 1826959)) (node (lf 1135011022429847708) (lf 1004384089891045384) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1958119) (lf 6272631650169745866760) (lf 1958119) (lf 1958119)) (node (lf 3318163) (lf 9002947954557074407474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 94560953106448) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 9298023798844391161900) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 972858889748545556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798647) (lf 828739304498331660) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 131948912115728) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 105557948629044) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 1004406082942500914) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105535) (lf 7969885233938512265236) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 7600923335263932383260) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 113257751363656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106389051217826615441096736) (lf 1004423677142073424) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244337) (lf 9002947946860493013028) (lf 3244337) (lf 3244337))) (node (node (lf 352291) (lf 102262634922024) (lf 352291) (lf 352291)) (node (lf 869299194305118368) (lf 1004421473286946824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449976939) (lf 7674611221371986198536) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 936849884811231288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885787659) (lf 819749693805658128) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 819750793317351470) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 1004403882979688484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389615707) (lf 6567779561946705330196) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175943) (lf 1080987063388209168) (lf 3691175943) (lf 3691175943)) (node (lf 33538930286629) (lf 1008923970718318644) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 891817741928415288) (lf 15101272279) (lf 15101272279)) (node (lf 8658034801) (lf 6272640672762163413028) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 94561490010152) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 9298122896727891165262) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 990910671653404760) (lf 876647) (lf 876647)) (node (lf 3522881) (lf 846767996659007526) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 1008919572671741992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 801717705861644300) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 7305757404690416893960) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 7969939299124273365052) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 9002983988851651575868) (lf 90117)) (node (lf 56628540203047) (lf 1080981565829988392) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 846753702135431180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 846751503984590856) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 1008900880973791248) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 963865983540690990) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 909832139095752740) (lf 16175079633) (lf 16175079633)) (node (lf 16980599027) (lf 7674584206371291693076) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 774704900767809564) (lf 1499287) (lf 1499287)) (node (lf 64325255864341) (lf 1135030259721961524) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 1004421476508172344) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 747687705345048612) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 927836086473162792) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 1008919574282502222) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 1098997069152944216) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 936839989206581286) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 95668450787374) (lf 9002947967751213940810) (lf 872488965)) (node (lf 3825541157) (lf 783720897994670124) (lf 3825541157) (lf 3825541157)) (node (lf 12175328519692063694858) (lf 1098983321835044876) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7718199347) (lf 9002983960264349253640) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049477) (lf 102258474123280) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154452497) (lf 8855301942174068244526) (lf 3154452497) (lf 3154452497)) (node (lf 7852499027) (lf 860285396503117862) (lf 7852499027) (lf 7852499027)) (node (lf 114852675792889672121417788) (lf 9002776801278559600660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416360585) (lf 774704902646890524) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669491) (lf 1008908577555415098) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 936857580520210502) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 801730900873592868) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 1080959575597105192) (lf 1319055) (lf 1319055)) (node (lf 103916399599773) (lf 9298240000213807661152) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 630578721870413832) (lf 7315693605) (lf 7315693605)) (node (lf 3162451) (lf 7674674294856513683506) (lf 3162451) (lf 3162451)))) (node (node (node (lf 738671712145571973) (lf 1135030262339436640) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 129205167038635) (lf 819749695013699628) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 860290892853379092) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 9002749775282748817420) (lf 8121131061) (lf 8121131061))) (node (node (lf 5435957261) (lf 927847081589604368) (lf 5435957261) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 837769590141796404) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 65426781003847) (lf 936842187357421610) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056863) (lf 828743702544842772) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 963856087936040988) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136297) (lf 8265105220901695832128) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 111063493083210) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 7674737337554715590692) (lf 3260709) (lf 3260709))) (node (node (lf 4362346513) (lf 927841584031383592) (lf 4362346513) (lf 4362346513)) (node (lf 516151) (lf 1004393985495842824) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 7674584199774221926408) (lf 16040911015) (lf 16040911015)) (node (lf 3490145) (lf 7305757431078695960632) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 105557411561488) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 1080958476085690412) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 105013293449236) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7748569336651822268428) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 1008919572671741968) (lf 14161436819) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 1135012667535654964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 945860937054306354) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 7969930269934786052116) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 1008892084880998428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 1008926169741606984) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345474265) (lf 1004421478253002834) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 972867686713983012) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 1080969471201902632) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1098983321566609416) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 7969795155348894924808) (lf 16040943819) (lf 16040943819)) (node (lf 3408249) (lf 972878681830260792) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 10939072528) (lf 7674755370644922777670) (lf 155659)) (node (lf 100617059360903) (lf 119854821228584) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 936825694683004940) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 891787500258377736) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 95661001654288) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 1135002771930906670) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421138) (lf 972882533879054372) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16846315739) (lf 738671709997269012) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 837755296490520604) (lf 12282159239) (lf 12282159239)) (node (lf 64324987297813) (lf 8265006136212335362102) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 1004411581171810364) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952513) (lf 7453250307880231714852) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939724) (lf 1080958476085461032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 8855419057754612645974) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 120953527591004) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 6789203553321033809962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 1080959579020197934) (lf 9002956978249003581520) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 8855220876281263800364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15772377291) (lf 738671709124853780) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 6936642381429482881036) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907278172292) (lf 117653515960336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686673) (lf 95665565270062) (lf 7583686673) (lf 7583686673)) (node (lf 7852417045) (lf 945860936248999974) (lf 7852417045) (lf 7852417045)) (node (lf 139105067049149) (lf 7674647256766074994708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14563942537) (lf 8264916049926136627228) (lf 14563942537) (lf 14563942537)) (node (lf 135801968418983) (lf 8265123232001670463546) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 1004421477447696454) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 7674674287159932289060) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 102258474123304) (lf 1269903) (lf 1269903)) (node (lf 139101174472877) (lf 105015306608690) (lf 139101174472877) (lf 139101174472877)) (node (lf 2007269) (lf 6936642379230459625480) (lf 2007269) (lf 2007269)) (node (lf 3424599) (lf 7674692309255023198258) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617434119) (lf 85765396856848) (lf 2617434119) (lf 2617434119)) (node (lf 8633913990596238000266) (lf 8264979109117012951084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 909832138022010900) (lf 131405666967755) (lf 131405666967755)) (node (lf 16913441010) (lf 765688909715030028) (lf 16913441010) (lf 16913441010))) (node (node (lf 3422724115) (lf 1080969471201902608) (lf 3422724115) (lf 3422724115)) (node (lf 63225878454323) (lf 1135007169977434164) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038939215052822) (lf 105014769844266) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974943) (lf 7674692292762348781588) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 819740898920677404) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023593) (lf 1008911877701107776) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 1098989367538212938) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 7674755351953225105444) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 100063611633704) (lf 12953329821) (lf 12953329821)) (node (lf 1564855) (lf 891787499385962504) (lf 1564855) (lf 1564855)) (node (lf 16108011748) (lf 9002749773083725561864) (lf 16108011748) (lf 16108011748)) (node (lf 3195235) (lf 9002857885863061717048) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79791760605864921497911300) (lf 119852807553040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234829) (lf 8043744281021662281772) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434513) (lf 1099000914557960212) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515480) (lf 7969939272735994298380) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 29139004465157) (lf 981902372551442448) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864371) (lf 123151745351732) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 990896933328093234) (lf 53332287348809) (lf 53332287348809)) (node (lf 1958079) (lf 7969939277134040809492) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 8043708243428550230044) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109979) (lf 123153356161096) (lf 138001260109979) (lf 138001260109979)) (node (lf 9445746397716005191888) (lf 115461539594322) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506491) (lf 1098968476817391652) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044227608610) (lf 117653516124200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 666609717040283660) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 7453313342881852227592) (lf 15772246187) (lf 15772246187)) (node (lf 3506553) (lf 7969885255928744820796) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 9002947965552190685254) (lf 1204357)) (node (lf 1035923583015338118) (lf 1135030259721961512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 972882532268441612) (lf 5436416009) (lf 5436416009)) (node (lf 1974385) (lf 7969930263337716285448) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 95662343831568) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 9297978763947629002798) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 990882084351082532) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 6936723450620822208532) (lf 2072701) (lf 2072701))) (node (node (lf 12416376981) (lf 1008892084880736284) (lf 12416376981) (lf 12416376981)) (node (lf 93091568025198314593222676) (lf 100063611781174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191345281055680184474) (lf 1004418178241675324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 765702103854563364) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 819750793317302312) (lf 270359) (lf 270359)) (node (lf 33538661785629) (lf 1008923972329013334) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 1099000919389798492) (lf 1892515) (lf 1892515)) (node (lf 3244363) (lf 7969822195638356869162) (lf 3244363) (lf 3244363)))) (node (node (node (lf 172037) (lf 4832264227) (lf 990906274479308880) (lf 172037)) (node (lf 58827831877675) (lf 837764092583641132) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832771275) (lf 1004393986301149204) (lf 14832771275) (lf 14832771275)) (node (lf 16846315699) (lf 6272631652368769122316) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 138546787024912) (lf 11745222795) (lf 11745222795)) (node (lf 4362444817) (lf 963865985822670894) (lf 4362444817) (lf 4362444817)) (node (lf 729109) (lf 1098983323579875366) (lf 729109) (lf 729109)) (node (lf 139104664395965) (lf 9002812830075578630164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972865490509791368) (lf 783712100559470620) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651826838) (lf 963875879145504832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 1098987168514957382) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211543) (lf 7305757420083579682852) (lf 3211543) (lf 3211543))) (node (node (lf 1564823) (lf 117653515960360) (lf 1564823) (lf 1564823)) (node (lf 1135012671898730668) (lf 12818677855) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449927719) (lf 7969660047360073564168) (lf 7449927719) (lf 7449927719)) (node (lf 3440987) (lf 9002902918560800620594) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 1008892084880637968) (lf 11208302727) (lf 11208302727)) (node (lf 4094009387) (lf 8265006130714777223212) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 945837291984273428) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 7305739392490930634764) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 117653516124176) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 1008908577555300404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 860288695843356722) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105591) (lf 846758101054357524) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 837755300651417628) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 981897974504865864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 972891881539829840) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 7969930278730879074340) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 963872580610506792) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241696) (lf 945830694914506760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1966310) (lf 7969741112153366380552) (lf 1966310) (lf 1966310)) (node (lf 3244397) (lf 9002902921859335503928) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 138546786926608) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 9298140892434703007788) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 860285396368900132) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259286072) (lf 1098955282677858316) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537312389) (lf 1008926169741606928) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 1008919572671742004) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 1099000916571226162) (lf 8120967257) (lf 8120967257)) (node (lf 8658067569) (lf 9002983966861419020308) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730843) (lf 9298167905236374257692) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 8265105228598277226574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397715736690848) (lf 1098993765584724050) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408193) (lf 7674674288259443916838) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 138546787188776) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027664488512367419398) (lf 1004392886252634124) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13429788193594314407980) (lf 8117396129536604045320) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375485) (lf 8117504244514963456060) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204363) (lf 100059182333987) (lf 9002983994349209714758) (lf 1204363)) (node (lf 31338833174565) (lf 783720896652492844) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246157188972619) (lf 990868890211549196) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17248952529) (lf 7969939270536971042824) (lf 17248952529) (lf 17248952529))) (node (node (lf 9887652997286160605188) (lf 1080959575597105168) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362461229) (lf 864786790799114286) (lf 4362461229) (lf 4362461229)) (node (lf 729171) (lf 122606553235492) (lf 729171) (lf 729171)) (node (lf 68727329366077) (lf 6567806583544469602324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14564139159) (lf 6420241642551826022428) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730989123407855638) (lf 8043645209526441345082) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 990896933999181884) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 7305712384087305895972) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 927837185984806952) (lf 188431) (lf 188431)) (node (lf 95509714816837451367415836) (lf 9298167939321234718810) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8929278100447367282850) (lf 6051162634893771505672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 936842188229836842) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 123156241842248) (lf 9002984000946279481426) (lf 11074084997)) (node (lf 102816082665643) (lf 1008900880973856812) (lf 102816082665643) (lf 102816082665643)) (node (lf 14765654218) (lf 1004400583371014164) (lf 14765654218) (lf 14765654218)) (node (lf 66528306159669) (lf 7305649320498383061004) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892968591) (lf 864793387331960848) (lf 13892968591) (lf 13892968591)) (node (lf 7583834153) (lf 1008901982096457774) (lf 7583834153) (lf 7583834153)) (node (lf 7852498965) (lf 1004400584847409194) (lf 7852498965) (lf 7852498965)) (node (lf 1139548161054572732) (lf 7674674278363839266836) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 972878685320413320) (lf 819740897712701468) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 31339772813353) (lf 1135012667535720512) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 972888583004946506) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 7969840206738331500580) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 138546787024936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898615964) (lf 860277697908342792) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 2023655) (lf 6567779555349635563528) (lf 2023655) (lf 2023655)) (node (lf 3375457) (lf 9002956961756329164850) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 95660598951952) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 927836086473392172) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 1004421474092253204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 846753703007846412) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 8053653520) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 981890277923356724) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 1004411580500721714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 9002902902068126203924) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 8265006121918684200988) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1135020364117164104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537184) (lf 114356457824336) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326257) (lf 7969939285930133831716) (lf 3326257) (lf 3326257))) (node (node (lf 417827) (lf 105557948629032) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 990866691188293640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255283307) (lf 765686710691774472) (lf 8255283307) (lf 8255283307)) (node (lf 3457393) (lf 9002947957855609290808) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033271307) (lf 837764092583575568) (lf 5033271307) (lf 5033271307)) (node (lf 103365704237220) (lf 837765192095268910) (lf 103365704237220) (lf 103365704237220)) (node (lf 12396716473473078722576) (lf 860290893927120932) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389615675) (lf 6789140490831622602772) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 123153356161040) (lf 5838921751) (lf 5838921751)) (node (lf 33538930286613) (lf 1135024762163740724) (lf 33538930286613) (lf 33538930286613)) (node (lf 15034163414) (lf 936849883938816056) (lf 15034163414) (lf 15034163414)) (node (lf 8658034785) (lf 6567788577942053109796) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719763613) (lf 819749693805658152) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 8265123242996786741326) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 1004423677678944344) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 9002857875967457067046) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080977167783411752) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 1004400582834143244) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 7674692286165279014920) (lf 7449960527) (lf 7449960527)) (node (lf 3506557) (lf 945859283089244220) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 990895279363031100) (lf 286725)) (node (lf 56628003266567) (lf 117655797940264) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 891817738975625228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 9002857859474782650376) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 1080958476085461008) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 1008901980485484590) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430990) (lf 936838888822538276) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980599019) (lf 7748371182666264117268) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 783712100156768284) (lf 1761431) (lf 1761431)) (node (lf 33538661720085) (lf 131949449314356) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139091) (lf 990893079467360312) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 9002758795676143108132) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 963864884028997672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 9298167932724164952142) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1098997064119607384) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 9002947947960004640806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 819750800632234030) (lf 7969939306820854759498) (lf 1409359877)) (node (lf 2751766537) (lf 7600842279266732589100) (lf 2751766537) (lf 2751766537)) (node (lf 14698537163) (lf 1098955282677751820) (lf 14698537163) (lf 14698537163)) (node (lf 16577896691) (lf 9003001974662858768392) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 105557411659792) (lf 10537246853) (lf 10537246853)) (node (lf 7583686697) (lf 864786794020339758) (lf 7583686697) (lf 7583686697)) (node (lf 6241804309) (lf 860288695038050342) (lf 6241804309) (lf 6241804309)) (node (lf 114852675792886373586534460) (lf 6789203541226405904404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14563844233) (lf 7600833263271384809500) (lf 14563844233) (lf 14563844233)) (node (lf 101717107859607) (lf 102262635036730) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 945864779774967878) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 9002812838871671652388) (lf 3260685) (lf 3260685))) (node (node (lf 1564833) (lf 95665565057064) (lf 1564833) (lf 1564833)) (node (lf 139100906021037) (lf 1135030259722158176) (lf 139100906021037) (lf 139100906021037)) (node (lf 958565) (lf 6051198663690790535176) (lf 958565) (lf 958565)) (node (lf 3195219) (lf 7969822200036403380274) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1105927) (lf 85764591550480) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8264961094718503436332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 1004406080929234964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 6789149493632830849036) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957257) (lf 963875879145439248) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 864791188308672564) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 972882534281707562) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 9002839851673342902292) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 1008892084880834588) (lf 10537361555) (lf 10537361555)) (node (lf 35737953542185) (lf 963875881427320896) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 111057922941002) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 7969885242734605287460) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 963870381587218472) (lf 6509830161) (lf 6509830161)) (node (lf 516143) (lf 1004400582565707784) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 7969732104954111623176) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 7674692312553558081592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 4832165904) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234853) (lf 94566053642284) (lf 7315234853) (lf 7315234853)) (node (lf 44535523123217) (lf 81371108990996) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577650871) (lf 7969930265536739541004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1080977167783411728) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 113254932742196) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510288983) (lf 1004418177570586674) (lf 6510288983) (lf 6510288983)) (node (lf 2023647) (lf 8117504222524730900500) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 85769960620060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001394393259) (lf 119854821228616) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890961569) (lf 990907379560972370) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359031) (lf 9002983975657512042532) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 105561169854504) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1098953083654496264) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3424633) (lf 9002983986652628320312) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 9518673074317735018500) (lf 94568939094032) (lf 7969930297422576746566) (lf 9518673074317735018500)) (node (lf 127005875364007) (lf 1135026961187029032) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 945860934504169484) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 9002902895471056437256) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 819750793317302288) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 7084369475098456277038) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 972867685841567780) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 9002749779680795328532) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 864776894657396764) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 8855301946572114755638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410684874907) (lf 909832140706365500) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 7674611236765148987428) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 94566053412904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221912093) (lf 981902374564741206) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 122610311331932) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 801734199408476202) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 95668451344430) (lf 8117540284307098763344) (lf 2483134469)) (node (lf 1400875) (lf 783720901215895596) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1004392886789505044) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 7674512144379207122956) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 123151745187856) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 1135002771931070510) (lf 4362444841) (lf 4362444841)) (node (lf 761945) (lf 945847187588923430) (lf 761945) (lf 761945)) (node (lf 141304224719069) (lf 7748434233061047418900) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14564139169) (lf 8855211860285916020764) (lf 14564139169) (lf 14564139169)) (node (lf 7010591510958326464662) (lf 9298167921729048674362) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 990900776048754758) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490065) (lf 7969822192339821985828) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 105557411659816) (lf 1564827) (lf 1564827)) (node (lf 139101174472861) (lf 105015709261880) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876133) (lf 7305577260705321746440) (lf 1876133) (lf 1876133)) (node (lf 3473751) (lf 846774593728774194) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 837755296490422288) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 864785691287486508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 909808494965243924) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443654372) (lf 7969795157547918180364) (lf 16443654372) (lf 16443654372))) (node (node (lf 5570207763) (lf 105561169854480) (lf 5570207763) (lf 5570207763)) (node (lf 92484965266054652776169490) (lf 864793387331960884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748167) (lf 1098983323848310826) (lf 119311441748167) (lf 119311441748167)) (node (lf 909407) (lf 7748479269057321205780) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 7084387479601361141788) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 9298167925027583557696) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1099000918181838922) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 7969903257133114802212) (lf 3309863) (lf 3309863))) (node (node (lf 15100813469) (lf 864793387331960872) (lf 15100813469) (lf 15100813469)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 16108011748) (lf 6789149491433807593480) (lf 16108011748) (lf 16108011748)) (node (lf 3309923) (lf 7674737348549831868472) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205152082650513412) (lf 123151745089552) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 8265105209906579554348) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 860278799299035172) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872528070710259515448) (lf 9002956940865608237068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3557007381) (lf 1008923970718318608) (lf 3557007381) (lf 3557007381)) (node (lf 33538661834789) (lf 8053653556) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769431) (lf 990889780932476978) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445859000902036996286) (lf 8117513229723985657876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 8265069172313467502620) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260044443) (lf 1135030259721961544) (lf 138001260044443) (lf 138001260044443)) (node (lf 8302034753247350751392) (lf 115455969452114) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 6789167522324991524902) (lf 3522875) (lf 3522875))) (node (node (lf 88255274378863047984037892) (lf 123151745351720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1004384090159480844) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 7674674271766769500168) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539321) (lf 891816087560699964) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 94568939094056) (lf 7969939304621831503942) (lf 1335429)) (node (lf 1035927981061849222) (lf 131949449314344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286921) (lf 972854491702034444) (lf 5973286921) (lf 5973286921)) (node (lf 7584194641) (lf 8117504215927661133832) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 927837185984806928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 8264979110216524578862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1004423674189283364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727732084845) (lf 7674593213570546450452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14563860629) (lf 1080949679992406044) (lf 14563860629) (lf 14563860629)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 972882535489667132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 9002776810074652622884) (lf 3252619) (lf 3252619))) (node (node (lf 778273) (lf 837765192095219752) (lf 778273) (lf 778273)) (node (lf 68723570810925) (lf 9298167937122211463254) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 134153237332076) (lf 1990891) (lf 1990891)) (node (lf 3342667) (lf 846770195682263082) (lf 3342667) (lf 3342667)))) (node (node (node (lf 303109) (lf 117653515960355) (lf 9003002014245277368400) (lf 303109)) (node (lf 90068884532267570048622626) (lf 864785690750517292) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14027415693) (lf 860280997248581652) (lf 14027415693) (lf 14027415693)) (node (lf 16309182643) (lf 6567779557548658819084) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 864791188308672528) (lf 13892706443) (lf 13892706443)) (node (lf 7583834157) (lf 8265123225404600696878) (lf 7583834157) (lf 7583834157)) (node (lf 7852466197) (lf 1098969576328912934) (lf 7852466197) (lf 7852466197)) (node (lf 1153060609606975708) (lf 6936804515414115024916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 972878685320429716) (lf 7084333436405832597532) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653868811560468630) (lf 1008911876090298432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1099000917913403462) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 7453331372673524531236) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 123151745187880) (lf 1826967) (lf 1826967)) (node (lf 1135012671898730652) (lf 630578720997998600) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798631) (lf 9002677715489687502856) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 9002920932959310135346) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 1080949679992307728) (lf 13355786375) (lf 13355786375)) (node (lf 3020251149) (lf 8855301941074556616748) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 1004418175557320724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 7674674273965792755724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 119852807815184) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 102262634922036) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 1004403883919212594) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105583) (lf 9002857866071852417044) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 1008919572671742024) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 972891875097378896) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8117504231320823922724) (lf 3309867) (lf 3309867))) (node (node (lf 303139) (lf 1008908577555300392) (lf 303139) (lf 303139)) (node (lf 106115557171361) (lf 1004418174752014344) (lf 106115557171361) (lf 106115557171361)) (node (lf 1966308) (lf 9002758780282980319240) (lf 1966308) (lf 1966308)) (node (lf 3309933) (lf 7969903268128231079992) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1006739467) (lf 783720896249823248) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 1008900882584829996) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771784) (lf 1004400584444756004) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13872528070710125068344) (lf 6125057704176870785044) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85771907383428) (lf 119854821228560) (lf 85771907383428) (lf 85771907383428)) (node (lf 64324987412517) (lf 113257751363636) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 860290895269298232) (lf 8120901705) (lf 8120901705)) (node (lf 8658067553) (lf 9003001981259928535060) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 1134992876326813724) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 8855401038958056620110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 7969822193439333613606) (lf 3440961) (lf 3440961))) (node (node (lf 125355869642914) (lf 963883575726948392) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736550504451858438) (lf 860280996711710732) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13429788191944845590572) (lf 828737105475076104) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391869) (lf 936852083834486844) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335443) (lf 8053391395) (lf 9003002008747719229510) (lf 1335443)) (node (lf 22542605918217) (lf 6715398563727063498796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290619402) (lf 1004423672578670604) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140753663541456) (lf 9002956938666584981512) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 95118293049483) (lf 95665565057040) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485265) (lf 7600923345159537033262) (lf 3154485265) (lf 3154485265)) (node (lf 7852466259) (lf 1098983323445657636) (lf 7852466259) (lf 7852466259)) (node (lf 68727329235005) (lf 6789167512429386874900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805747849) (lf 774704901304713244) (lf 10805747849) (lf 10805747849)) (node (lf 93696104730989123407757334) (lf 8265006138411358617658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321755) (lf 105015977803836) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 7453286336677250744356) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 963865983540641832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115557187757) (lf 1080983765390327898) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069)) (node (lf 3490127) (lf 9002947950159027896362) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 1008919577168183374) (lf 9003002015344788996178) (lf 10000375941)) (node (lf 96218878664843) (lf 94566053478444) (lf 96218878664843) (lf 96218878664843)) (node (lf 13960298636) (lf 828743699524943892) (lf 13960298636) (lf 13960298636)) (node (lf 8389599349) (lf 7674584201973245181964) (lf 8389599349) (lf 8389599349))) (node (node (lf 927837190347636870) (lf 1080966172666970128) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583637521) (lf 9298167915131978907694) (lf 7583637521) (lf 7583637521)) (node (lf 958485) (lf 860288695306485802) (lf 958485) (lf 958485)) (node (lf 1153060609204125884) (lf 7748461254658811691028) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269787) (lf 837755296490618908) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 7896134310629814681664) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 972888576562495562) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 8117414159328276348964) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 837769590141796392) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 738665112055087112) (lf 1564735) (lf 1564735)) (node (lf 1892551) (lf 6789140484234552836104) (lf 1892551) (lf 1892551)) (node (lf 3408225) (lf 9002983983354093436978) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 3489988624) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 963864884029227052) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 990896931314827284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 7674737324360576057356) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 138546787188752) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620322978) (lf 1008911876090232884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 909832140035276850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056431) (lf 7674755343157132083220) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 864776898415689756) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 981902372551442504) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 1098992666073096272) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162419) (lf 8117513238520078680100) (lf 3162419) (lf 3162419))) (node (node (lf 1351843) (lf 963875879145439272) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545760) (lf 1004423672310235144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 6789203534629336137736) (lf 7315742795) (lf 7315742795)) (node (lf 3482023) (lf 7969939296925250109496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 864785690750451728) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 864786790262145070) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 1004406082002976804) (lf 15101206735) (lf 15101206735)) (node (lf 8255332411) (lf 6936714443421567451156) (lf 8255332411) (lf 8255332411))) (node (node (lf 10256777044238822162438) (lf 1135030259721961488) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 64325524332597) (lf 1008926169741606964) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 945860937456959544) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 6789149506826970382372) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 837764092583575592) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 981897976518230094) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 118760074477656) (lf 942187) (lf 942187)) (node (lf 3178821) (lf 7969885243834116915238) (lf 3178821) (lf 3178821))) (node (node (lf 30239724216359) (lf 113257751363624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 860288693293219852) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 7748479262460251439112) (lf 7449927727) (lf 7449927727)) (node (lf 3539325) (lf 9002956967253887303740) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 9003002003250161090620) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 909832137485139980) (lf 5436416071) (lf 5436416071)) (node (lf 16175194287) (lf 7674737322161552801800) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 94566053412880) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 1080959575597154350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 945860936114782244) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 7969732111551181389844) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 85765396955164) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299813) (lf 138546787582004) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439131) (lf 1098983324787834936) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050817) (lf 6567806592340562624548) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 981879282806915112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 1135020364117508174) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 1099000919121363032) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 9002956955159259398182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 837765199141748782) (lf 8117513262709334491216) (lf 2483101701)) (node (lf 31338833158153) (lf 8043564137036567134252) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 1099000914021089292) (lf 15772278987) (lf 15772278987)) (node (lf 16846332147) (lf 6051198665889813790732) (lf 16846332147) (lf 16846332147))) (node (node (lf 11610988677) (lf 4832264208) (lf 11610988677) (lf 11610988677)) (node (lf 4362461201) (lf 9298023799943902789678) (lf 4362461201) (lf 4362461201)) (node (lf 958547) (lf 909818390569893926) (lf 958547) (lf 958547)) (node (lf 139105067245789) (lf 6936777493816350752788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14564139157) (lf 7895981168451274506268) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669479) (lf 1135009369000837178) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293453) (lf 6936804524210208047140) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 1135002771930857512) (lf 1826977) (lf 1826977)) (node (lf 139100906021021) (lf 105013293342740) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 6567707497755597504520) (lf 7852564517) (lf 7852564517)) (node (lf 3227987) (lf 828760195219259442) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617319431) (lf 774704900767711248) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 819749698234925100) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 891817739512496148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 6567806579146423091212) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82209907356971112272592904) (lf 981890277923356688) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 963870381587218484) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151174) (lf 990896932791222314) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007727) (lf 7305757411287486660628) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 85769960456220) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023605) (lf 8265123235300205346880) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 122609103372362) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 891802893421166628) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 1008906378532012072) (lf 6510092321) (lf 6510092321)) (node (lf 1581247) (lf 860288693024784392) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 8117306057544056471560) (lf 16577781927) (lf 16577781927)) (node (lf 3539297) (lf 7969840217733447778360) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061023700435124228) (lf 113254932480016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094009357) (lf 8043708252224643252268) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 1098983322371915796) (lf 62128917192783) (lf 62128917192783)) (node (lf 1112522164304265398) (lf 936825695555420172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29139004465171) (lf 113257751363600) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 117653516124212) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 972882534818578482) (lf 5973401673) (lf 5973401673)) (node (lf 2023615) (lf 936830093601931284) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 1134992876326420508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 1135026961187029064) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474209) (lf 990907373118521426) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359035) (lf 990882085223497764) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 1135012667535654952) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1099000913752653832) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 6936804508817045258248) (lf 16846250187) (lf 16846250187)) (node (lf 3449251) (lf 9003002001051137835064) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 95668450738192) (lf 8117504250012521594950) (lf 1106053)) (node (lf 819750800901554310) (lf 1080987063388209192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 945832893937762316) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7674755336560062316552) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 837765192095219728) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 8264961095818015064110) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 1004421475165995044) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 6567788569145960087572) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 85766739132444) (lf 14429905047) (lf 14429905047)) (node (lf 93091568007182266614972436) (lf 864791192066850870) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003407855771) (lf 936852082962071612) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 7969759141945038684196) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 1135001672419213352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311917) (lf 9298140915524447191126) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 1098999268176199772) (lf 1990887) (lf 1990887)) (node (lf 3162443) (lf 9002812842170206535722) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106501) (lf 1135002774548742190) (lf 972891875969794128) (lf 106501)) (node (lf 32438747504683) (lf 9297942734051098345516) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 860278798225293332) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 666609717912698892) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 131948911951888) (lf 5301739535) (lf 5301739535)) (node (lf 3020234769) (lf 9298086850338686091310) (lf 3020234769) (lf 3020234769)) (node (lf 7852499033) (lf 972868785353195558) (lf 7852499033) (lf 7852499033)) (node (lf 141304224719037) (lf 7969795161945964691476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14564139145) (lf 774704905868115996) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651925158) (lf 1135009369001230394) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 1004423676470984774) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 828752498637864996) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 4832264232) (lf 1826971) (lf 1826971)) (node (lf 139100905906333) (lf 115461539487826) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547813) (lf 7674512142180183867400) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 9002857882564526833714) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 864776894657298448) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 936830092729516052) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554908754148) (lf 801717706734059532) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570256915) (lf 1135012667535654928) (lf 5570256915) (lf 5570256915)) (node (lf 92487031319406406334308386) (lf 102259413696564) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 1098971775352168490) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138689183988937637950) (lf 7969840197942238478356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 837755297430192156) (lf 14698111123) (lf 14698111123)) (node (lf 12886417590) (lf 1080969471739166784) (lf 12886417590) (lf 12886417590)) (node (lf 1827035) (lf 945870277333106768) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 9002920925262728740900) (lf 3326247) (lf 3326247))) (node (node (lf 1581217) (lf 102259413696552) (lf 1581217) (lf 1581217)) (node (lf 1581121) (lf 909801897895477256) (lf 1581121) (lf 1581121)) (node (lf 16108011748) (lf 7305658325498614562824) (lf 16108011748) (lf 16108011748)) (node (lf 3178861) (lf 7969885253729721565240) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740205152083120300036) (lf 131948911853584) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 963864886311043116) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 1004393987374891044) (lf 53331750363153) (lf 53331750363153)) (node (lf 113643749955258445950812216) (lf 972854492574449676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836931262867980292) (lf 1080981565829988368) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661834773) (lf 138546787188788) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882121) (lf 122607492759602) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 8265123215508996046876) (lf 103914386186381) (lf 103914386186381)) (node (lf 7010609527555859234970) (lf 138546787582024) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005191840) (lf 122609640243282) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277117) (lf 9002812839971183280166) (lf 3277117) (lf 3277117))) (node (node (lf 88255274414891845003001860) (lf 131948912115752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 860277698176778252) (lf 56630151028807) (lf 56630151028807)) (node (lf 110016824881924623630630956) (lf 7748461248061741924360) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3187075) (lf 7674755365147364638780) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 95668450738216) (lf 8117540278809540624454) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1135039055815114792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039095304) (lf 1004421473555382284) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13577380161132323242064) (lf 936823496532164616) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997286160605194) (lf 963865983540641808) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 8855274920576303972398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 105014367191076) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926889558125) (lf 7748380189865518874644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416376969) (lf 85769960357916) (lf 12416376969) (lf 12416376969)) (node (lf 31339772796967) (lf 864793387868880954) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 972880879981101116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 6789203550022498926628) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 864786790262095912) (lf 221207) (lf 221207)) (node (lf 68723570810909) (lf 8855446081551400173658) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 134148204101727) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 7674755355251759988778) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 123151745187875) (lf 1098992666073202768) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 94562832252972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832722061) (lf 1004396185324437524) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 6789140486433576091660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 1080963973643681808) (lf 11745222791) (lf 11745222791)) (node (lf 7583670289) (lf 9298140893534214635566) (lf 7583670289) (lf 7583670289)) (node (lf 958557) (lf 1099000915765919782) (lf 958557) (lf 958557)) (node (lf 1153060609606975676) (lf 7305739396888977145876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878684649324680) (lf 8855220867485170778140) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1515577) (lf 1080969471201968192) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 936859779543466058) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7674692301558441803812) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 131948911951912) (lf 1564815) (lf 1564815)) (node (lf 9298023808194401632412) (lf 666607518017028104) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 7969930286427460468786) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 1134992876326060048) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 864785694508711980) (lf 7315234859) (lf 7315234859)) (node (lf 8191291231262545068174) (lf 972882532805312532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 7969822179145682452492) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 123151745351696) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 1135009369000722484) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 860290894866645042) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 7674737328758622568468) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 864776895194464284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 1080977167783411784) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537232) (lf 990906273606893648) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359023) (lf 936838889694953508) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 1080966172666970152) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 972852292678778888) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 6789167505832317108232) (lf 1925227) (lf 1925227)) (node (lf 3342701) (lf 7969930289725995352120) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1812045835) (lf 94561490010128) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059277) (lf 9298167914032467279916) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 860288694903832612) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389615723) (lf 6272631656766815633428) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691175955) (lf 1135026961187029008) (lf 3691175955) (lf 3691175955)) (node (lf 64324987412501) (lf 1135020364117164084) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 1004406083345154104) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658067521) (lf 1098959680724369428) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 783720896249823272) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 963883578008715342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 990910678095855704) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 828753598149492774) (lf 3506497) (lf 3506497))) (node (node (lf 125355399856260) (lf 981897974504865832) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736550504854511622) (lf 860285394758287372) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13429788193594314358828) (lf 9002839845076273135624) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3416479) (lf 9002947960054632546364) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 7158066364012550996100) (lf 10939727912) (lf 7969930299621600002122) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 6862972516317008347180) (lf 3825541159) (lf 3825541159)) (node (lf 1486246156383641610) (lf 105012756578316) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1990771) (lf 8117540244724680163336) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 1135002771930857488) (lf 10537246859) (lf 10537246859)) (node (lf 7583686701) (lf 7896071250339426730030) (lf 7583686701) (lf 7583686701)) (node (lf 5973368853) (lf 1098968476817285156) (lf 5973368853) (lf 5973368853)) (node (lf 68726792364093) (lf 6936741465019331723284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416458901) (lf 6715389547731715719196) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 864793391090106426) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1098983325056270396) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326217) (lf 7674647265562168016932) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 981880382318559272) (lf 1319067) (lf 1319067)) (node (lf 106115557187741) (lf 9298239996915272777818) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 972870985248866346) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 1008926174237950042) (lf 9003002018643323879512) (lf 11074117765)) (node (lf 129204361732267) (lf 1135001672419278892) (lf 129204361732267) (lf 129204361732267)) (node (lf 14765605004) (lf 860288693830090772) (lf 14765605004) (lf 14765605004)) (node (lf 68727597867061) (lf 7969732107153134878732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957193) (lf 1135009369000722448) (lf 1140957193) (lf 1140957193)) (node (lf 7583834129) (lf 1080959576134516782) (lf 7583834129) (lf 7583834129)) (node (lf 12544308438262711205908) (lf 860290894329774122) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1056891) (lf 7969822183543728963604) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 864776894657495068) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558569) (lf 8265069192104676802624) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 990902981514461258) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 846766897147379748) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 864791188308672552) (lf 4362346525) (lf 4362346525)) (node (lf 532543) (lf 1004392885984198664) (lf 532543) (lf 532543)) (node (lf 1892519) (lf 6936714436824497684488) (lf 1892519) (lf 1892519)) (node (lf 3440993) (lf 9003001997752602951730) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 100059182333968) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 981879282807144492) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 990873288258060308) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 7969885229540465754124) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 963883575726948368) (lf 12013756563) (lf 12013756563)) (node (lf 1089971177395601554) (lf 1080969471201902644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 1004413779524010034) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056415) (lf 9002920916466635718676) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 9298023790048298139676) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 1008923970718318664) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471083827036192) (lf 972892981051457618) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375413) (lf 945846088949710884) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 981890277923356712) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151776) (lf 105012488142856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 7305712368694143107080) (lf 7315742763) (lf 7315742763)) (node (lf 3252619) (lf 9002956965054864048184) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 94562832187408) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237196) (lf 95662343880750) (lf 103365704237196) (lf 103365704237196)) (node (lf 16174948559) (lf 891817740586237988) (lf 16174948559) (lf 16174948559)) (node (lf 8255266875) (lf 7305649324896429572116) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237139) (lf 131949449314320) (lf 1237139) (lf 1237139)) (node (lf 31339638464533) (lf 1135026961187029044) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 1004418177973239864) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 7674593222366639472676) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 864785690750451752) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 9298140911126400680014) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 118754504335448) (lf 876579) (lf 876579)) (node (lf 3195205) (lf 7969930279830390702118) (lf 3195205) (lf 3195205))) (node (node (lf 30239321546759) (lf 981902372551442472) (lf 30239321546759) (lf 30239321546759)) (node (lf 963883583311200390) (lf 828739303625916428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 7969840191345168711688) (lf 7449731119) (lf 7449731119)) (node (lf 3359103) (lf 8117540273311982485564) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p28886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c28945178a9e145a2b6c54d0ad915ae2a6856a8ae315342b8513f87c644fa886c3e7221943de0f090f6a2a316bc86750d983964362841c5512105063e0f1818ea11f0f2c84745f783be17da8a7c5ab0c91453602b8212a29712f479851498b56451e2e6858f0c9145161518a888f5f1f143d7514384760dba7c3c14903093a5e74b8f86a283073c1ef428f8dda0a3c0dd513f80be1724202513d816e02cc00f513b8a8a1c042ad5139855e0ac44654eeb8962129c25e8eea892b0f9c24a4e97894e12f474b51378df613cc2959121038244d63e381610e6f1dec39b513382861a042448500a2631a241b8455f8a8a157a897c4f309d22802896c5510a9a13ea895c5bf0ba144a630186010b35449e1e581030659449633591238f7e1f963f387e4a24315140e0852b0ab5447e2df85cca23b3bd4254903ca2371b4c36d86b4892b18d424a51198e061ada7c3ce9909523e1a7feced509523ff224ac0e30929445e1f285eb0b350dce1e48372a22b067c0d48130a227036424b5111a216443e0298214a21b153c2a88490a217171c2e186eca21308ec1b842d183b60b42883c1c9026144161558aa4a2070f9c06c84949ebb3d7474284a11d113d7625c84a91eb93f763818fdca2030f9c24a471d8f721c7287fc103066543f61f185bd080143ee0ef85bf04210dd61e48374a1f30f243448374a1ef17ac046824aa1eb1bc431f86a0852f0f3414b41f983ba16bc0fc50f38526183c305859aa1e3076403c823887c31c341f050efa0da1c82876c0c3018a3672875c6f30d4143a608284dca1cf076403e8238a1c7077413c90e28f071ee43c150e5833e06a409c47318f721cc20f9c03f03e5438e01f81f8a1c31acc325505b8b92416a86fc0ed02c14376279855aa1b71c340e983dea1b30eb438383de8def1bdc1e950d78a8a1bfc239855ca1ab16841f4506b8b3e41aa869c5a30bbe076403c90a1046e41b439e45738e1a15ca868c07d046d1d763f7875ca19f077402081f6a19b0a9415d88908ae715340e98572827716842d29036826f04dc0d0813aa197038c24c431b87860c6a864c02907d201a438dc71b0efd431e2d69062a18b00a41f450c3863e416a16cc01f02020b6419850c18b5a42fe13a803f20c542f600f814503751d5e4008756a1771ef485cc7f70e6942de08281388427077c109505b83be416a85ac3c707c111662a980bb08b142ce3bb87c38f8a1f0a858c3ab0d6d428e01e80d3003d4276340814306b13f7630086ec9f4b153c1e4868f0dd9063e31a80e305bd06360c6819f031d3afe2c090a30be9395e2db804d07e91f4e39f871b8fe21c6a3a9c6070c391c462ce85ad1e5a075401a87110ea63e940f847538b5a1d4a38ac30704da07c2388c7150e223f1a38ac7410e2a1f4c2d68f2d0b563f947f1859d0d3609b42fa8fdd0bba3f52388c5ad0b563f8c3888e571fca12f475f803d02fa427407a4fa58b5a16ac7f187111cae3cb47f2830b060e0bd475f8fc71f4a035c857c03d02fa03d2856c6890dd942ae38186b4a15317cc853cf930e81423634386b49fbb12f425b84a71d7e3f847ee80d9211942963c3877ca11b16242c384a72119428e3e787ef0f9142860ea802d04de07c284fc5dd0be1427625e8ebf094e03647ee509b8bbe097c2f85099839204d284bc0ab02d205d40dd509587d217d4848c7811f271f7c3e9478f82f202aa3a9cf2d04ca3f8a388cf2d04de00b47f281d50b3a162c2c3878f212242140f88fa51d7e0c1c06b82e11f8e0d441ae8f9300f2177c11c87530e221f3c32285f48f1f16242c3873d0e221e3c25e84b7094e3afc7f08fdd01b2125c27e85031faa01ec849c5dd084142460ed859d0b5a16ac7968fe504de0bd40f8508f8cca043c198508d9fba140c24b508b8f1e1fbc3be50898f1e1fbc39e5087823a04440dd50858b4e0c2c0f850838cca043c26e472f8fb21cba840c78f0fde1c8283fc47f20fb181430e507b8346068414b86e3066541e63038296a0ef19cc3b288010fc1368e2d681f49b37366c13282631b45366e6cd826b1b9141d604180aaa0e715342b945f78b7e0c9402d82148be717dc2bb85f2a0e3047c35ec113037503562ee85f481a7035406981ba88b3184422c4295879a0a5222ec5530c22117235dc6bb0da21af2828c1e320a11d3e2a984588e331c643a75065a0ca1d4a837c7ef0f1d1e1e38887869e17177c2ee8f0aa0db1fbc3a94005800a000c2ef8236a0d71a6c2fa4789820a06ea389c7130f1141a62fa90678f1e41963f787ce8e971fc43a54291879a0a423a4c7ef0e91418e0ee81f8a0c3036407a472b8f821f74395505f8212043400f41018216041c00f40ff820203fc00f43df878e0f7a82ec6870296145282dc05f042941662a7847f084a116282bc39f03960f7a328c0d705bd192e32885870c952c3e587834706720d144e54b0fa0ae2c3c19d89e4a0af0cf41a489be9c97099413182511c9541567b1826b1c7d414e7b5826b1c85414606b862b05bd413e0e48103027107b60ea81eca09b077c2c782d7042d412e826904b209e3d041738faea09b413417e82e505f23c92827c2eb06023c62825d04b209b413417883071e2d413679882ed1f51412e7938fa105ea3f2a824c2a9057e2272823d04709e613a45c45047973213945c65045807a03d2821c1c707a5) (ReplayFast.packedGroup 6 0xd6a8c5c7090ae11e262a88788a1ff1c2487f51898fb21dca8c3c78d0f81460e07980f1003d45de381907ea2e31e743e547ab8f56132a85bc4f9216d182e14882970c16092a8a2c7470f09425e0d881309c93120c3a94b0783a215ba580c70323052bb60808332901302c422346a38d1e146232cc3ed0cb603ec26545fd8cf604fc1e0852d0dea07042a287bb0f7a1d9c85c87d906b60d640b081630d461a8440480790bbe188406585f10f9e41b43ae8739046e0b4432c85fd0e752b86081833095ab08ec14a4a89886210f23fec7370ff926e61378e4887ab0f5457089b8947b0b541964947849a09f21eac3d522a522c60d181b102650f5684b8aed228a2c0458386f5128e0704296855d116245dc38583d503ca2b545448a3c95eb014c1094aeda2ee1c2c8a28b0120fe2bd42308aeca27344e42ae48b188be45dc38583d503ca45145808b070dea26e445881c5055e28f41d489470a5a45c28c1c483230546162df8212a28b45142419176a30714ec8c0c1d10ae145fe29d8570a1ff073487f5145a2ee1c248bb89b90ea645144584a8993720a643a98a88a2fb109428b517b84de42748bcd0a70be945de5829109a21226e28bac12f216945ce0aa868f0a2d45c656a855ca2df0d6c116829487ab26e457083d4a2db00ec0fb516ba176058a8b4c13722cf040c1a75165a16615728b1c103211e13ec09a51618b561742570c8b105720abc57083ab14790f568a983d5212f0ea451e90971371457e0288070a2bb04bc83943d587aa454a869c1410cf2122428043d587aa434a8adc6070529455e308829487ab0f548a9cae113720ae445843d5928e2c1c297915307a9455601d90dc87ab251c1ea8b01160e2bb44dc915722b64552887c5bf221d456e0e086f515aa15742368461160a41f457a51598b7a17428abc1c1160e1bd44dc845f0aba2b548aad09714792b563de90b90f761d9c1bc839d15aa04fc33d835b02c608b4047827c87ab0f548a9d1531161444613c81f287ab0f544dc9155222241cc09781271b4a192c25e8dcaa2ab2bb44dc80651161454e4dc82a3057a0abc5448b05147a181c13982930b5a44aa8a1c6790a0144462419110a27706c409c51398d4644ce3ec87bc87c30f1c1f05111960a442615e88b0a1ff14f42b850f3808243762d681f680a3013c02881ba8e67003439950d3839e42d2868c6f50a5a156a866c6070525425e15788b0a10b1db43e3507b81c618d417047518f861d42821c00f003203d27eec60704ee0a4a404c6a10b3e1a8a147c3cd051d201e01e909685b30f2c16c4805879643fa401c3cd21e520060ef91108fff1bec86e47f78792450a3fac2ad22711fc62a391328d0b1a147ee47ef879a442237bc2bd21990efe1df86f68fcf09bc86947df8bc243423eec70b0c391f160d2907a8f7300c4842478f806e1e3a3dac03700e10b360ed82cc83d307540f4423583b208d211cc1d9047108de0ec82368abb15142ae431d87860c72104c1d70411081e0eb820686af0f041ab4287878a0a1a0f7c1d503dd07ae0ea81ea83e307540f842d383b60b4a167c1db059d1dee1df904287a70efc1e944458a9611123bcc77b0ef11db63bd876c833b1f140ce479d8f8a1e723b8c7c50f691cb63e2872c8eb71dc43ad47478ee21d1a394c7710e511c7e3b8871e801b1ee400647278f721c9a3edc7dd0fb51e6e3ee879a8f1b1f743c647a98fce1ea23b1c7e70ec51eae3f387aa8fb31fdc3fa47698fee1da23b0c7f70ec11cee400873a8e2f200438b47b190021ec23cbc8010f2d1d9e40087668ecb20043b2476f8fb21dba3d0c7df0f411e4e3ef87928eb31f7c3ac47238fbe1c8a07ec7f101f91e7e3f8879e8e731fbc39c470f8fde1c3a3d1c7ef0f451b3e40486ce8f9b200c36747cb900e1b3a3e4c8050d9d1cee3ff86ce8b031f2c2c047398f921602399c7cd0b01067639d819c8e2f1ce40ce40fd8e6603f2006c71700191c3e387800c8e6b07042a2855d0f7a1fdc39a813f02c21fd433d86a10f7620043b382f706b11c560ea859f0e290d561e0835486b30f041ac435b87820d6a280c5470a01131e2a484c68993152426444cb8a92132a223c54b088d156e2a2855a8aaf15142ab45598a8a1562898c1c72275445e1e4913087c3074c1f0510f83be443a874c55121d1444e0f09116a1cf0f9c88950c38b92430a0f9c1dd03e5435e0e290d6a197178487350a18c6a432a84ec5a3214141e61e0909c9b4707746d1505d879a41e229cc53920b90a4e1e6829283ef07740fb41f583ba07d2122c1e1048909260f08248848f078412345118a9e1442218c3e5086119460f1865088af154c22b44558aa6115222dc55308b50cbe1e5832e86670f2c199433587960cd2248c3e709210dde1e4837686e30f241b8436f87920dba10ac1df042908460ef8210842f077c10b424b83c2092a16dc1e305b50b7e0f182de89330f9c24c449387ce124a107c1df041d100e1f1840289c3154427044df8aa2137a26ec55109b90cb61e5832c86630f2c19850578792415a171c1e305c50b760f182dc85c3078c170424d83c20932202c3e3080910061f1840087fb0f8c1fe43ff87c60ffa24bc3e7092d13662a884d889b7154426d43db878e0f6a1eec3c707b90f661e383d88adf15342b750598c0a416228cc54f0a3114562a785148a27)) (q (ReplayFast.packedGroup 6 0x499c940c58d0b0a172a93fc5a9006a30d49079267049e318c2eb85850b2a07c43a08f9320d617d490d8c66a4fb0bb461783c9079a49f2643c7790fd931c66388c29095212f46438cb3193949f61a9927e98e335c45f78c7118ee049c645803d093612b493e527f850a29ea63dcc2f03ae1b8436c83cb079a18e434d86b715163afc1018aca98e32fbc1e483c718e231ec93f8c87095230a40be83b4a4ff31ec63883c9078e49fc1da8183192131ee63d8c7298e331cc6388c7b98f60b94617831707960f1c1e88ac498e331cc9408c87185e0c5c1e483cb079a0f1c93f8c910d66060c64e83b105d609dc638527f897230a401e927ea503129c2508c9d0d66324293ecc871922036493e527f82fa418293ec17f01e91c6638c8784a46f16f491b4c7198e249ee1428a78a4f3327425e8c28a4e30f341e382fb24e149de13a920ea4eb1d24103527187a229f26b8d26d1ae249c2937c5df0be135c691484a9097a49bc6b85273843230ba938d22918a249bc2538c66a4df0f241e59222a4db0f241e59132a4d708640f75269850a0b02933c3c9079a492a932c26f03d9498e0f59261a14e17c292fc22503d9497614e82b315452fd65fa9245180d491e3ea8727248d30be1e58c2f079a43ea92dc1b3034a04e291cc69f2471495e92b81eea4b307b492bc7450f060fa292ac87714360a9c51a52539b2a12dc6c4523b87920f2c1e6824724760912928c977054e25fa927c0d705c549363149102a48349041f4524b81060932924c18304f5491e03c8094a48b0f241e692438bd6023412652418f0a1c7c036523f8bc2107a91ec7d303d9085e2e4805f042d48ee2c68017042d48e62d181f1214e0352235c73d0e8a1d0483787271f26107c04a846b0be148b603d922ca46f133491ac055080548ce03e85e1084148c603d8098a45f0044126522d8e8a1c9c04c522b8c52191a914c3c90796038c31a82e2a41f0f241e6920ea44f2b7c1538a86a44b06cc0d28130a44718ac16e4ad786fa2b5a910d1a70131487e03c8098a43b02fc04a521b8d26193a90cc3530bbe43c2391c7230e81485e04a800700cd48560bf9044a42324fc49e837f1291483e0418244996718a4655c5ab0c993296266910299471334636c5bd080530be1e483cb18da328c16e818f226618ac6558c2f095632ca636d21118da0f2c1e3920f079632941e38ac513520f3490a5211994a0f2c1e683c7242232cc87984bd185d48469088ac5135248561508a78a42718a4873520b8b5a07dc01d8130994b482c1e583c707aa0d3c6528341068626b2905d20b1946484c636921119660bdc8798c2ea427482c65183cb078e483e173920ea423482c65183cb078e454461782e9241f0d3c652520d807616bc0fb520b87920f2c16e82db2266161c3158013185e07dc659830b18d948261e583cd240f014c10751fd890247f25abc38b077d2c5e1e0867b0e7523464688ad906fe2b3a468c38307162c5a233cb5708ce2d5423588d688cf11cc23388d096af23645ab846916d148160f081df052518be319862ea4073aec7ed830b1e5546f600f913d2379480601881e8a3ff0744082856f0da6137a8fec70920e547ee0d48518a3f304140994445838a02bc222855e87b3073c1ec51f7804e089c2d3830100da1f4c0f7451582aa1a3c28a51cd8dea47328fac1d122ff1c148bf51c583a647128f9c663066907360e6856ea3e31c048f651ef87520f7a8f6c1c508de157a8f5c65b01f60c728b5c52d02c51f3679f82251c051da63b487cca147020c0f090a29e5f07040a0852122d6156a71bc26b04ca38da72cce5904c63cba82ad05514e6148449850558a3e14b44944e6fa0aa09941318e6ea3d3043c27051398cf244e28f3c6550cdd037607080dd037547961e481490375478e385907ea3c31b4430e51df8c2202ec22d51c381f6470a8eed13320952d6647388fb170611945b548e796b2239c23088da96b311bc2348b5891730ce445c45d58c5619322e9c5d30b06175287cc14921f1476e05b820b052d476601b80aaa1af435c0a782daa38f18448e351d783620cd286bc18f21ae0b728eac5e90495435e31985148f8314a486b4445888a1e6e3cd87c0a3a70cb432f82e0a3a30b1c83c513381ae0b6a875c10f09bd435e875913321ad473e08284dea39b156c8e5d1330d4144e637a9138a39344f414b51c781760a5a8e1c65b063543de22c90f722ad1eae21291c28f331eac3cc51c58e1a15c28e1c6d10daa145c8e0c1ab0e9d46fe01e80aa8e6b14b439a51bd847a0a528ddc2c5066146e60d58516a36f10cc28c51b583620cca8d9c5c900be100a8c9c39d2325455e05d9156a36300bc1f48755812a1ca43c2400d801a1d528c5c1cd231546b601c8051003d45f6899855aa2a71a1c8be4241848246b21eac3d522a544263848752960b1c0c3a943d5a2120f5458291418e1645028d7c6dd15a946b616a801ea35716b42e850f9847643e28c6c13f231905160a28147003d46361c2918ca3531b4c36d86b8a34f1ca43eb462f8c5e1bb28d2c1cb23471c2c1ef41f9808207e28d0c7770f86157a8c7c149231d467e0178098a33b17a4126519b84762b540d590f8a33306f48cb85fd870a17f28cbc52d0dea15728cac7072281464e8a0919184761b4436a837503562b528c7c23b15aa1b741ba518d8cf6) (ReplayFast.packedGroup 6 0x168c93142d38c460b4a8b5d2052379165e36e91e085b3165c16c50958b424252004cd71001101be112806e97d300bc5f448e58de2239289cc51f227111162348444901b07048b5473587061cd2400d2091001202e406880aa4cb07049594ccb805a499262ec3c9199507560ea8c5c81ab168406a521984ba48628c7c3a3231d434e29290d28fff15143ff4d478b52351a875c25f21d54b1638590b4a3ff13e48ff50f9874a43e28cbc1c1232d454e29a9152a16f074485b47df83b21f7a3dcc1d50f711dee380877aa55f00ec863481588fa4aba29cc54f0a712036151829d1029202e4058299101947be78284bd1ce943ae03c85df046d3826020818101e9034e06980f49a0f19948754ccd8b5644aa5c0c5b90b761bb25a9c1cb23dd23962798ccc8637195c18d48e1874608ec68348d5810601fc14a479b8aba1e6c223446791c22d8c46a846916a5118e231846691c32384237846516f52386479846111c1238e17f83031b9511b620984071c1106860d481a1030d118e236846308ca11c45c0446388da238c23188f88bc7178c218446d88de11b423088e4a58714dc24b52c18b82100295fc6eb0dc6154408684df257b01640dd4b3f967e119459a52bba57603140618da0a577384c05f8e64a5734ae475782ed1d0d4ae618282ef1e414ade95b82f306163ee295bcee905ea3aaa754cea905ea0bcc76d4ea99d520c2c7d9523d843a48f403352b58c5e0b82959c5210ab54ac6304859aa55f14c421292ad8f5615c40cf81a30a2e4aae36e874e8e1b074c386856ea553020c125516f827a06ac8b74d4d9a9a443466842d18c420b42953c30b05ee31d2952c17d010609dc8df52a386f206125fec62b17f94a863158648a53f1bec797529da53a31d41828cd8a53b0bcc1778c7ca537161c0fb4c6f8aa2154c6375299836a069c099529781ae03d294ac17d237d4a4e00c82dea523039409a4d1b83b2094c68d528f81060922946d28d05ce0be466c528d99ee0bb466a528b8a522dfa92bc03524ad351e01a83e88e6f0b7c1bb44ff9a8e13fc6b746cf8e6e1b3a944d06f083d4a1e0c0854d0a9e43c2942c12718f131be637913f190145c68b88446a50715442a98cb7227e34d293fc02d03e149f6315927b81ae0b823a5c5a90e951f263f287c8a4d7448c339521b8aa2154c68e44998b2a12628f4c27f03f144362a7855321ff02342f58430a1e31acc2a050ad8c560b82850c017015541a62a8854f1a3d01be01180bf04c648f40374da7850a081a6c7c5510a9e35926b5c6292219359606c84929a3f0f9c8504d1d80aa0ffa688c6f50d49341e347815506e933ae24190fe999b1514294863d0ffe448c3374ccb8e0642b2660c04d040d32fe2df8c0498bb09bc3dc4c5198a20bd417b8da498a3369c1858dba88d701ec2ee846a988f1a1c2884c35875e0a0260cc443083d033e03d809480ef033c03b870e981b04b408d81ba883f01ec2ee841e980f177c12f90f0980b0c7c10a4c018d121ada5fec31f05bd2fa620483e8946719948f4474b806a07c239fc07b0bba41a420f42d381a20bb4169823103e115f61e583c7069d00265fb800905da0b9c6008bfd0846049c60c84ad182515ee10c81ec801300246008423183216a401a8c2f0942303431484ad1826049c6528bfd180a0c5c10d85b7009a07bc104874b0e7d108e1e483c7030232fa004c5a9006a35ac0f887450f0600240938c1307d213d41ea40099ad600d42d481f10e7a41b43ae842317ea41bc3a48c2f17fa0c5c10d800905a215f42bd861f0c460824606800714650026617800b001203441048c0d0af218a4519d0e709fa1082211cc2f06a6432c6038423062e2ff40938c13095a126c60c8c0d0e6718a42f0c50321cd108e16782cd0afa002c11c42338dfa0f4c643866e84631d7439e41ff846608c40ff4201946631c46b884230bc22fa20ffc1d703fe080439945e1897212f460c90e11845108e2118c39097212f46758cc119e1108e21184b9096e12846338cb318a1108e61a8423095212f42f08d8f196635925f1c6290c99178625e84b301960bcc61a85a9006a30bc0eb927303de1cf46608d830bc204bc5f180470e1e01f421b8d488bc330bc1e583cd1a0e0c5c93d4423985e31746608ccb18ce08642588c57094e31442d48035185e07bc2f0873d0af216c42db906f188e13341fe84030886006424984fd0a06312c03e84228bc316a401a8c2f03ae188417a81ef0e7a1ce42f08437189530d66868c35097212f46638cc11999343613b920e99970bd41798c6699830f241e38183197f1acc1da4a3398e235c45198c011a3a00d42d48cd718860bcc66587411f2612a425e8d111a3e18a46608cbf248a483c9338d0d049e161490d80d49983310c68e80350b52335c1798ccb0e7a41b461781d704b633046868d1b850a1f7a660c4b9086e346a519cc711ae206940d68cc117ee06141768d6b05020f241e38a33146a0df448e4d6b84da307a660cc711ae23302671c00b05a5332e9358c2e9983330461c84a9097a338c6598cf08beb177c2fa4cc185da49f493f84a9097a12e42d480351982332c13681f10e823e4c9414ccb9b2a35ac6658629250a499a941c5dd25053306660924524ce35242c285950c993306663843719814a162c2864ca50717d434992830c963332941c5f10c26))) (q (q (ReplayFast.packedGroup 6 0x190c3258583069a08442c383b9143a117c2d68a23238a15cc29884f9025e049c1fe8491144a289c98f8219044a3752513ca4303fa3a5a512c90325e603b476d4a2394c22624522892b03fa13d40768f89024e3a6250ec583069a084450e84830ae64d4c09385ad06ba28aa50ed17d13111f265148a25143a28bc5118483238a14c42a583c30cae1bc499b87c9144d4c760768558a60b195c89bc6fb25d9286e50f85569237174c30386d5039e42d419b834d12360f7c1bc8a1b21b20e849a79351260a03b489b813f10f60a8c4be5305a63a240a50dc5d30c0e1b540e790b5066e0f7c1bc8605143528b6230865725b1286e9a793510df6286c31e84f30a52287c3ff8557038a2206440846110fd287e3df87bd0fca1f6433786c521e9286e982898e9237151436a85f9145a287450d84f30c861bec1e186570cde1fac3f087c30e76448448d905721b2287c33d8a2e8ab3118427881c10a5615629a5c4df269613629b3c08504913e7e5b7864315dd390628c81a909c12abe13293668ffb3e7c72046a5955e2ab42308abc888f02c407dc0fb088d196e32d86a482c31a843fe81608cb7099432d53698c8a0f529b3cf9b04a23d5a352c6f10d4a19d29b2c38f23414d8e81b82651eb1196e8298257251e3c52223c3ed0cb6111a7cfc25104ca3e7a9b0c38b2165392e0e0865725b9376e1288dda84ab392c12a535f9d5219ba352cea90d493e361178f8ca47b2c5c91e51358df6157a2acd1350ab14d7600d801901794946510829b10eb21d41568299112121d643e82a110e90a6e510885910b60a6c4314a21a4a20abc15c82a31441494692882b3053a265a9adc893053221929acc10f0669074e24181d322fd4d5e9ab82af0532222a9abc85d053a26429aac9a7053a21ca9a9cf9d050a3e128bec883054628a2688d17d1a214d4643b89790546286a9a7c98d110e0a8c516531d908e0a8c48d530591120a8c51752eba5d6182a95bc6fb142928ae95b8f591d060bdc78f416782ce4c72158d305056228aa3e4c6790f911e6637a85290ab51da6298856a888f1e6422343578ed20d5a9a6c52d072242ca9a5c109092d4b460078400a2cb145c288814f22013c6e38091650ef53aa63ec87e294ab3aa478d48859d460944746419b8336111a14fc29f25be22149688a54a69313dc9a3c46123414cd699a8e16a68b0d9c0dd534381be06ea9a0c38921654cfe2db83f6a67b0a143ef533b82aa053424b51e1808e478299cc10f066549d693a873ca66f13d431e86748e5711bc37d872aa4b300d492c515d83a2457299ac40b20211cae0e284f70abe1cac0634cc18b6e330283bd07723d53f366f6840b1f9940662748e56863b1d9418e4e0b81be4c42628c1bf07220efa391c02d012e1c8c0f64191832238842048e0a8323102c20a901882cf07946288db505e637920b2c1650322059a406c6c50cd91b3e2a286cf10194b6631f9197224619b296ac0ed226d3e361638f8ca5a71f843364a2b93020adc432498b93160ac496c498b908a0adc4814977a5aa25dc4c58885054628aa38dc7f50e364b4a39ac6f50e694cce20080b705214b1e990805f258d4cc600083e8a4bb22d419e88a4856b146c220429fa4ba0ad415b829f112138ce02d82149b6f08a410f8db684ab38cc12a4f4985ee39da78dcf491cfe0bdc78d532f825e39ba986d30d056a0adc460530b81024c2a996d07b06694c561358f46a5ab4c5415b829f0562216a3fad2d50fea0ad415b8862a6573d5c1358e3ca6531bec96e53278a6a1ad2992d325082210546e153259b8a104c7a9532382aa0dda990c05f04253c3e6e282211e0139067b182571e1d095678982551c814bae05992ea9b73095c6dc531f8b56104c6e54e3384d6095c719531d98a2372a98dcf5704ae3c3298cd31907a54bf697e8dc2a633321c33953178cae239297bc1ab25ee0a4298ad31510de0a6444d5315853a0abc4d1531380ba1354201531186be0b82987c9ef055e2362986c8d905662cda92ed25d11960a6c44d52d5a5aa1fd443752e78dba1b5497352f18bee06ea850c00f21414b4e52a92d31315291e7ac82eb1e3d0ce69788a470672295a794cf291b794c2e0b780aa92ef25dc15282bd10e925de42c82ab12ed3d0e2048f42a5ff4bfc20a84091b814c260149094a60f04bc08b84dea343071c8d0530593020af443f530389f2473a980cdcb08163d2297fcdc508163d1297ec40b1e854bee02f90fc9e53102c79452f393064bcc4c05187a30e157a97cc78d0fd14bde1b180890c154bd61b1824aa5e70fb44c252f1867a0d1c52052ef838e4b72976c1c125b94bae0418290a5d3195c33752e78a761ad2972c1c709ee4682859d13121661dea8d0c70123421dea971c04900d54b8600d80aaa5bf4b7c15582a910f94b7e51082bf10e94b7627b926ba4d6157a96dc727019d4b6615e88468137195c33940978136000c04b406b805201aa96bc05521f94b5615982af13c54b4e15c88848e371c6c43e82bb10b11c6e15e82bf12fd01ae035871b21894b461538a2aa59f18fc1a38fcaa59b036c16f52cb817e2162964c05508014b1e30892c09c7338e413482671c8138e671c826b1e7d4ace4f383991219431e02090c6a527032c1685263863e4a4c602523d8fc219ba904c5870b060c7c602801905c54786013923ca37b) (ReplayFast.packedGroup 6 0xe2c96740818a5a24e203fc08100fe06ea158c2b1261d38de0078011017938be436846110cd292e02c84008997292c14e935a833719541f6819b0995376e6ed8dc89bab088478182571df1374e09381669ba328442758a049b674b249834aaf811206ea0b6c6d50dc613e4981816d0add2ab62738b3895272d1427a8b3282db17040b640fb88ca02bc07d4a8185c20cd2537c4f70f35292e44982af1331291673b82571d15290e0e293168c17005c05b860a945f09941318e2e945b095c7844a299c6e3962513c6dd0daa1ada512c26504a23a82511cf5304323dfa510cdd1044a3bfa50fc46f110110365158167081a295250dc48320e527460e886030c0a1b5437184f9260615bc0b6d2d102d9272e0df838907a5246e48d86030096174244ac895026d270e32186fb101244824dec2251ba526c6294936092730d1c9a0466f837e0e441df8c870cdd0cbe198832f0216084a499c2191d31058629781608f371bc43cd491b80961e5a44ac10509f51e6e0e0879a90eb04fc1c090de9037077c0f1832e9013448c1dc479b872e14b431f8a1f0ab51e5e2dc85ca8ebf1834958466f8de218f433747179db2102c6d946c1872e2482352c0ff217919fe26e84d9021a100233ec3e707c6136233ac3091ec9140617b8f2082871a040a185008ce319c453a84eb14dd19c627b84ef14d9196e82f84de877319d4360867082db4b241fe840123f2006495f816d01e90d5e557931a81f713bc07d4355838a1e6a18cc14b030d08be31e86a08097174c303804b045e288443a429b8c7e1bec50d42998382213a117c04b0ba6181c14d40fd89ee4d92025c5d30c0e161c2c286d5039e42d41ef834d07720d5c1d0824705ba012c18c822f01fa0a640e98aba86330c6414c81d315090c660e989b4845f012c36a81cf216a0f7c1ab85d30c0e0ee41bc8337045e0a640f3831906aa190c2c0c2c70cae0c342c0875f032e288a2c0c30d0ebe1d843b387e306b21afc3364355839e0f7c1d081d315290c661a681d3151d08be0e790b50b0e0d341ef83a105ba1614123822f06321a940e989d486330d340e989c6845f074c4d0404b8ba6181c1dc804b143903f61ea89a513961a944ec404b8a8a1b540e783df06ae0e8486c83b906f242d41a685d30c0a17e437d865b078a0a6402589b11352241c4d580b1038204fc11789af09ee11842af87bb0eae1d9c38b828706320d52025c3b90cb60a6437d86d5039e42d42c3834d07be0d5c1d082dd0ba6181c2c2824721b20de4302859d0bf2225427b804b0d4a27442e986d5039e42d41a683b906ae0f7c1d086070b0a091c2c382dd0cb6225423085f90b3a18141bc90d90df60a6427b804b0cae0cdc976890a80970f142a28909137a270c40d81c1045e04fc05884610abe1eec3ab87670f2e1c5c143835b06aa2024025867f0cfa0b241f783ed01fa160244ac2991382273c352c22f058e3e34132826b1e0e07cc723465b8df61b540e7835721b242d41a683370ba6181430386a5150229e449986570382196c53f46a58772174c30386050daa073c85a8337069a0d5c86c86a5055e1b540e783df06ae0e842e9860721b20de430288951092223c09f931d11251a9637d899b1326241432b81c11332196e23092dc86af0ee42e98607143a0ee42e9860726ae174c30383b906ae0abc14c86d5039e42d41a6860503ce1b541ef8379216a0cdc2fc889f111a2254378863f0cae152c33687e10fc62c5c3b0888f0626415c076884886af0ee42e9860726ae174c30383b90d4a1b540e790b5069a0f7c30285f91236196c82b9355053a0de437883c510ce217c430854b0cae08bc33d82c706ad196e2e983b90c0e4d541dc85d30d4a246c14e86070daa073c85a83df06f20cdc31f935b053a21142c2864b0b5a13d4297865a9237181c30289a11332266c42d89a70c7e1194241864b0b5a4d8a352c3b90ba6181c3528a1c8f93191407684be8d4b15141dc86d5039e42d41a683370ba6181430385f90df61f2414c86a514fe2a0453c8a8b09ee118432b809b25ba1f840e08b171266415c53d46a587721f2414c86fb0aaa1b540e790b5069a0cdc2e986050c0e246c82b8939155a1a945498a9909ee195c04d82c725ba1f840c98a238eca0c6a49cc6d51236415c3e483b905320abc0e790b5069a0cdc2e986070bf218fc37d85451126223444784f70cae48f248dc3b90f920a6437d85550daa073c85a834d066e174c302860712362ab43528a931c9624e248dc3b90f920a6415786d5039e42d41a683370ba6181430386fb1126223444a8a2d10911f261dc85d30c0e4d5c2e986d5039e42d419b834d07721f2414e86fb0a8a181430386d50bf221949aa886710be13dc230863f0cae19bc3f587e10f862c5c8cb891a8f931bec2a286050c0e1b542fc899b133226444c989a709ee118432b863f0cde1fac3f087c3162e465c3e44a1d943a0abc14c889c943b269414e88709237211482b88608f93241482b89948773174c303934f0ba6181c9a886d50ba6073c85a834d07be246c1dc83a10c0e1f242c382dd0b0608440e98a29148a292c0fe82c70c8616ac7b747c983a626221dcc5d30c0e4d3c2e9860726a2174c30381cf0daa42d42c1834d0422246c19b83df0c0a161c2fc864b0f92190c1dc905719d6292c16e8989148a0b1c0fe8f6e8773)) (q (ReplayFast.packedGroup 6 0x333e311848a8fa34efc9dd8c250fa24abc9de8be48fa3152c2a2824f04ea333c6cb85df0c2a16842f887d108e94efe2098411277e2f929ddd3bd17ca4eec9e0c411277f04946c253bb818600bc9dd53bd8052031420993bb8a96151423b879f0efe4ee686a8d96a65b14fc99653b78e0e0f6a9dac507092e124c32e91ce8af716a42bd4f1b838e3c6a9d9c03b00a601c22b8c7090c0a15c40d1845a8097012c30e46618cc2137a8eac36523a94ea6303905d27520a4a9d8c58d0b0a17428e2d1c5090615ca9d7c62f05b93e7e3188f9ea6d3378c2048ddea38b4714303870b0ac218728e2c48323894bc6978905c8c6318f49b4462d8c6218b437653ad8cba1bb431884e0a7571a1412553a98166092a9d3cd470f4211d29d2c2731b454e8e87e85bd1496017c82e51cb8b7e085223dc47b0f431e843c050818c4e18943764d038b5e193a2abc6f50a52191433d91cb0aad34066818d0103753d260d8845a9c6b033c840841e9c4f389c17b8e349e0f3d2478353a18be6469c04b539d830e023c10049a3a73a268c43782a713c54e7e2c785870b954e562e286eca68305ac140530f8c864e52981d30f087d2a4619e8a90964f234459352eda5da388a7e9d3411fa5489e9139302a73b4e7415f82a910b54e764cb82ab10c54e6e386812707c14e668d982970c222ab28c1d1db069d051e07980f1079a44f40dd814723054e5e902801f227a014c14b539587aa191450c539393ca21c49c8c2bf1429321e64389f2964f2cec1bd8b26a71f040c098538d8b56172c9c5c58f19554c36314849094c7298c9868a4c94c7298c986887e94c70afc9868a62a707163c5254c87990e26ba9bfc071009e015422d4c8793d627c44328c8713b54dce67585d2a6db0194459533980aa01c2996c3af0d7546561d59194a643043c683908316c24cb2963c0a9031948f6925827a83d3040c19a4067817e098c0f480669ccf16f42e74b41844a332a58cc3e31ccd25664ac8b19070a2d026e8c90d13ce0e144e6495192a248f25f4c5a117d1332e2d18cca98f7199499c4b618b924c82584c59f18f526e64dc8b6b09ca2d8219fd37f067e0d0c1a58b088b87170c9634b139ba24db219fcb13067e2ce2733c5c10b35156e37d855a8fa31e7c3e849b989e64dca12cc9b92706399c12c8f56a713015496053879dd612cc24d8eeea70b014c7ef5377811614340ab52578b52495a742ce8526ee3a32742c4a7097a3a129c1c9b91f354e062e18210a6ff276c4f8834113814dd69ba89e29f2317742ef8f9093734dfc12d89b8a6ff38f412f8f0ca6fb25fc4c6834112f54dee0e381c1121948fe4bf91a1131101f603e923e8fa707840ee827a83d31f4c0f44f6189363d829bccec5094e3af28a2c74b228a351a7efc5c30425387625e84a91fbd36c670e8db1094e36d270ec4bd095238729bbc4a91ec14dd64eb837d12294dce2748b5ea6e313ec9b7c10509c14db64f889ed09da27aa6e8cdd109de13dc500534393e213cc4f6532b893612c470e517984de45e271dc40b1c75463631a9342a10b4cac1328e6704c64caa44ac895026119fe37185c10cfe2ab2776c4a71dd92cbe212845692a32cbc1bf839112a12cbe596837d12e525d68cb90852319254e4ba837f0722254a4bac97506fa2cba227c1d10daa1b8c27c844ea6d721344674359824e103218dc31b032e0d629b2c63d09e614a48e6535ba6b622a2598c469166143b68768e55017e37b29b1c8cf072e22929b0c46516d94b662968397232e1ef43ec90f50d8a1bd496c535b88c2229a9aad07b146508260268208a61f490c13e484d909a213c1c288ba95232a44987535387020e0c4af5049a09223ea426c37f07222132643c63f0de2070c1a38b57190e479a9a7c4f902692c6e1828ee8961b19e458d455f838e157a548cb0d057e2a42935c6fb0caa13b4935534381c6125a9a0c40b1bed4cfe97e83012633404c2058e18a4bb47d43254b0da6322c3245cc8b924ba233245cc8b9068e0d0445048b991720f5259fc46f167d4bbe32b834125dd4c7e32b83411f194c762d49258a637013499f530f916a4c3c45b531985562a3298bc1c5262d4bbe37e92eea62f1bec23792dca6234c441c5839110954c4642b838911654c16230930495230a9c548530f85522232981d30311154c1e1fd8060a44f489c15f82ab14f94c0e45782a9114942c636e86d521614bb6205901aa5a30744839444fa606113c8395105837e4b42824cabb054e2d2a7becf7d20922d3c1538abea09341248824f7d9efa23fa474c46111d14b8e59f88c8a5a30e247c64f7da0922332781c27b07be020c0cf8f0287371a7c1cd4e41a05e3df47a942878dba1b8c72040b181620a1a967c5dd23794afe37586e90dc60cd40dd93110dd61ba406d9342a30f461c20b52b18dfa0f4a91ec95b163a0e145a6517d9f720bb47ac50df9e6e3eac17a8ff6a17b17042024f239d160bdc79150178c560b7a758c2f51d613e3637e93189e071b7413b83731e053e262d092e29efb168c92c4f218092011c7be4e1f9c3e102c80b4f038bca0932236c46d1c26102c8064aad8b820ff232dc67d0cb525561bd838907162552549ca9309d22ab277cc4eb16713b6613f837304992cce27b84ed16653a865a584eb168939664ab8b3b0f362cd2563c655158d392e2d0806a9c8f) (ReplayFast.packedGroup 6 0x2dec5b1856307f60fe426b8839034606dc05a8453017623cc55a8471172e0a7421e803d006e47e214ec5450a8e20fc2a48b8907ce150c00f848f01b2166c2578685096a10f42a080a9053a29c241cc54b0a8e15145bd845f0d161d3c2a48b890ac60fe45b1883f07ce021c0398475084e166c5e58b990a8e15142a1863d09ea2e6c5d887030c591a2e2a3854516c6152c5bd860511d5158e2a285470a962dec2a48b8907ce021c22f856308b61b8c8e745638a8a151c41f854b16f615245c4808700e6117c0d8866109be1b8c32e8455050f109c2cd40878a8e15142b18b8b16fa158c04380730a92151441c828707ce1a2c5c88b9510862dda5c8cb7d010e117c5c88535176d2e460438b7d0ac620e4143868b0c0a15242a284cd17222d7a345c5490a8a117c3a78455035613348a98b94850f20e45be8563010e01cc2a2845f10820a1c1f18ba10e9e1a2c0d588430d0e14625d0cb7d010e158c41c845f170e15145d0853516d92e86043845f16fa158c41c8b870a8a2e84238853511f92e860438b7d0c0a158c41c845f170e151429a8ba29083117c5c385490a8a14d45ca48398ac611d42a485450c8a2be4043884108be11d4039856316fa19142a2828707c62e8441c868a974311d431e85630a8a2dac2b18b7d08ea18f45d0847119312e863028545174132662a288fa9083117c23a8073010e158c5be86450a8a0f9c64c84cd091a1154302875f102320ec4088471108132662a4854515f12f4e22a8605172323b42388b90976f115422b86dd23712e1e28885130dba4702235c46b21391a8e0aa86a296fb158c23a85450a9632645c14b77891a1d7a2b1c4f908ea158c29885470a922e3429d863d171d158e27c8563010e117c95684f908ea152c2a48bd316ed1a362a5854716f91a2e22a874f099a0fe40d5868b0a310a1e14384548d171a2c346859a810f152c2a48b87176e10940438b770a8a2dcc23a8bd397a618f45bc4b87976e109404384750a9632948458bd30c622e1a845cca5176e10942a58545170532965db85450a96109427c84751933190c5794bd38e0a42325dbc0870ac613e42a38545171711d45b188eb0a8a151c5cc8b8b173618fc57e4b8b8a8a151c2a5917716f52d765cc864315f923ae2148b968ac7151c2a4854508be2e242b18b8b0b9f1c248c045638a8e15244758b5c810f151c2a4854508be021c2e78b890ac62d745db8b8b11d711c44754bb78a8e15242a5907d16e1173e2a585490a8a14c42128b728acb1d1c665408789f232645db8565010e022c21884750a8e15145b18413097a129c5e984cd0b9d2f4e0d5845f08b618145e5c5470a8a2f2a2b2cc9908ea151c2a28565194a2d8c20984bd094e173e2e78bd2a0bf1b8c22884e0994b32642a585470a8a15945bd81a308be133422d860517972e5c5b1842988e223ca043cc990a96151c2a2808709f22dea043c429099a117c04381b70dd6116a043cc990852134426683e508ea151c2a185450376021c27c883f097a2d8c2a18407082631245e580d923592d965b3863d16c910a66528c99176e0f9403984750a96151c2a18545086e129c5d78c0f09f220fc5bd8c2b08521354270905f00722f4c06088f289ab135422981ba994b11d42538475097a314a64cc4750a9615142988535084a2e143228af2985716ec32e859a976f10ac5db4bbd8e0618725dbc4750a96151c2a2842716f614ec5becb7d0c7a2dfa001c54b0a8e000a5d9c4b71af112d662f84b51af112be25784bb18b11f4601781d521160fa23cfc12518c91dfe1fe92c917ae13345e944778e7e191484e40038f161e1c3c9877d083a000c1f441d58a96151c9e1407388ea1f442c380730b5a30ac3be8785176641bc3a3847717c22ef42d884a7179e2f4c281843721ce2ed40ea8bb688ef1dfc3cf854b0a8a11da615c59d218a2f845de803521a92ece5d984b717b52ece3be87870b0e152c2a484a7096212dc25e8d791ace317c65293bb1a5901ce23a87d10b5a01cc3be8d47097a12c46158125191901ce253807320de16c42c38bb3024a12c425b8d791ac2178469e4bb38b5a2ecc25e8c2a976701cc30a93a680e7326425393bd1a8e4e9c3be878520de1d1c3c38d6d278a01cc9dc8c6480e72ecc2c585890a96151c2a1803901b2007c039841d278235129e2c54b0a92011402a83f31a614f060458087210d4ee615b87b8993316b464c47d18b1616242c385430826104420387d117ae34a45d892d700aa129c6b084bd096e31648738d7900720364283801f016a421a3e8c5870b061f445e584a717a613342018c69803244023e8c7d1097a049462447d18b0648d426684a7097a173e0928c528b63152c2a385dd083511de062847688eb1f4463480332782152c2a285cf1b0a16c42ce83e90efe1e7c23a86151b2d173e3e884b318d116c63e88c690b6212e46c845b18fa231a49e084a91ae6152c2a385490a8a4ee43be877f0f0e1e7c23a86130b6234cc2668b5f0a622d722d8c54b0a920fc42d885cea78701ec20e53b98fa231a49e0803327714f063e88c69082610442038be51b0a34cc2de9235099a12a46b953bf81b2007a9ddc04907e51f463e88c9f27762f9420980c5277b152c2a28d470f4211da9ddd3c10fa2327c2d4854b0a8a351c9d3877f0f3e11dc15b82bd24b14e9e2a58545274d)))) (q (q (q (ReplayFast.packedGroup 6 0x315c25b8d77094e357c06c8e091a2a09c49148ce716be18842ee8b0896bf0bd41788c8b1c1234525abd0e31a292d560e79174965f10e41404b198b1e161c2e84b158756468a171c62f05c52ad63848aaf89061872246c1cb09190d7e1af82e291eb00e49df48eb985e08845dd4843873a436a1edc70b07b50c6e1c1831a848b09140428aae859f18841a982ce88d7168c23548419c3a4de241dc63d137520e68c68a3290231b8c9c28332801300245f747ed83020a023d5c615213d1dfe24d84b11cd911ae016826f08d517362c9858b0b991da66838b6118f51d7e1e687090c0e1bb23aac48123151a362d19261199519be96d8744888f0f341e39250863b17fc223419389ee1bec1a181fd01364b743f08193063915b685a870b0ba515ae8d3921e8acf36342b38c950b5a15b42d0868d183a00fc30a856b0f023e4c8318567192a093c13a926f199115ae2d0856b0ace3254862866e8d1b15b422f808f088115ae2b6845f0ad515b62b68d588d17076403c870e8adb15b42b38c950b5a07dc01f843e8adb159c64a915517ba00a42b6910d086a332460e8d8d00f2168412f867d817e1822337d15517b9183e2a8855307cd183602987b48acf159c5ee854d0dca154c3068d931ad635a424d8d7b25ae4dc2306c4bd094e31846c78d688c131d548624567844a159c2d492590adb15442a9840b07ce34ba2b5c5531ab2101c2098d2f25ae2f722b3c2651b19158e37a8d108a87406c25390148a33146475984a71d59146625e84a91f75135e2d4841524b1134e93a81ec896b003411b431b867a0b1c32b867b0de218fc96987650ece0c6a257cb6101764bea217c52d03824732043c3cd0c1e1bb2039c45f010e497403943e78b7a0ff20a9c153085d021e04383e722b1123e00790fc810f021c1f380730c9a15142a5854916e618a4312936e891b0ea48d14471820a10a60e48132810f01cc2d5845f010e10a423880730f561ab43274429891e15142a3848d085212bc5a3834715f912be043847100e61c1c8a744298a8e15142478b63091a12d424780870a8e06542a284af08522e5a257c7030e162e6c2578b46896b01cc31c86cb0d8619b2257c7ed0ef22d5c57e44298a8e1514214448f810e1c14238848f00e51236043847100e61234382848f87ce191a246c5470a8a2e6223ac6a123124ac2238c08700e64e7c229c7030c950a1e0e484d4810f117c0439181050e14ec0434451868219ba1f2c4250875021e039864b0a8e15142a48087171201cc22f85350a8e15142a48b890d0e10948b28629170d0a760aa868f06e5021e14e85470a8a021c5b1829d010e151c2a288f308e241fc5cb4087810e068c22f84f920e50a7604381ab22a60a1e3258072810f0a1c22f8453010e0a1c14e84cd00e6117c2288b870a6a192a14ec45f165d0a1e22f8087050e0a743a7845709f2182403985470a8a20fc2d58b18853b0f94143845f010e01cc23a8497099a007414e845a88eb021c27c85470a8a11d41e68c2f248a2ea41428ab488eb01cc14385450a8e20fc22f810520be116c1fc808709a60f942a186ed0bce16ac2cd4287810e0a1c03984750c5218ac2a385430a8a13e4082905f21020f2c6178bab174e2c5418b8127175911d603986290a86041482f908109522eba143c45f0e9e18142c38796810f01cc04382870dc611d431490e888eb1b8c33e807308ea0a762d5875e850f021c039854308be1d3c22d829d07f211d42d583e5050d11d62a3854508be4b4441f408788be021c229429da10218a431281b309b9021e1f3807308be0a7431486e30cfa182430680870b350f9e2d58072853b1b8c24784dd08a212ba043c6050a8a2054408407388be021c14e80730ed20a74039853108be021c14e80730da211d42b6819f07ce145a217c14f003d0f9e25884a7096e35842818d7880e7021c2a5854500e62d542b185bd0a8a152c0398b55010e11d41f38b830a8a152c5aa84f507f7129c6b043e7890e1044209877e80e70a74043807308ea151422f83fb07ce12d4246851910761d7c2b384d707f2166c21784590e9e2aa40db88d70ad60aac5b4456b8a8615143428b6d0c7a2daa2b3c75f08aa116c21781b10cc2166a28cc0870a32158e20884071a51146625a83f900e6174225ac29d010e15242a28b5f084a14642de9235096914662a4854508be2f4a1fdc29d084a0fea25ac41108262f5a1fdc5490a8a0fec14e84751082191457c44af835206c4955851887f70a74043845f091e0fec37186dd08a247ec26e43fb88be0a741fd81b108a50fee22f8087091e0a7426e86db07f6114e212874e87f706ac2298518853b021c2a385490a8a117c14e83fb17122d8c25a84af09ba1b4c47984710c3a2e5a25ac3fb0d1512be2a385450a9204145c4448f89b613640d886e308b50fee2a3854907f62e342a48547091e0fec5c7863d08e90fee247808700e611d422f83fb0d1a0fe42e581d123f9123e22f80870e0a14ec2b543fb83a241cc36986d50e0a137c7a4868c853b0a7404384750a8e117c24783fb0ad5123e14e808708be4b4414e853b091e01cc23a854308be1b5436c85670e121a3406e845b09260fe42e5448f810e11d42a3845f034641cc1fdc7090e0a2d941fd8471173a18f45cf43fb91ea18f447b429d810e01cc23a854b0a8e15242a2845f1712) (ReplayFast.packedGroup 6 0x1614609820506ba16cc1a7486b81020154038803b007230bc10f821918ee30a409784b3001507365d881cc810301540388081134a21c450e82a7131a304c4f240818102246c4bb92510e1607360e6861c8eab18b424b41cd88fe4b5a040c05500e200ec01b8c1d039a1d54435899f05020e945d58081191626664ed82a71331322e9bd86fb00c60fac5e5c46f17950206432884510c6217427b808098af490c21f499f983a015403880370076268c13e82052486163421e847f259121ae664886c8eab307462b89a2839b268c02a8071007600e401b81c918c20a041bc83af175632940c3814b10d61c240e6875509f23472435c99f10da21ac28f8c94933f3324645851f13be0a9c4cf4ca593462d8428d8c95194a3314664c9a1054e2782662c1c90b7a48d496484f923f932965d8805500e2004c90d886d10ba2184384831b10be0f2c0818c01256a0cd264acc8b10ca217443184f7068e42ca645c1c5191619ec64a82a7133226442378c9989ee0d1c8d04c9593b626b427b863f2399322e4e682a713292eae5d5887298c30e8c7c34baf975e283a62bcbb11569307602a8071182700dc9d8803b05020e741024c07a69a243a600c5c50cca48d2485c34d224d064e32b81929213242c48c831b1211273e4e7831b13e52f7681884bd1dc515ce27c857297a73ba4254902a979713dc8c34bb78bd20d941264bb18c0a4e225d7c86d055626825d6c2b313c12eae4d382a713cd2ea69a68844974f26b442e82a713212a8e55183de9743471c63d90bd080a0a5c2e291b496cb28d443b82b912f12b7e5d08adf16ca22ba5d1cef31d0e0bd47574ba19742229415e89ac97430aec15f885c973b0c0417c9002972342cc4364b8d8da642d25c5c2af056627925c3c8cd10e20ab44434b8386524d1231bc6d10c6d2df6281854096ef148485943d7a3aa0f5c37640e38b66038c84147dfa4de41943ef4b6988e61cd25b2c2b9136d2d3e5a7939296bf07240a38134969f2d3c15e82bb11992d3e47f82b9169d2d5e1e680b3011606ea590c39716412c264d282ab10e12b163838c008eff1dfc73584a71ce12a6601783e891973e4c2f946f78dee232c54c4aa383460a5a465c2a30542232a54cc89b05722a8a4a6c863128f0d0442f476f93c20d044e347438502020c13d423986a6338c11c47398e8e1d2a397d0a51a8d1c961a18ac48e2b071489a4697a3fa120427c91b323bd1a560818e328b6b0de41308e388b6719949ac446b8a064632210c1bb02520cc21cdc44925f50b4e10a90fb00ae0a52168c629059f140c24b42cb85ea0c1c1858ea685930b2417983051f5d0b2676a82ed1d65058e09f838502c5097e9aa908e840b004401b803b128d0266908895526a62532005cd7d07920f2c0058d830132488c67340998016360c1028099191616bc01f81f681330b24836873d013233142d0803504b6097c0f842c9840a0264662800b1b060b2464585af16ae177c617825d06a60a1411a42c9840a023c04c8cc50b42079401a825b0402097c0f887430ede0b240ac817d02fe34546bb835307350b2604c8cc504b6168401a825f03e21d047c98205011e0794100800b1b0617d412d8693059e34541a9869f05a6432c6bb8d5f0e6634ea12fc1b3036e06940d682e70afa3402102c099198a177c2d08c2f182600bc12f807905a2322c1648159243e1c84393906d0e8a301c875820503e10b2604c8cc518260b4464584211a2a01e412f802f0bbe168461783c9078e11ac8368c0721d60814211917a840b075c16582c90e720814387446b87920f1c3e785f508471a4c1da4421a4320bb4836873d21390b46609802f013233140058d830b4210840ac82d11a2a056c8f48c5685a3097c61783c9078e0ed434985f505a21f3a210c25f185e487c39082d1a0da080e14290ea813302640178035182649dc6454099840634541e683c9248634ec0058d830b420b442118c1301324544645409980f609c42ee82ed213a45ec39e874520de1c9c210809909fa0e1490982d31abd108e1018d15079a0f249218d3b0bba30bc93b920f1916093c17692391aee08648de86150872354a168c2031a2a0f341e492431a76315c06582ef05a2023c1ded27704010b46609827100f6056c1684203879a0f24921800b1b06343410182cf0d6610fa101c00b1b060f341e492431a1a080c0d281ad21c2061a168c0990e4a1cbc07742cf87920f1c1da42038016360c37081ad0846145c6bb92130942357a005c5a1185e075c5d883c9077a0f3425384bd096e357c62b8d7724520364673862116be2c246458035059e34540058cc52486343469d8c130bba01ec235909d04de45ec39e87450d2a1a5c83787390e4e107c2db85b50b660254057917080172c246458035097a315c25b8d77094e357c06c922919ce2d7c31085a1185e075c2ef825b03e21cf4836875d0e72080c168800b050a08da101cc2f040643ac5b242cf9612322c01a84bd18ae12dc6bb84a71abe03649148ce716be188431c85a1185e075c37083c90db20f341bc869b04da1c5435b873d0e821d747c980d51a76491466285df06a60b3c39c820315312c262538d5f097a315c06c84b71aee2c245b2d21518252c2625e8c57096e35dc2538d5f01b2382468a869b2452339c2d08271161234ec9228cc50bea419490c4b09897a)) (q (ReplayFast.packedGroup 6 0x71c6714b839706398a5c6c1c903092e0e2538e6895af0d0c98b4a2f8df649924dece771d360bd4751487f873e21fa4cfc38b068e1dea4c1c34b269925f610c8dce92ab102452a494d835e1bb24a3c223043e3c0243fc14906dd21ae2a485470915219e18383051de51dbe56b89548ea3009c2d1926103d91cae2db84d28e333cec1128dfe8ddf02fc03d85a10c111a5e70d84a71c4517162d090c48b6b3c3c10c89bc8b2316a40f642098b6e08222c4ccc10e32351a22ecef3095240ea1fcc4e3270d0b2e16582c887c70c9c10a437f839e0d340818b8d06610db61d590da85af02a414042cda1b61212143d1970e6a17f2133c10509b508ae2c485910ba1043e3848e4881fb03b43228160815b40e4253903e8103181422a405581761172010c021010203f411585d3176230a41438c8b079a486c02a8071006e00ec05681a3039e04a40e881c90256417482d836d211e1bb4381810f04ce0edc71c426786ba38e2087c22d1302263442c897f1312240c4c784f708de0e444ba8f3b06ba25f207ec5c518024b24065d05b238d02b602a8071002208ac04085d3176230a414383cd243602b40658c5d2755032e42c921b079a2ec4614805500e200441668039006e322c4c780cb021e2622065c97f131a260461484f723e203f40d584af0176260c065833717424df207ec7c70ef21eec3b38105079a41743c4905b01fa25f45c191e50662240c19b8c5081fb0dfc16b40ada43602041e685d317620a1c614805500e20044166803b006e00841158c8b07c602b48e380bb06da1a5c3c486ed0dde1c0c13389db13c2218c4f384f723da1eec3b380fd139a16d416bc67b22dd03f61e68c8b0f12416c02a8071007604145d88c2924362e0c8f2836306624acc07e42678ba62ec404083cd24360a1c05691c706da1bb43818c8b01761e2434b905b07f208ac614805500e2004416683e30076041401082b310ca21b443984f7071e17442c2824b17060d8c19880fd825e3cea056c22b243602041e685d317620a1c614805500e2004416683e3007200dc645806308024bec2c6886b275202b40d58c5d021e0b5c13382b310ce2194436887308c203f2133c9db13c2218c4f381c50e5611bc1358267012644e448689df0a6e061a16bc22b07c60154040833717422c3c4d682b3128d008611580810ba62ec4614828719160f3490d805500c600848e3886b080202b40d581a3016601c42c685c5006e00e49d48c5d021e0b3416b833717420cfc9be826307c61dbc395894c85af0b5c4bf8981131e26344c180cb13110b5e130826307c60b5c3a7cbad10d90f8e5c5887085af0b5c159872b13b50b5e43388652692218a166c70b23460f5c85a410f8e1213e450d40cb89ee4d249a68379030a240a010c10f059a032c0109338859b17242ce85d0821f174c5d88081079a486c82d8c01050e0db4376870b0456043c161c97f131a0d1c4bc410f8102322c82d85d317620f3490d8c01050e0db437687030e1630a4686826104c6099408783b31cb5043e19b908f06ba396a065c5d3176202041e6921b20b63004143836d0dda1c0c385875f191612bc08783151a1a08ac309828305ae048c86182c304ca098c0f285b5145e396c72782f3019607bc39e875d059a0d441d942c3824607944c0898912fe263c4c681ed09ee1d049a6875912060b0c237812f25ca29344cf42d78ba62ec404083cd2436416c600828706da1bb4381870b25f634342e484af045630a464583e308fe423c0f292050e9e43dc2f5835d05ae166c514897f131e26344bc85ab1c8d08ae04085d317620a1c64583cd2436018c1f58ca5095e4bec82d8c01021e0db4376875f0dde1c0c385822b0ea2186c87b8223170e293443f82ad03ce229243fc87f111221f4441884709ee4d32526c1c923c908ae2e98bb1194a4bec04083cd2436416c600828706da1bb430d90f70dde1d7c6458c29021e34340fd83eb00c630743a882b504551d4615782b9149a295c52981c5179508ae9578063170e34a443f887d110613dc1a591310ea208aa694c2ad1c722304464835d09ee4cbc198436da0b630045d88c290bd20db268ac87f057229321b6cbb11852322c1e6921b06d930a68668421895e0a521b6c4af20b6043c614824b06d20db42104d118572211a686c03726712b5e1c8809892ab02644aa8ad6983b073c385834d21690c660e48318850f174c6528bb125f60a1c23f861c850f015490d80810ba62ec465284af1916416c6008071006e4ecc0878ad525f60f3458c861b05021d3c00987030e12416422084970a82307414384dc99cf4d0c27884f51421338e1bf9364998b3f6c7ac82f91fed329604091c725ad32569618186991746cc8e38d1c9853004499c4c1d802600440b9815698273b4c79f830b2011287650e83070591287650e8e8d05e239e250ec2ef06123c924cfd2b913560dfc4dd486ba38e4b0414b47a18dda142c3aa44d5a5f2105a23cc7a108f1081611d81cd876a0a02040c05500e202040e6897718261bda0e6c05500e200ec01c8037002616f496b9235020a267c58c93b10ada4944140827d039a0814369861b06c6135426681350346416424b44d5820a21ac02a8071006e486c26e812b09aa10f22b6c1cf0ad9267e96b805500e2267c8f19250933f16f491a803b006e2d84140827d0ba2) (ReplayFast.packedGroup 6 0x315498684b718d5062e0fc818b02fa093c863851b087e443412a41f9875a0f7c29181f90a361b7c36b854d034e06bc0c380a914ee09b435a8d6b097231521d6c1f9031615346c78467075e0eb41368a3b14a613fc67f8345131113fe2a6855114da29d427486b888cf363c0c583df0a4607e42a68a771c862c0c1d4846719fe13fc35cc1271ac513fe2a8854d172a13a45d244678a9a2d341a28a1287bf07e40c5851b0a9a069c0d7854f14e202a41d483af030e2bf45a383df068a281a1efc54f0a9a2bf45cd86450a9a15442a790470c9634240938d8683f3062c2a785290a3a0f7c23381f909fe29cc1d48b4889ff0ebc1d68a5088cf15442a78b8f075e29aa1efcaff075e28e20fcc4e50a3a062c1bc81f9075e153c2a98a6707be4d1c52f43df8a9e0d144c341f989ca1474294818b06f2153c71391a1068a28320c5c51b034e06bc2a7818b01521ae40fc83df0a52147453943df835e146c0d381890d7207e423385290a3a1b5c0d3854f15fe0e1c1ef8b4888cf363c2508d1283f312840fc426d8a9a15442a78a6d091229c20fcc4670d72146c0d381af0312363c0c580a90a9a344c6a88e4f086a13fc34f8a7704da12dc64481f91ae9119e35c851b034e06bc0c48d8f031602a471384671a263924727c54d0a9e29c45cd839515f939262a685530a462e149b088fc88cf1ae47138e430a9a153c2a9852308cd390e2a685510a9e2e542448b9a9c4f14742a785531c4e11a49454e278a5223da35cc51b0dbe1b5c35c4e21991e4a146164e1d802e01c2135c26b0c2d386e67782f71b31381e6ba830b1911373e6e78c6b185a0bd461d4dcfa54e33cc1798ca09b27191429786a09b1b321430e4d839e460c2c7584d7d854e0ae44d04d7b96c2341a2c9c27702f241d2084c5930212136a6bbc5ab254135a60c786a29ac31814240861c9abf0c2c7524d5d8d0e4c9a500c4810e1241f20d6c1ad034a4e724ffcae709ca2baa4f5c05d257915662a9854f0a9a27d44ff8a01028215644f54ca5994a061a6adc08d0bd609226acc1c90311355e0e4911503091dee3bd937314011dee86c89dd038e1554926853913fe281489789b30a3a0d1c2ad87c70ef21dea6aacf4105ee3c624e9c0b9003d1dee3bd838706f626144e990f9133a0a9c4344d53838a4d926a7c37703760a248a643818cf60e0269dc2b310c934de5b0845925f519be132931c8cbb098c05f80270cde2d022c9c4d91a0e197416f458b8b26162c2e84d239c42104c8174d0f8b464782058c5ff01612d7e12f92fb18f517062e09394845708ac5af4cfb8456472247ac22b11e930ae1158c2a82a708ac0a94ce184564e5a0a2c22b0289051e115814695db08ac576424184560902661c22b22d532a611590a2994b08ac8d64c85845644a2401c22b10050406115810081ff08ac07f401f8456007a2cdc22b0b35302e60590528d4b08ac1e688d50d4a4762628ce271c85313e34c85f29817098c1328e7297a3191429486a0962b168486446418c8210f24a6c1ad12992b5e0e08c50943b195c56b476f879e1dba3cbc3a523351c061bc8a1c8af700d42bd45998b561e5a0b6c1d102d90b662cc82d8829b053469d4591806a16422afc7010abd23ae93988ea86bf037c1af4a2d8e161d4a3afc54d0ebd15c624085709217020c652488580e6313a43fc07317a120be0398d56905b01cc654482b80e63382414c07319f5209e0398cc2904b01cc642482380e6302a410c0731ab5205e0398d36902701cc6a7480f80e63572405c0731a45113e0398d54803b08ac141801d2279066e277819a82db113c0b647d3868e4412158c24f05611b3e378933685b3197c16c464f86f64d4a320c4410a6e10c231dc6f50d9d17360398d0e8b0300bc90f4381827e03f21b8c7d31016007600e81df03c243342e642c989e61e620ffca2d1e7d007600e8829101e0ae440b401d83c6077c00e890b10490076164801d104e078c0ee81e1105a07fc41182c706360cf47d08f8b1e2e20bc1d58fa704b620820ffc82d039e0b240ff801d104e0cdc4118817063620bc1b8882b162a20840f3858086e3184c2e641ff83fe0b2600e882710460e041c182c9105d07fe41181ff0c9e20ba0ffc1ff0593436440941ff910a20bc38381cf216a07fc442882f1046073c00e8827069a209440b82c70592079c4108b150b990b260f181dd03be39e477d8123044236ea0ffc82d110a20bc41186410c76007441381e303ba077c0f080e501ce0c2c07582f706063c647838efb1e2e0eac1a68821104a07fc40b401d83c6078443f88130b32162c411801d222e0dbc1b8882f033e1b441cb83dd110a354c32481e303ba0b247a04d53905e22144098823072e16640ee858b03be048c32488171ef63d0410e8e04910b208c327c63f105900761ce8821074220bc41181e303c221fc4098599003a07742c580150c9e03d40768645110934ee16a837692c721c443484ed10d9204626691b28a4f2db44b1852716c51176303881087f33bac1fc845c88db11b420a84110812381a697c5df26111496292852f0a562e6a694c38515c5338e0e081bf037a23224d1c6f713451fde56a81ab0fed329613b91d49917158421f4c518a5621d2614c1cf069a1c1c1d083dc980300a492041978992065c8a14bcb8d120e9488c4bada0461a6c7f74ba18cf6))) (q (q (ReplayFast.packedGroup 6 0x103c24d84668d17014c8c2467d87223c6a307d0a7213d153e57584ed15cd127e2a8854f0aa627dc24489f488cf35ac69341f9a25a119c0fc449d894e12f46b18d8f18b50b96112925683f30b946478bd903f20894066c0cd24ad119e0fc83de881f12cc2588c6b0936363c6ba43df819a15342a889fe86eb0d2c4a941f98c1e261c0fc8d2a85cb43cc0da81a70cf909b64d7824395b20ae445340cd819a455489680cd21e64a62066d12d019907e6307841517990336066818b0ace06d40d3826d026606041ef82e503f2090c06b80f5001e12c45358d3484870f7c1ba824283f309b41ef837503f20dd41728a67194107e60fc824385ca103c679849d19c907e6066818b0ace06d40d381330302090c06b921501ea003c65f82e5081e119c24d81f888cf127c233849b1821127e2588cb688cf261c6a384ff0efa08743c3846687bf09b40668243081e062c2b38ce9191e1a2c62d818101ae485407a8d81182e003c1378a6b197e34ac4c383de84db090c24f826d0dbf048c62d426d893e0b9436f826d093a31aa36fc1230485127e34582e506ea127c703468b85ca361c1858c8e89ff09bc98e42e58dd2033627f80cd081e16ac17285d518e90b9617284ff0b5603341ba840f0baa126c67242e589fe16ac121840f05ca17541828ce9024e30ea27fc0cd09fe1a2c6508d21060a1b7c24d8d868dbf31ac09382428d170334121868b18fa0c2c62284b1024e346235cc053197d01b60138047043a01b2345c0cd060e0c2425889108b03011c110806c89ff03341ba8c891aea0c1c6894375890e35ac6c7826c819b103c27f80cd1ad641a467940cd89fe103c1ba8cf319ca336490685af178a43cc2078c3b004a03346d181f7049e003c01f8a6b17f6336c0ad840b0092160465d910d19be1bbc677437589fe43cc36f81af0ef61ae41ba91550b5a368c0fb8a77049e003c009803f14d642b469a8c6b1aea309c6688be7009203340ad85818d161c842c046b9a18208b427f90f322aa16b46d181f714ee093c0078a6b0ab235346138be71b321ae4377477b89fe34842acc62b195513fe87985510a9e156468f84fe8ab3103c66c8309187513fe27f83090956344a27fd0f3094e3152121c24309fe34242a78551081e335468f84a719fd13fe2d58243081e175466a440f848606d40d384ff05e20bbc1768559081e31e48aa912d0271156652f8c6a881f44b40da81a7081e43cc9068132881f30b46478123177e15342a8860f1372103c64044ff858a06d40d384ff01ca0bdc2ac929d1a42483433ed12d0265156627f82f7058a15648aa85ad1b464e9487181f7049e003c53586e90cfa309a374c18b21c2159a33ec0e514ee386c6688be70d72168403c867c8ab30394162818b0dd2159a27fc2c50316159c3bd84ff0ab21ba68708dce8ab31ba40dc91550b5a368c9d28bb921c6156414a8c3717da0a1411080bf10b50036006820289ff062c2b3928709fe297c879891121e6363c533c49d1911297e8798ca089ff0bd40c58567250e090c68482c5024613fc0c58567250e049c6c38d9904ca089426b4911848638823bdcc45048633dc0938d1921e631f40918bc9044a15342a88b128487090c2d690cf066e06d453682428d732f9c2058d348ab316b437481b9186631142df827303ee0a54007821285cb062c2b390e10c9a18ac66c4243848644b42ac86b88487090c2d582e48ab3138c1218337036a069c2d5813504860b9619b81b50dca0b942ea833084870cdc36b81a7216a2f0c2ac8243068a0d240928afd0a9a15445a28ef9169515665e18243172a0c041138be68487090c5e18d8f171e090c5e1855901ae062c2b38b9b066e0c0417c92831a4206043bd81b5034e2bfa3bdc18b0ace049490a8be71b32309c137840b2639156652f8a6719e5090e8968337036a069c9488b9b066e1b940da8bd5066616fc40d85ab066218ac2cd818b0ace35ac36f8551035e15646478c89185a31bc94380d724fa130463e921506ea326c5f9824304e226122acc5510aa60cdc37281b517aa0ccc89f83310c560be48a7818b0ace35ac2a886b314e234646858d1309821dec2ac891097ab0cdc0da81a705ca04d25cdc3370316159c5cd8a7117861acc5ea82ff05ce35dc61d4bd5866e2e6c538818b0ace2f0c3598c2d05d235dc63a4bc3978632841818c2c97870bfc1808c6a97370cdc37281b503f60ccc0eb818b0ace15342a782e514be183c5cd830105f233cc69a8d2101ae44cc2db85a903020b7c1ae85411b32187c66886930bbe096c75f4b9b85ca2e566c78b8f9912129c6504aff81ea00e409c42e5866e062c2b39051250e4a3463a82e518f92bf66c38301191d29de0198029177129ce12d85f494e329c45398c4105f23112539c2ff060a33da538cc79185a0bec63e4a6d834e482a535c5510aa60ffa533c30118e9297e17582e7194128e6140827d04860ed23a8c265044a1d424c3c40908162f6235ccc8f05fe316a27fcbe705ea2f1224cc4990861119e5ec8bc317aa130472b43df99622f6410e931c875b23f450982af14ed09b62a785511b9e347c7038c5483f315442a78cef1a3e35ba0c5c4a1031635ac256912d1ac5062e0c5851b0dbe1b5c35a418b831615342a7852503f21474291897283f3153c2a6852512e214a44b7418b8972062c2a8854f0942) (ReplayFast.packedGroup 6 0x102c3a68f33102212a479c42b182ba093c12983cd04a207fc144805b0b120a2c041806d06e209a43528dc9082a102c3a68f47102212a47af415d849e094c1e6825103fe0a2402d858902ea01b40ae8f3f0b4200cc158861308723cf421a83e91e6a1e042ee8f93225617b42d586991e8105761278253079a09440ff828900b616240ba806d04d20ac463791a508723d9c0ae890f055e2142080c215028a04040dc417584a207fc0418253079a093c5318175006e12748e391d926e6118c82e81ab034618ba5fec01919c112761288175006e07fc041825306e2093c144828b09391fd69d8824a82eb298c12981750fea28b45fe8c6e8feb094c8e3846321b61fd2531c06d1e6e09a47ab417583fe01b4129828b18261874516870317fa32040ba8dbf14c63cda0bac2691b923d5c062817497fb01b45fe4c1380da0ac45fecbfd04d236fc2098f3697fb37242098f568f9b27e415682af08c34b8c23088c28e9b01b47b182691e7507fe0368c5d03fd16260368e8b04d239f202dc08300b646fa130ca7d1d0509460368e3882eb23741c788c080db099413082511f2a098c72d8253049e01b40ba91c70b12380c2058413082a3fb47fa90010b7a10049d193131496003c305848520ea15a424f4589a5ae3fb420384091fea400421c8125200a12e4769417581060f341b8828905161a9470185bf0106102c20a8fed200220449898ffb08ce12a4769406d84ca09841288f9504c6396c1298283049e05d48e38f7904321f342c48e03059a4e8c7f68cc10e9a1c7403647cd9fea3de410c91c7050616a42c48e03008e03140354589a5ae16247f6417581060f341b8828905161a943e6925701062ff402d8ccd02e9298e062886493eb10e462a42cd859a298a352c037093b014c8ec81c90d4905d64fa8ed280b7020c233817500b612725fec0ab237e004c7698c1305fe0bcc7e48bfd1f5931be6378c81855a0abc4604c7d83921e2263ccfcb06163ad263ac0d7177d31be69d89da978b2f147fb4c6b9fd2102c6fd4c55806e068c00e80f10311313e01b91d901fe1ba212bc91b052d094e12b826918aa38e41278253189e3c4a12bcc551c72093c79f8257189e3c2262ec25304d23c4a62dc129022e06e262ac26304ca0944130824f1f2a396c627d3b1251d311623f83fc98830c0c7a04c3b825604640dc4c37828a06e2619c0d7003d287e2c580ab01fe426219cc339146228d41a083d49103287c4404c2da39e19c260bc6d30dc6187253ec2ff06063d6234ec69f0d3a40da52fc8b314be2b8a534c2a3057229f252dc8990542232250fca1f182e296a50fca1f08ca29a2440c8811105309e13282571e21305e2348a609823429c6274c0d8b46169c77b4bfb805a033a2a7c54f07a92fce3858b5497db1c2c2e885b90c3907f632b81fc97cf3cb410c8f7497b33d4c81882f51f6d2f5679582191ee52676153899c979b087c1118efe9127224c46082a110c92f269ad88ac978b0c2c7654bc38616400a5dfc54d05bd2ee640285bb0ba1179e2f3843096b7143c4a64b3190ca11a44f448fd96622302474cb5b11d22e1423288fc91d311bc4744b5b91ba2d6c2348b6c97370da413f4a9f85460ae454f4b958d0e055a5c7c5d12762154c1e4824c97034d5c9a84b578906174a57fcd5d02ad153e2a784f709de2be257ec3c70e16154a573c1bb0d6a0f241da4a7797460c2c1798fbc94bb3b8c7a982f31f6d19c63388a6514ba13b453049618a5a147c4b049f99c5e119423789f894e3104c112866e94db008c90e4a439bfe102c7f549a9936a290c4d441fd83fa0d0c83b4a6b8346425a533c3cb020606e252fc2b913750b2e1658d551cf92936889843c8adf0a240dc45338e0a14cc2b7453b8e0a14ec2b749ff83a204149a749f780b6015c0dc49f5897a40224f5d12718f612524c3c2f7252510862e1842116c1244606981690371201e40384a1096e3bba403ceed1de9191e04481b8885f19ec1c2842e8c4f072c0a4839f0309189632391470c4a189c30c861b037507ae2d181ea90032c3c4d483d5068226b2066c0cd1a9d1e8606689ea8b8303342e0477b819a32923aac0cd275d1a9606686a48e4303345ab46ef819a1e82376c0cd0ea91ba60668a4c87af03341eb422b819a08aa372c0cd18190916066824485c703341714087819a021a36fc0cd27591b5e06692b4828f03340a346bd819a4bc203fc0cd00fd18b6066862c8d0b0334840462f819a457a069c0cd01a5159e06690868aa703345c04551819a31722a6c0cd0c5d127e06691e4893b033465440dd819a0372028c0cd00a10a3e066828e88cf0334403440f819a1a121efc0cd22150cfe0668800845f033483841f9819a1af20ddc0cd0dd906e606681ba836b1bc411741af8392068409a41a785420a8c462418b819a27ac20040cda25a0f7c066849d1b0d03361ef81af037206d40d3833f18b6103c6809151191e088c36b81a70316159c1ef833f18b64a1c06685530aa207e468e8d2b081e0f740d781b9036a340468c8d6b1ac6127c1f683d113b9103e09181f8867f0f7c20740cd87be119c2a6855109f606bc0dc81b5034e340437280cd191e16b489585d306664b1419f40cd84460332233c3df03f244b436f83df03f204bc20784bd1b0d103e6b584a91ac50f7e207840907bd103e0fc855325ae)) (q (ReplayFast.packedGroup 6 0x1b603685d2812706c42fb829680db0b34036824f019a0f1c0e7870b123642d4132812f27620a6c0498c0b04aa348c372808526ce092c05d83a12746098c7cf4093819a093c38582652762073c85a8c1d078e01b413482b3016e472c866890b15fa01b40668269049e246c385861d04ca4ec460e83c7039e42d415980b72396046c03f90cd07ae342c21c829b1632049c1668667099e024c5d189af055e229a049c0cd078e01b40e7870b216a099408d807f049e246c1348c1d0c3a4ec415980b7239643341eb865327520e841cf8d0b238a02ec21a843922e64e8c14d8127025e117c19b82cd19be0f5404982af115a44dc425409387aa21744d4809285671b94691915a84d3093c066891b0e1601b4132829b039e42d4093812f183a0f1c1669357099609a42de8afd19be0d843aa4269859a0334127891b0e1609949d8928f183a073c85a812f024e127c2659357078e046c03f806d05362c6413486e50566060c60942b381560ab683f8e3684d305bc1af826919bd0a6e38583c722c233943548afc84cb0a6c0668c1d049e01b42c582cd04ca09540e7870b216a246c68c85bb1cde17442d584b118150a6e13282cd049e033448d870b00da0f1c0e78c1d04aa0d9457e81bb27622c649b38d230f11099612780cd12361c2c0e790b5078e01b413288d5252a4ec445c915b1a461af2132c0cd183a43ec0e783c700da093c9d884cb251e099401b930b0c5d099616687fd049e0334385806d04ca32242de826919ee060c0be84710e1a2c4a066c2cd019a09542c986a5025e093c92883cd00da4ec46378d230dca02ec9d18262819b164c352812d024e046c097824f24a2181c1e682cd00da31bc14d85bf1942458465f815d019a186c0dd890b0842337c15982af055a2292066c5970c3a1c0c1dd83b302de033214dc24f24a2043c036824f24a2433448593b12752471c97b8c6f0d4a138c2c983371716181c1e683790e9e1f349728a1f0c3610e421a81bb0aa6145c3299161262e42ac14d4a1f849e4944866806d06ba164c303861d0da61ba6689834e8d4b0b343528e6f171631bc27b848f0e9d1a96127806d24a2181c46a92950b260b342c593b118de22e48ad905d255216fc35285f70dd2335245cc1a3036202dc3da81328b270b34127806d24a2164c12a88b90512287c1e693b11a4630ec6904d2381124bd2690c2cd18de093c9288d9b04c6104c9d1847f210922e61279251059a01b42c98a2904aa4ec49d4835d224e200415788b8943f0b34127806d24a2164c5148b8b1cde287c3348ccd181534760108d07221d2e2e1278b8b170d287e127806d24a20f3497b905d034606c409c8135007218ba2c9c6070b16235494a8a1f1a3a456c82e85bf0d4a1a5409881d10b26003c8e593b125520d7468fd08f09f5347605b87b514d5287e50f8037026d34661e683d70022005c00d91cb19f5344e8eb905c93eb27d42204a898a622a22685c35d05ba16549544d098df644948f64cd5849e099466a861b04d134060e48894891f1c240e88a1a84d341fc247826899ff199427d4cf7844a3752679c2211d2d33be89591f299d316942d485a11ed533962d586850c9133862598ef484c7098c6cd4cdf94aa102c0b347898f12199a66dcda10816397a1abd28f06ad099697f8265032133662de866083671b9c0d984de99ab4c941328cd19a4610542088e1684c7102c131840b1c7609947304cbb9bea102c7e84cb7880e3d121f1c3e304890d962f4836496d71a3c991436586ca091a591c62d22012c465918b1116d62baa658c703077532a63d08402994b006c05e4ca1801e4c2c4fb4c9b93ee083a131c2632629323e36d83610669114632b84509913376c1328db8876f1aac1db4c818db60d84198474f8e9e0ab415788c898ab0f34149829500ae3152635c057042929de00b8a7698bb3cc478b82f71cf5301e58989db13e6301c4f64a0d93b646844f643ad899a2ab2049c06d06f2093c48c83ad10e627cc5068a19012613dc94f42b3935a0acc42e4c5587be0852627c327037504260c78108984f12e425e8f68982712e461384bd2081201e25c880697fb201c25e911c97473d7440382f30a3129de0078bfc8a032e8c53b85011ec923960e28d530d8a23925bec523168d0a6e46788c9114a2334463851f05352dae18d8b6a88c7118c0b34b498a3a14a45a44a638a0643fa522d0ff0a6a1102512c0dd22010ede35881ba86c70d8c0b783b693eb2df421e474d897212f47f3460b896e3b022f6c5c108011626331865f0b35127e5128a44893b10e488d4463817e31421f1c363037101b603682cd849e368a158cc6b0826101c6fc42698156005c83f840084af379c2058fc284a736742058e5284a3021405e41ff9ab610f20bac115024206e20aec5c707c501b61b8824f04a601b412881ff010605d40ae846304d2095c1588dbe84af093c129806d02ba0b342318269238e102c79985bd1496095a231c25302ba093c128817503fe020c036837108c63724158c2b1189e4baa231c24f04a601b412881ff010605d40ae82cd238e1054205874d1e8e4e8c2de90fd090a292c989800f0c1615a424f80aa859b093c0ba825302ba471c166905d0346468c63742b1835627d48ec415d849e09440ff808300da094c1e6837105120a2c02d858902ba0ac43528dbf082a) (ReplayFast.packedGroup 6 0x8520f0c5d303c215b46db915b24a107862e981371b6e07842b690c712be07fc8278341162639bc4c6897f130a240c32a84678fa625e21a0c95f0ed2341c9d1806d131226344c0885909ee11fc95d41ff826e36dc0f0856d218e257c1a0810503fe117c51a8989131a25fc4c092ef12f507fe60b84df20b641740ff43418ada04dc863895f146a36e44c4898d12fe25ec4c2885908be070c1a041e183c200f4041920f01fe119a6dcc95f146a26244c6898510b213b495d4341868249aa6dbc1a3227536864d983d509da26d23c4c78916720d2456c4a35872a28a24afc137218e257c40049a98f1226a451a4c798bfa28f2400c80118f208a440040dd81ba06e26cdc45b0172461250fca7d143e36da6ccc5530b35364e2de8fce8667162419942d38b7e0b4a6c7c01702ae27da6c3c5ad223d0cbe19790fa80d300a40344d81805200cc6d44d7b860e3f126bbc2c5211d35d67ed82f51e55136e6de8df705ea0c2c6ee8c751b511366841905b09b2136c2e38e329ac710542048de898f3088c6e24b9d8ed2083c5b08211021a19825a8cb9d1e760bf47b24b2798f23c9a58fcf2d1f8e0c1c7f2496781b60b82202c5250a5210124aec95d163e0e145a8495792ce2cec1cb8956937b26f46b182f306163e3a4b3c38b0712259a4facb1d07062d32468c8d1164e2bba320c64113e935be7d582f31d952c6e1838b1a978b2f1479b4701897a3d62165c701059525764a9895c948b291421e417b82f605cc0dc4abb8d52154a0bcc17902de06e206dc0db15752ff638d905d24a1273e4e089cf13e1201e4038bfc9ad726b48d089b49ac73c1c78a4d5585e60c2c7b7495592aa1402102c20504f935461d5828096b73a047a782f71e3903765ad80dc9a9f382c170836704fd143e06f80db0a1e0b726a6c06d04464c7269dc27d05020e949214d359ab60e749214a63849e298a543c50309250e6617883071e3d0e361cc838d15c522be45789b710ba0aac4c848af915e0a8c15e8a86915f22bc152888a9a572e8c17040cb8196477a694d10107f1346611f8d18949b16342c28a4c8cc7198c57a4d278d3e057c9d04b0982920222531cd5b04a9261e21e8a63088108c6118898695132a242204ac1894240ea47fc8ff16112afe15589929203240415282bd113d240648082a3158125d648b8a11143225d44ec48ff91fe0a9415e889c91ff2afc15188fe96132c2450a4d21a3b6330a68cc20d0b35016e91d805a8f9314bc3e44a8182062a021c0c383070133ee1cb8d9297a31bd45e841478392051a033c22500cd1b060369268870f0e1c360436384ee0d8a539c5a314e52f569028cfa92e301b496f48038b16200a160c06d058125860208bd48e6f25c439b46338c66258251ec1c121a1041e0838a3c8af701b42bd43df83f60f7a304c0290c1103f61cb80fc87af0f1c1eb46bd879a1af2033c02700cd1f7e2d087de8d1b09bc3464d0b81c24ed22abc3830aad33de33293208483078c1204cef860a0c1c7624be7895a2f9a670c27708792f9e2588ce0949b1654526474f97ce1d3a130c261240533567fb84bd1d9532de75d84bd1fb5132e265843c95371c24968489391260a8c15c8a9a9943004470e4c899e863d4a5c5c6570fa52bb65768b8b07160e444a24c778c32186c4a64c6f844a384a14dc29b03be0cb2616ccef0ba1304e13e8ba304992f5694d927a979b37b41128f2a974709f41ae828097172b741cb895a95db25cc5a68389160511d637884749037206c5764b6fa03a102c7124b6d8c5a1372592c3a504992af679382251bcd2aee06f81b8952b379c1108f70819f033c8d3909e92e3087c617473792e230ba0a8c01b02a21cda4eac39512ca46844f289bf139a279c18d89ac8a3b04148e786e70a39271e4a58940938b06fc98f8f8d0caa27124b2c9c7142626d4508831b13a9252e4a58964951f2af45478abb150a0c6c54a4b218de218fc3364b1196222db2566cd291599193e3278b20929f16542f483930375252e4a789670636252a39ac96516de1cd45924089811209325b3c55509e226e2587c94115b20e445774afd8ede374206ec0dd0dd928fe97d85bd18f60ff23a7cfd71f9e3cb4203931c8e1b28fc3a78a348d831c343608a5894fb287c6de82211df929963e685b494c3181c9c04a1f843208941118dcc93530d243c48a5692e3086463b496186c20b724afc06d0f99251e5e68bd4923b0d8436b48b9928e2f9a400cdf1044a3cb23fec68519551f363e68a6109ea29d23e6c4f109e629923c4c34506960f523a7c39112391c9634491188e1b0e2c1c489308dbf491c84d46a589c630b2333c1fb04220f7e61783de8a4f35ec2d945218a4e25844b3852116cd144e0a98512871f0e1c49f838f1291002600482008b2714ac29489188a3b1b7c330859a8a2f181c9c2450f879206e21cacb0f0729142601e80d2880b14744b8405d80ba0414202447b88f62a62265c4310a12110223cc47921a9127e2088cb688e336746de826f1be906a608183cb0cca28cc36f81bb01c206a4270850f092d0e5640083d506961c921c9c5bb0ccd0e1e1c38393072a257a210c40724ad0b3660b833084c3098453e83011dd10ace03f9294855f140420a8166853716241984269839e4b12132c58915c1098e2098db0819b26a44dd40878b7616fc043890b2199))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a54343889314fa3f4c5d3864316d916e61308269093a16b45dc83950ba216f42dd8a6b20ba4894030823f09c6186430d8ce5076a3e9453e8450893b0984535905d244a01841bc823f09c64ec423382690c32186c22f8a1f0b720e9454a8a3f093a09f4126801b0dae449c1ca8aba893b098450f8b0f093a2012587c23f09c62c64134861908be0e5416e8abb956a283466f8d6a947f09a451f4a95957645822dcc261143e29ac82e922500c20de411f84e304d2186430d845f19ca2c3c2288a1f18f620149c78c870ca607442dc8b31174e2db41a38a9510c52db66e4887088a30e542288fd3261e2e9a587c26104d2489430c861b19ca08fc51fc5bd188a31ec2668257872a2102030c261047e138c23382690c32186c22f806121e60a0401e9061090610e423f89f904ae46a49b84257a1e60a049d8827b24ce287c58c8ce504ae08ec93d8afd224e275212bca1f1126095c1ca8b31100a194c58749f9a08643f2030c2612762119c30c8a6b20ba01844fc85bb0aa237346c790dd245e09fa4fcd3b10ba245842d68bcb1b9901861308a6b20ba4ec423389f9224e040c5dc85ad050209ec51f924b00c209060538240961f2e9c6fc8dc9068e2a56684863f13cd27e691282610c32186c6728a6b20ba08fc2718b192762119c134839513f22a542d68d8f21ba174413f8011002616ec1268fa5092e210254ac395143e114412bc2571b023ca24fcd22504c2186430d8ce5047e27e426688408b732ea42dc937b038627822dccba91b923e3499489e088cf09a423385b901e203cc70345b988ce44549128a6b18fa16e409b4a2989020ff24bdc1d1271d119e6d18269143e08fc271897b100a01b4329897f131a119c481497b80da25fc4c6890312f22e2c4bd49f988fe0f9a4eec7a10372062c05a801e93831e840dc8085003d16e667584fa84c3098413489c10729098613085b91b46270487685ad04d2184c11f84e321ba43cc0088013222a29ac912905d13ba07240c38d570a360de45878ceb16d9277611f84e321da09a44ee886310e2211442f8b8b10b927762cb8c1721da09a43098b0f152a2a4c2079119202e3b624e2d0b7138916e66c7826086ef16244024261943e09a44e0839504c2277411f84e306ee43b4220828110c6217c438885d030233221bbca1f04d227041ca89dd047e138c0548377219a043c582823b04ee2ea457e89d5018a379a1bbc9dd0152287c13489c1072a098411f812109c62e9c58c88930ca20ddc8fa8bbd13f216e48b0895e86ef09a45d380a9014e165c8a7904b04ee0ed41e483770356034a4eec26913820e5450f8dd5145227726eac26104d2375401e80f11c0f2f54928426184d227041ca8a1f026e29ac271905d24a22e9c13090ed087a09f4140886310be21c492183a31993195c3e9884484c309a4535905d1382494450f8ba7026e138c1ca858b0142029c05480ff0262074458c889313f232ac13049f993f241fc3818ba908de33224e0cc17100911464ed89f1138227cc228890e9c07004c1704df990e6218c723887095db2bb42378a929bb7028c04e895981fe441a1bac37512b1191e04286469bab374482241eb8be6429c0f54dd180264b821f1c40708263702052d36707c5027e052809f01fd373e03f91be9b77035c36b4d819fa60c1c5d34d7592361872377c4cf0ddd2cd66b18b351be133662038dac9723440442045e986d217a240cc9bb135626d440c8c79120d29f653e90cf21ba004c3768840961f01b453e8d752222433c13985a121da33646c086df172104360868b0e9a33101c7064cd99b3a08847224c1190c646844364ba990c621b45d488729723375c1108f6c96db2e444314b3588163f3a587c0b9260d2a4e9889363109d255e4ab8b0e8c171d343058ec4948710cc7f049dda1da216247ec8fd16690d064fc8340933b42441f4495988d225624ccc6890761224e4498998891f26744ee423f891e08fa32fccd90b3630ac5b644e58b4649840f8430b9bee0c2c6d442d98c5a124211fc65f0b7e1a5409c81c904d2496c6db81370c26078412790f32086461410a860722b62b5411f85870b5649ec8478ae123661b4c36d82d90f12064497f8c111002139413b83b519b61a4c4a9d0a91995139635b8afd14850b6632f85bf026e1a5409c81c9208608548c2860703c236dc56a925b21e608fc2c3927b211e09a44a98ce709ca0ae4549423fa2b608fc3038ad5047a09a42c58d1904ca0b642a6803d0e0607324a9c65f0b7e1c442e848fb92a613946f380c51f89139627288ed09d223ea6c9c6071a4134662c58d1922b525764ae830105d636ea4aecde505ce372a32fcdcf026e43cc50f8db720ba09a40f08d9312ba0e5440291270cbe035c8228d2a9b2709a46f887110ba226642058d929b9f04dc8798a1f19cd254e4a884f312a526664cc8864947f11fc51f4dcda47a0a026e4c9e5054e26926dcc2230452370a6c7c03f21b92f563038bd49aeb37d41108f768f131e244ed89af068e27c2608c54f16260d241a28ea10f112d462d18c1103d92cc650889e1068e26d24aed04f0729139627984e511e1254e4a9895c963f00646c741e1963e07841f0871a963f07842418a9b03c128d643289db057e27ba2f4c5e90d21257e6ba8fa28cc32d4458f42b7856e21c21a0cb3113d907fe0828d070cc2) (ReplayFast.packedGroup 6 0x101c4be83e2882f089411091ee832f24bc48f892b131624b44918709108e13d40cb89250dfe120c54d918109f214c449389290caa0fb424484c70f5a1e3420b4197923e24ac4c5892d03a247f427c89270caa1c2424091810a36248c27a881522fe24a449884890de218f433587eb0f5e1dc40cb4847908e248c03289029243074427c853a923f262c496891f188230744904c419a22240a48fc91f1206211c4978a1d12451bfe23288468df31be437f92b68df3283c37c8a109867101c8a24bcd8a7e0ec2404c06d26390d5e1ab90848d6f1c0c35d86b70872165a2b7c6190ff90dae48d836b24a102966918113023e15bc05247998c7a20243cc4abb9f3e2aea5e3c1bb06461d52273c4e713712f1601681ec978714fc0c64b77802600640384ae9809e02f256ccb2314f918468e38611189d250629f86ba8c6f1b4c31b44ab95d6250456c8b7715d1128e25184aa94fb201c2b083f8944310e435d45e98a9a17a40dd45e79aba179c35a49c5896e3b920fcc16b03f10bf617e89c48cc729f4510432d865a198c5704bbf8b4645e466546098b4218225d3c7cd23412e962e084028933105424c4a759a7610fa41cc839211d29066c18fc11ed60bcc77b41df83be017c00f47d394ea28ec52987d31255266635a89990d750d1663d84fa86770d1419d8a40972b1a3c8db8514870f102c76b40e1870e03825c9cc6d08d91c3670c8dc305ea378224cd36925fe2e4c17a840925d90e3678682851dfd03861c6870c81170384045850d09312e4e6e08ddf05ea3832327c3bb17460ed2182c3051e3e193c79b4b8b80da19c24e1c9d7132a0aac43049c1879205544e08b6a90bb270c42e4b7d814e364a28fcfa506460a721c7c8c71192147c46741099a0e04221c6c38d071d2b1e5638bbe96e701b492a4b67a2b631ac1494b3785c2329495f4b318c862e92534ca6907a92cb67118de305ea3712593ce711c9a0bd471f4b1b8a8a15242a58b728b2736e45e6426595ea0994903423f8b2608fc5094b0f85462a92547c3d5151e13b45414aed95ba0ae44564ac5834e225a534c8ad09da22aa4e1ca69174d217642e88a50542222a4b7c0bf1c5909461448250929f0be493d904a87c70f8c97e48bfa3ba0be2368c6d1117d17961d08ac4851b179414641e383c630ca080c1df020124762f2894e922300f448846258b56189224fc49f191122fe36e891c90cf13cc4e14405880a25ba328c2f90ca2412a42bc079243e43bc11b481b9b8e12dc6e542fd89623d82146c28d26cd0bee8ed820b0dc6206a17cc85705f20bec6208e7c85f70bf417d8e8c90af2c9c6778f31061239ea426c84d198a0bf41808f36909b33146bd8f2a8533071414c42f985fe0be41808ed48897112c37746759bee129c6f746178df2185a252c4a510ce19d474344bba6d6213445f837d10ad12967678bc31e75128e25284bb09463b82566caed12ad115622c8b6108a9274e70581868957129481384ab1dc91296774902b094a40d2268c9d3069d037626884cf01b902d605a845a958f0f2416d4291847a0a42560d36908163ec24d3c76f042d240632b8ac690e724044d38a17055621ca3b7d1570edd2afe9cc80b701760ffa3b7c76f25f6160c9994abba63a3d9255ccd6905b929f611082191b8528fe00790dc860b35bc18282ed1d5524264848916946b33cc6d84291803a0a4249bc2bd126d283655f89c8892312441fc4937926e0a8c48a49f5857a0a8c55c494d8c8a27ca46cd04301a6329407a42bb946a253446c82bb1181276e0038608813b0274051801e93a716240f4445795de2b64575934d1281115622b845501723f7a4a6c2bd05722cda3b7d15725f6200c9c1829086d7007414a432186420c8c1b5894d0371193e1778e828133274c04c876f0c9d274e3b78acd013102d605a89d283d307a41a744e796ce13d42738b92938b3d6c2538f6487330e6486f49a9a05a12dc8184967938a26a21b5c1b906d6259a4eac62d220502b605684b7095a2b021bdc9f507160dec59649c5895a12dc80140ad815a12c424d903c93533ffc258900692e72df45a6496f92e6148c4b7499d81c24dda4a9c02f1c790e661cc917c8a1f143c16f4913978a2c6c7ac83091d050b0e4d482c2921f26742f8420f84220f7c344820e84cb160c2c6858f24f60992107c1fb185e08441078c9b07be005c00c8b94907726ac483837d135916e66ed8d5689b74c3c41d83d488cf2c8c403426184d20e5211fc52f12250226402839480c30184675806108ce0224054823f21e609f211fc23f04c2018427d8c7b09c6119c134845f09b60de41d183af04e6287c4ea44db88ce0184044849d815243cc1404451817e38d2083c0bf012d0226680806188ce093c13082690c32186c22f8613047e4ec458c84e300c20de424e90f3143e041c34983a524f6449c1ca85b9195602241e6845109b632ec794895304a5136e506890f13b627144f8408984d2022467c8bc70816224a044c23f04d20224228c379047e138c22f861304ee120c21a8a0d1ad632ec79484db1f221d42044c27d049a02240428174820f1274879806104c22c6411f846704d2453c1da85b9020e08ec8664107943e11448938107208a2e8a228c4e308a116e623f89f8893b018413082690c32186c535922520ba12742d685d1177216f42a983950b72)) (q (ReplayFast.packedGroup 6 0x3e4c77b861314e2427c77484351dbd0d8e2d0824f06c600a448785df1d4609d45388e8c86c7104c08b8db484c329dc03841a9912600ec9d98b770351045e08b875883532f5415d411780da045c0d48ee900423b6c8ef84070d1624cc98e41178b5200d40d48ee925ae3b6c20381171dbe0fa43c08f9300da1eac77b411783523ba496b8edb080e07940368809044608647628e990252045c35c868b221e0dfc3909145059600d42d48ee907d21e047c9880904323a640368ef70c2a49bc48785f31d46175c349828914ce0d8c26541a98ba6319c309861b0c323bdc0108edb04c21a2c306910f27662ddc7188e8d03523b140978ef31a0e102456c89b88353319c11187370d1a3bcc2ef85dd1d463b7c1448c3b086606a4233426180423b6c74c82610eb34554746426180da08642c8873d0f0e1d24104831504c23b140978ef3081240644f84261866e098239bcd4d0042102476d42e785ce01e22c4c58f0b1616248f9855105c11cc604c82b08e3b2f24232846f15e51a7e0d8833118d5199e8c280608c1f283442f4609a19a23622e1c03d21b9169e06c921486a70d4c53d41a5834a148e1e683c7134506ce47581230e6d069622381b321e6048c47581a483671bac291800b185e07ec01e8061267206cc55a8b1321ba1cda291cc2f03f6049424ac12700c106961278613034a1bac36c808f0c3a31c467485910e823e4c21c843524a6427c2f98d490d3234fa0d2d151092a002c36c81a5007a148c2d3933903661cdc5898a1b0ba5169e92d85238796414461781fb0dce0f1c0f444958dc21b641e681250cce174a1d7cae3075e24fa027c04f0acd04260848494851b021414642df96ee0b7a04fc58b013d134e84f807b2441132655f91de8843472c03044039bee0bd46ee43218a9a0c8211bc007008a08dc141821287af16b48aa815e85cb46bc3f742c1834606c409a42a991b6234c27688d6840f2a6c27341ef9efa2a449134179a1fa455c8c2415f8ba644ac03040838b4e009c180822703dd01e60418f6f02f2057c0418f6f00f23c9410382179a8e1e143a3857a840f02547dc84110c11057e04a8fb901063dbc03c8f251d66057c6f284b30a323ef409792371f523ecc10d82ff0841057e04a8fb90106057c7b741799bca02547dc815f818a01e4792806d1a1e3f02077c5a300da183c2bd40959f8201e479280831ede15ec3a08f930e8a1c9c39e874920da0864036803501de10d42198e511f7e080c25084ad09723e3c7dd8fbd1d6605e42f98bbf0af2085c0af8faf05820254003820705060aa469a8d5b14ea233a160c0831ede01e47928219017e0aac6f28cc1246e3eca10bc57b0e8a1c9c01a85a9043201b404b919f0556001c269417980da14bc04b80bf024a3792077c0791e4a020c7b7857b0e823e4c39e906f00da3ed406a80ef08723efc25c869f0a5e148c7598faf246605f47c78277032d03be03c8f2501063dbc2bd87411f2601b42d48fb5213e1d14393873d20de1d2410c8e5102f2197420f82ab1bca110c66092d71f65020e0418e5101de1c746f241799ca201e451f8f2481df33c43458053221e00847d980ef188a101c0388b770ba63ef47dc80390c0e186c097908f16461462077c17900da03ba0bcc0791e4a088c7d48123025e326c759408381063222077c079263a3c92041c08300f23c941128808810703bc678840b1f66017c97d80830bee05745b0905b095e170c14a817911aa242c13b83d70c2232c42e9408388163ecc02f85bf08064bec077806d19e23ea48478217134e02ec041827705824a5475942c1a11e018c0729115020a06e40e7833881df0b943068de508163ecc02f807909920b2c7598f2500da089490087410eb23ebc4bc8b61095e170c077828315aa028c16083cf107503be03c8f25044a01b44bc92010e821d643a2873100623ebc8c291cb05060b042e986071b261fdc06480ef1355326e2598fbc85830b0430985d285cb01e426482cb05ca32263068de485cb01e41728f2489933f047d780791e4a13246f28123221e3ea4825837f04463222264c0791e4a00d42d1806d044a07b43a287410ba61e0c7c98613213e13247da4c8987a226b2077c37d01dd132603c8f25004e10d47dc841321a901de3d7819d00ee132238ec71d1f8128fe5fd8fb48e3b02fc03c8f25044a01b40138b410e8a1c7439392168c1304947de4107947e461203cd1551bca01e42058c6d1f6501e687991551bca3f040838faf222239446d193a5049e3e3c03c80bf0c11041e6c78eb322aa37947e08e5104e2056c2d090c50f0a1ca40834c6d8b5a4562627c5a10826243a622c4091f651e3e01b930b19421e3c3174c4182fa047c0898dce986b30d41cb8391135930d6483838b12192f0e38387030e35274e1a78a3320f616ca4c5c6d30e1607a24becb77158d24c64fb91ca925f16ac495914e925b01ec06a91a7233d097e63d8b6104bd24a61d7892901524cb48a88bc292571ab435386851b3124a60548c348ccf0f2c093866700c1249e2cb911889234d2c24849259b623a1410e8e969247274c0c6491f806e18ba341d21321ce1a0c35a4903805a48b45e2428da3aa0a340dd4847a43e469c2fa4815807204d2287d10101590446088814686430c8428747ad8b0e160c931478d831e145486b46ffa38e4e8a263c6630826) (ReplayFast.packedGroup 6 0x2bec07d8af68137307400683d5120201fc2469141073a017413483370e16031c8e28d61014a026c57b8acb11662bec545846509de0c72063c901015e1bc433687eb0fc21f0c58b893d15a62b442768a3c815f252458189bb159622cc57d81bd0df613b493581fd08be1d4c545409b8de219b43f08b1714f626ac15188a2812b026c04a86191569026e04a845f00fe12348a0839d049e01740068c1d0c26026c57788a710662b3c4e391991621026e03f848d22820e74127805d001a0f54309809b136a13dc40c409b983a09a419b800d07aa01fc246870b20fe02ac04a845f22820e74127805d06f2184c06e8b03159220dc579894515a61bc433d84f5027e06f4057854b0cae0f0c032809b0fd61f84396819d0ece1cec06380f901ee0a8c1ad85fb005e024425a40dd943a13dc38a8acb158624ec41885fc8157212c45088a9260a22b2052c9af14fe0a8c45340958e1618743018753228201fc2e885ad04fa34d421e407f80da00341ea8c1d146221dc4bc8a37143a28ec8e28b8080bb00341ea8c1d232a01b44bc8877146228dc50e81d31475012e123824b0126191a006c05d0c32450402583a1183a00348998269078e46546208113024e048c6d181cf276202949d48245012a0954659807f04aa074c3e640a5814a0b4a04acb1900ba186422f914100960e8460e800d226609a41e391951882044c09381231b46436419b870b039e083c1228255032e0254329839304ce02ac8fe89f88157299409e4095a32a0f1c0dd83b709ba1aa49cd867100ff2cb459385b52595017602591950e1635d2006d14100961c2c1e38a9504d24504025919507421c2c60e81cf078e35d430c800d0fea191c0498105123a091a006c04b21b2465413491411b461c2c1d08c1d078e073c6ba86190eaa01b40cb805d0d260f3c30982d3137a43340068439214202ac88d907f03a601fc87e811b0d4a1402006c0dd0046025407382f3001a314452a80bf0042059a055c3c7079e3074385804b0d26465486c9141074209a46d18d7500ba18643aa80eb00da10e485080ab223641fc0e98d5d1c6e43f435281570dca1402075c06d032e184c064801b003237448e587f5137a0374006809500462954179802108c500360ec80dd012a008c07582f318a23c147b58091009a003206ec06d1b06167c2ef85ef0f9e1f5c836875b02de037417b82f51ce905be10186c10432314206ecefb1aaa3a3a02ed141009646541d0870b183a0f1c30c875500da21ec4438879058e190c03c404ba2821c2c60e81cf078e012c30c8ce500ba16b48aa81f703ea433c9d28013073a123416990cd02de28d459191f9055a03720b7d30f121203b4011416d8a0a10fa0a8c2b304ee00f4304413d9302262489b898c80bb073c8a0804b078e1c2c30c8ce519d201741348123024e044c60e8c75027a160c22f907f090605b45a981f9030205f407980f118d6292c21f815117aa298c3e6416d8e1641fc1e38c7519ca0cdc82191cb21fa05b495282b3122202845b380bc82db054424c8f9f18161f341ce894b1622219c39a41519cde16d498792ed157504f69d883c70e161864672858b0ba2197c2de89d5015a0bf4241843909ce1dfc5968543081601ba02ec3c70e16012c30c9141183a09a40e7805d0eaa18cc56383210a9a0d740a8801918aa41fc05e405d878e1c2c025861919ca307402e905b02da3e7c09e8023096614020b6c04b0c3201741e3870b19ca008460e905b055e04f601085bd027a13347428a350a324c3c1798022827b28a427d405d878e1c2c025861919ca017466f8bf312a901761e3870b009618646728a55078e1c2c025861919ca33a460e81cf1f3e025401182f3184e12cc742850117e615840b384fb009203740d58931082e3002025c70b04d2305c83e804b17e6048c96b91cf16322ddc8a78d2880973074385861d14c2180c83e914104d2073c1e38b190ba2453c2d6805d027a11b40258127073a0b74206413d955a062c0b6835f027a0d04515870d024e10545ec413d8cc610442098dd30b690176385861d0c0617442d68b19229e307453086010bf241f43a9914106f2073c1e382a9155a43f402e818b02da003c00b8019027a0d7c1aa8663099605bc850839d1622252c96a88e686ab0fac2c589e910ca27c44f9837f068227b405786f120ae0e744e0835720aa0d52154cc1d0e164504154837f073a35d2154cc1d0e1618745308c170ea645041348467024e2a6c2da91cf05520a8c55584f31551119e385861d14c21c2c025839d05ba105c0b3437f939e26ba08bcc3513ce26ec1c489188063009c0188dae80fb0a04592827c80d7471c2e491de8047008c2e9403f88924b22011c1171b6a00fc7188ef700463bd40358e8d0cba29c476f84331dd101ae77b806d007e38c408b8db5017e168403e837f13b601aa1bfc40b18da3b6a03ec5ad022e36d4110912b1d31008e3098ef700da00fc71881171b6a008c05f83631d46349c76a807d274a3a321b1c5a10dbd01f62d080bf00da08945a087230e8214bc465403f86fe3a342d68ef706c63b7c2ee803f00da045c6da86130052168484f9063217e1f3c48782791d4641b4837840b1daa01f476d8d1b08864bec74c436386fe3a3401f8ef7022e36d430985ad20c60d8c21a8ee886ff045c6da822500da303401381ed0e82))) (q (q (ReplayFast.packedGroup 6 0x3c333425b84b6118447e425b967e23f212ac5250809058e29681c1232e42ec0b141a589720692128c3010045074e0e985d2849725fc78d8988848f00e494b42458572222210bc011042d088600481c9186d085e00d82908413040c11542038a5a19f2100c03d039907be004855281c31ad434386828123026404880e0835b0024095862e831f12c4259802281df217402e88ae81ab01741a7406984e241aa026c2ed24fd00c630291df1b3500360348dab00623b4c00693b30c1a39f4715826f0502008476384091d9e04bc6668eb505f2088c4bc400d80d236ac01880531da61ed49d98e2b1cfa09bc8a2828101f200342e940319d2601a46d58031025e3b3c0108ec7009a455473e404d8812085a018ce9300d236ac75a821f01aa39f42bd873d0e9208041018ec704120c5418b8ea7009a00c42c382de809b00247698e7d0af61cf4763804d0b6e3ad410f82451d961d246d38e9f04120c5418b8ea70b1a0f64077828124960da42a9861b03dd00c673e857b0e7a01342db818f1d9e3ad410f87491b4e3a7c018828101de0f6c2e5418f88120f6444940319d6a087c73e857b0e7a1d2410483171d4e0c54018818f044100c67698eb5043e0914765803107b606b2122c4070cdd00c64498407006103be0778ed2840701a40108daa81df25c46ad80ef1d9108067498283238e330496b8ec681ab01a48aa8daa80d3035473e8069081631b476341f380c2268a034c06d1da6168486287850e3e1ca40f98e2b017e29b4003806883e73b4c2d090c50f0a1c7c01480d51cfa01b43c08f9303e6160474941f39da607cc13a8e9f24de07de3098d86808f011c0fb41d784b649ba0d9c7250fe906b676985610872121471584430866332c76492890e790356769806d14e20894765859109ae1cf4767906f035a06cc06a8ed0836706b40368225096e4c74011840b0b56399c76341ad80123b4c5388ecb00da08942c887411f26184c0738ec908663b4425b85f300461a4c31241a5896e008a06aced30ac210cc21c84851d923064715409184760dbc0d582e480170244387400980120354223800b035a023c0d283bc835b30bc0fd857d050216b40d6400b9ae2002a06ac22d001206cc0d280d4836715f40048c2f07960f341428d710366310c67a8cd7062e0ba453c41b3985e0a141e483cd036630fc66982ef06a506ce61783cb079a0f1c1e89271151a0c5c61c40d584fe111a004cc2f03f6002406a85ad0afa06b6291916d00c1002e2be8cb9001632f206ac3cd078e268c1e683c901aa0804047827d2486184c0d683cb078e0d3c2d58c2f03f61b8436c83cd00c232845c741ad985e49e412280ef189612f46a440d58402023c06a843f07920f1c1d983c9078e2f3206ac3cd078e0a7c37586d90c3a0f2421981ad0761002e61783cb079a0f1c10f824a801343cc0d286e107921b641e683c70012002c28d86b526060eca005c1b300da06941e683c703ae184c06a8b7304fa08b40058c1f17de4b3c5fa40d5801249b40d280d483af00240d2926d079a0f1c91380d580162fdc5f782f51845002e0178009036601b493681a5185e075c1e483cd078e33a4101818107620ed413e86932486002c64e8c73192e320c31085dd01aa1cfc03d8ebf212a1f5422183ef0e4e31fc53692d71775002e1e383c903020ed4349806d24da30bc2bd87450e821c9c7c9824717f6035405f8bdf1b2a0494258800a848f01b41e683c71a8633746a485f305ea184c91342038dc20f2437586d90dce0f341e38ae70d6a32440ac83b3120609f49218d3e8013069461783c9079a43840048247192215ec39e906d1b12080c62b8cc684970c5c4c989bf054e217a123c3cb078e12b4250800b024e32cc1ca8cfc801300240d28200848b365425e8c62847316fc19742219da21284766420f89da156a0b7c5df02dd07e6220843f08fe43fa0fbc2211c9507d655389e70546233a0dbc4bd17ce12e481f419d833a104c1c3419d99b236ba0c5c69b0b3e177c2fa87cf20da1d74310823882df1854627403188723b2a012c0311d0600946e14151861e0c3407292a2827b0c4c18883372375046e35f880c81f716fc40140f980da34544c040f7834a2442075c1b70519039e2d0909e80af015c12840df8dc21b4206ec1c7053103365448640818f1bbc59140af8b42243a055c0df1a9d0296995869681372d244b94095834a373a03fcaeb15ca11a4453405d8e16450460e8269039e0f1c006805d00fe123432580951b1e09dc07590fb01360414057907f018e187460b860302a243ec1ea8337014a36cc05591f9019a131c1d68a34818f1c2c83f807f091a09a460e800d00ba45041ce8095013602bc13b80eb049e0f5419b845f014a02ac30980cd01ba03da057c4830ae5026e60e91410e1609a4006805d00fe0e74246809504ee03ac047824f06f20cdc05780c70a92026c2fc8ab4818f26cc45582a3150502be1ea8613015e031c2fc861d08be039c56888ab12862be441a919881cf0f540738965115a03de1518a8481cf49ac0e081c51095031e1ea890101ce152406340eb8c0e021c5b340e795a2250c57c83c10cf604fc31d40c787aa1bc406389ab15862b4c53d84ed03f9031e1ea86f112022c5c3f086731b4229a41518a8e8137026c60e800d07aa017438591c51ac202943188acb1166) (ReplayFast.packedGroup 6 0x186c0eec1ef0ba102d62a5841f20de1f3c3ca87470e52168c1378ccb17f60af484f408b8c46034443540839842022c411802d0a8e152430f86290c56303c5fc84a101a2306c24584330f4e020c604408b995600b2041c7930b6100b61fd83eb03ba02d401684b7094e103420b8d8b1836359c2e18c9301061cf43c3906f07ee16c4696808b1a81020e04181271a090fee1f5802d096e1034207841687d7077405a802d087210cc6108c090bba16c43ca906f0e8e1f3c25e8beb016a308401684a70962303c60a80d907d62fc47048c0300da41aa1f5c0b5005a049c5ff812501062ed20eec0b5005a208441181dd096212f42278885024a049c43f85c3086e20a441288170b62422404142ed886e205a0eec451105d02d601682ed016a12dc41740b585da00b441084a7102612c422780b5104a09bc25e888501b2077440b846b150e20ac26682f510164514205844683bb152c22540b5805a12f40ee82ed005a208425388130962113c2cf808f0a96151c44280d9061e01042e682710d361cfc40b850308d62a1c41584cd05e2062c4138987016a477c3028a27156e2e7c15588f6861f036470442ed805a0c3c20b830f05da00b41f583fa8897107c3ca87470b3e09bc23b43eb8b3e152c01784bd0962316406c844b086634f420f873f1c6a0fac3ca869b057a1d1c68b85911c123232225c26f04e232347048d1687f712c41fd44058a96152498d430f861e101401685610a8a112c29a8b311605112e2a3854516b91016228802d05da167c20684a71ace103c017854b0896102c696808b080a3502225c02f0fa20fa46a0877d01161e1c1fb8d2c861f18c401642ed805a0bb42588d7e85db00b42258d3108c235b426684bd096e31948818d8b1aca163c2838121061d022e266844907fe2c6c045856905d91186253802c8897112c2058be1005a12f43cf4451896e00b2225c02d0b4a1f442538d451ada112c25b8d8a8897151c2a285610a062d8a156c2ad06a6439c26785050371111e092887e882f12c45d9440f824a2f6a206c4b7097a317a019cd7d13c20a8c550402d9b2e00cc0168c6d193d1016036845087d7107c83380e6806734cc019802d193e16b4205916d17c900ce0168c9f07d62f9420287870efa00cc612802f21a9101601d854b0a920fcc022807080670fac5f2802d193e152c2a485c3004600cc3be878707e601143da4033806643521f5c54b0a9201241f987870efa1712016c02d07d634cc205872f07ed0fae1f58c25005a168c407840509fe1f4410e8d4b073632d2202c3eb184a09bc01680270a9610146a5841f1c6a1e540328564880b00b42de84151b0a203c224843307fa364426684a11ae50fde2a585490092102c1f943eb901e0fdc39e906f0b620faa1fbc02d004e168c1f2c06d24bd00b65f283e5184a00b413785a3101e1b242a58199032a1b0c1fb84331a96107c39f87950e521d1c91880fd0e950fde6c883f7095a36121fbc1250972008a1f2c80f07ca0fae21a8d4a87cb00dc2a585470a92177420d87910e264ce43da8d33008a014c1fb85b719690f4633d8b0c879f4c746de43cd8792192a0c2cb09030903fe8b48428803b162c00e823d01fd05c601b8171053d0f2e924827c81ff03fc0c943c9a71a0cbe381832e85e731741e4802305e601e21e4c2f51abd012e38292e7155d0026004804a878f002462d404f8012013a1e1c00912550f06004891e877b002449743b780121e3a1d6c00912610e4e0048624870f00245e3437f80122e921b7c0090c210d7e004856e86af00242844355801217a21a9c00913a90d0e00488d8866700246dd42d980120b62197c0090ff90c8600489dc863b002458f40db8012036a0bdc00902f50c5e0048a24862300241db430f801232a20bac00902e90c3600485ec85ef002463e42ef801227da080c00902010bb600487a085cb00242e042e380121d5216fc0090dd90b1e00486e48567002417142af80121b5a156c0090c590aa60048684853f002431740d38012034a14cc0090acd0a46004854c80a30024028422f8012103a0ddc009045d06e600481ba832700240dc40c78e12120c298918080ab002408c886309c6162c46685d316324ec402a86390b56458414c8c850b7a16ec45a892f06860ee43f587c30f5e031c325816d80121c0c3438552818f04640958b7709c6231c06384e31182230c32c849709c22312063c00916ee32842c5857108fe23249bf845b145e00dc0d5877b109d015606380551632174c466812516ee218c097816d18f622d41a188410522125a0b6c60516ee13ec8808b9109023a5c9bf821b00763a12063c055163223340928b7710c604bc063910117223a5c1a1821b116a3a142d68bb8818f233402a8b190ba604ac0928b7710c604bc46089ff18f6232412d88b50686195c0c98841265232dc448849701ba186453b814b0f6a325202ad3b11632174c0928b77194204bc88785170c1a015496b829f13fe19945198839018e1c0c30d8640818f0024063816d03750a7e27d91010e1229f430e4055a766174c8878b19024a2ddc431812f00aa21041118e8480ab00240979237220227ac345803100aa186c2254299825e16ac6668332852304945bb93b116320a4423f83e48523002409786050b1624bc4208b91246e141426785030376186c040428da1ba)) (q (ReplayFast.packedGroup 6 0x2aca168c2d109de4122168c0f711da0a9c55842bfa6d21054560422f8e2e105411740438146010a154d0590a810a3e062896e84d70a446954267865606e2066c0cd26e1094617f8250845f10246d641d5867221020e9c48309f506ee0e88a66836f066498e8dc51ec63d1401480af009217747258f4d018a10d472041999cde4c7471f8dc51ec63d1405f8f88832b064497681950bba129c812419599b6064434692fe80ff1c7403f417f88fe11020bcd38b22c105862418c1682b70cbc32541158b324a049cf83bc8223372415c8b0e8037006c16a824c81ef2d0c5998b4481d70f7c10940e38656171c10a8019056503862c58c84801324a4004891b079101de08981468003000403b40d180021f2a064c0010e75022e35786a90371002600489410302022c4948bc3016b038409380ac811725044948bc321b224a4004818122361ad404580f101e60daa045c16b0b1603ac1b291d5002e04440ba81e0801301b4004892921b225041bc93730e362f0c6ba845f01060b0c5d3408391060ae44c4400992522f0c48d90d90e3625041d3837926e6294c43e8a4900120b1483d82af05c614e45288d7520f2117c3b587c3038a0b0c52b926b0e2a293c27184d901c5002686c892912fe1c6c6d18b6524a225041d3808300122ff49d481b10b0a30b2004d0d91252250438d891b16ca2f0c6d1897f24a2020c1d38d7508be21f49b98a53038a16fc10582c314ae0bcc9358327149e08bc0e4800922ae05e407c8db319bd020e19d834f05e501ce5f381b7034a3bc2026c113023e03da01fc69f052a08e2016c5ad02bd000e2d582a90b350006000808300590006000803f1016000c000802d0b5612845f18d24800710e46964001807e022c21a843900e600043c58793000610246bf85b11a79000e001804d1a79000e3c587930a96151c0018577083501362568d40800300fc045843500e6152c2a3854907ee1014026840907e60fc400380010aea0fa43be906f083a2f3c3068ca6811701cc01f844f1042102405a8817086e12b44174073805a32cc039808b007e00b46668d6d195a10143c587930b6210d469c40b58a9615242d085b1000641bc1f9877d266101ce039887f0052102c05a407380e61e2c3c9803f024a221441084b90b620bb44174073805a101403940b587ee1e1c3be83e90b422082045c49b007e1284045844f087235e2045c4a10952032404587a50e2602d2064c03f019200f4068843902fe4a5c41540d1805a156467640c9807e221421c8c5e816b101401680b5199a049461840b5880a0fdc5e08ccd005901ce666882c809b00fc5eb860d195d00fe039804d086600fa041c5ab22b100fe01f84b90952359c659802c807f00b401f8c5f094232cc6294073887e01cc298808300e601342a5854708fa14f44b5408380e6013401686c90a96151c0cc81950d86020c359847d16fe03f45784083809a01cc2b0803f010600b405a8c4d18b2075424d906f18a611f43be8629092e31945f4801921fa312205ac08302b612cc68b407381920454068854b009a11fc2a2802d00e62e14381835e80e7152c2a2807312da1b240cc81950d8602d2068c04d087e10942424073809a00b4039853f072501ce02681610b1600fc01681a1087e1124068842700e60afc26f40738a8e01340b08545084a23cc23f8b9701a2113401f818d06f20564041802f005a18e403986cd0d961b240cc86c309c60bdc0a48b2b173219ac3f087e90ece1f6c1ad8617055609ac2ef885682c305842a385450a962dec01f804d08660c620b0c5470a8a152c5bd8537087d02d607e8af2807f00fc21f80b5022b14d40168393009902d605a80c98a8e15142a58b7b009a23cc23f8b97057a281a05ac02d0a96151c2a481d1019202d45b884f90a76192a05ac02d03a202d4314910309f214cc32540b5807e032407285310d464dcc6238511016a1b6c27c90e8819311f4026403f809a00fc23e80c8816b00b431c86c90a9606640ca86c30a9225a45bc80b51651032601f80c9005a152c2a38549037604548ff88df16e2192c06381d302c22dd20ddd373208504569c58400807f01341338485022a151c2a2854b16f600b4325839b0e061a1c172830d149600fc8218061029606ea08ac1150a8a099c2a5854716f610ac068804d07f6049c09280610909045601680d104ce15142a5854716f610b421583fb009a0454090848505a24dc4285850d02ea0bbc05e8453051d0b462a385450a962dec215883d05a203421fdc54b0a8a20f401682bf239d0e1697d8a3284cf00b413384252425099e026844901a2099c212804d0892034421393710a8e151441f82d1805a0afe2d58c2a82c30afc59e40d18a8e15242a28b1b084a2e22064c433009902d61c28160809b00b40268559105501360418821088200b487085cd04e216842a5804d01920344409862905a2205c39f80b50d26340a026c0831042110401683fb110a43842e682710b421034412804d0e7a02d43d1840f0e66204a207c5470a92333a206c0831042110401690e10b9a09c42a385490b5e192c32686930c3e18a4409848b0f4e3e4c2f98613273d0fee1fd84b9105d0fee01684a91026020c41085a10c5200bc2d5922b0d261a9c35686b303de0dc42e6859b02b609c4423892d104e17ac40b40b5902e02d441243eb8b56) (ReplayFast.packedGroup 6 0x1dc3698ae10e061c2c6db813715aa258406b82011a4101ee03b861b0c0e01ec388912b00da0a5c6db8089a2aa00843a7407b80ee1c2c369808900f601b4161407b8c0e01ec53b80770da6162c8878ae10412024412382c08123181c03d8a770b16443c10480770da62b84381870b15aa099404c907b076a00342548ff880f701dc381870b0c36181c0f08db7026e41748ad8ad50b7e1a5409c81c900f600b40f08db715aa073203dc1e10b8609dc4008afd1bfe3cec8008a711fe101de1eb860700f601dc01c826080ef01ec04b8db720ba16fc34a8139039207448ad87530c0e078456a805d163201dc83f92fb01220a0405f8801076a357487384d909cd02fe0f0828100ba093c30980bf19ce06da05fcce903c2093c30992ff032200d40f687411f26108c2f9409183c209dc35b84390122259a04bc5ab02bd01ee03b807b026e2c645bb82c120ba443c8478d2880f7181c2d5912b05820a5a03bc607052201dc03d81e11b6e04dc56a924e80f7181c4be40778c0e01dc130810316ee00e409a81a30f8a456c19581b906d20aba03bc06103c2181c194832b037201dc11d8c8104f501de199813680eb0c7410a4047843e088c8f740078ad649ba000cec3000e000475d8047087238a2023c047005e168400380011d76174c30986190c3601b421984831d7201ec067909f017e1f3c3ea8da920de1c9c5bb9093246213f40ac82df21e22102034c2e50575011e04780470ba60f6c1408076808f3ad41388371005e168400380011d7610cc75c807b0bba45546d480bf14da033c39486130fae04540348022800f3b04002c179034900067618615000238a40028e9d1d86001c6d4808304ea39ec07c866f0432183474840079d86001474e80011c5229c48608e7a800b001c6d48ec30b42177c03685f10f9e41b407c80af000a0a0c142868b1d21001e036802902de3b0a000c0011b520304209802f000e3adc7618479008e110c97d8e90800f3b0c0008da9009203042098b14800300bc047845f187a3b0c2d0806d01860d8c74e80f9153202bc23d847923621df43c287810af215fc2ec85db0886001c03a87870e523e4c96b8987012e17cc75b8ebd03821bd41fa84c301a21314260800081f3101c0108eb68107174c02e807781f2057403b910f0105057607c80770e362ff40d581a303620d3c0308815053d020e1a781e080ef246c2c592510e36016c0418bc327620574241807682bb000c1f585bf0d124ea203bc083178600244cc805b2762138c03680f906721c6c0418009032e2f0c22f92511236146c6ae815d23962ff486693a9016606cc2a883790ca62d943e980770495057658c80f9010600240368019092e0d3c82181d481f31c6c02d8083048a246c2c58bc324a2476c9d8820d0006057424181d3225616b407c806d08fe357487e84fb020a19942708839024e463466f8b6483a7008409781d30cca20e434381b882bb246c0418bc324a20914106858b2762000c58c815d16ee098468e80391a510576122891b0b161c6c02d8083178649448ed912b0b5a08349d8800301f21a4c309806d03c2057465f848308fe43f497f8191057e1a942f992ed0fae0bd439c4245a7621c6c928805b00da020c004819708be246c9d485510ca619945b282c3090619c41cd87d300ef219c03b408380b61c6c036808305ee01b40418a5714b221f40e282c300bd020e0368245131e016c38d808300da263442c81c307260b22122c05b0e3601b404180770696091403684f313622d9217bc48314a5020e2418082848b01b41228a5880ef01b45c382b914ad017e279879880b7494438d805f1aea1c245e1806d110243dc05d84590992109402d854102920bda02dc71b1aea1c2402f806d24a2220405d9157238e477c03b85d10b5605fc02d81c7900e0cbc039407780da01ac440405f80be138c1b583370e3601b46ba8bc30e1201dc0e38a5714b221f452981c50f31071e271806d057209140418887038e1e6203bc06d10b225fc0e1898d00be138c1b583370e36262491f855f06f21efc3f287990772263c31c892680bf246c928836b01260cdc38d858b00da35d45e1870906ca017c4bf898f1312080c0cb8429230601da02fc36506d6368c331871b182e246c9288093074e137c02f90c309b235d45e1858b00da2d94182807719660eec1cc430588520eec18243a79b460d941d3871b1aea1c245c543a798de3d4a1b2c71b1aea1c2460b891b24a20dac0498da3066e01b4010812309be0e6c5b283a70d720d921d3cc171aea1c2403686a514450e6e4bf8859131a26244c281c324d50dae1cd80210e36305c9288d7517861c2448d8a7723be0e9c8e7836b00da03e4352849f1fae403411192f2874f00849d88ca10f6a03321cdc36b0e3635d43848bc300da07842c984e312fe26344c789890abe0e4e3e38779133e2d921b5d2af00590d963528a5c847308e400c82e086170d94128830a86cb36f44718da486bf01b411184e51be90d6e149827315450cee2098d188203172402f8100865f133427d4317a0661a6c81a40338066296c436430d8e0a2c1a17fd14f0b561c0c6c6426580721b54369880515c2014c13282ef81ae330a176c977073a183c47f88730636270a172c05d0ba50b8e1288e8906063da2168c31707f103de44982d109d613dc07b88f1054e)))) (q (q (q (ReplayFast.packedGroup 6 0x83a079c91301dd03c60e483a92346174a00ec08321e6007413d817d04f90076879808301e203cc0e4824b003a05a49a0424b84ca0a140be824b18ad0a1624e808284cb43cc04180f1242a1fb2125d0f301060e8c16b42478152020a122d1d31009062e178818a8457446c2a840e38da6038a007c00f05f5075e2d181d6843f009c1f24217966e0b720dbc1b70e9d081e2c1858882ab05545ca420389c6081a0ccc5ab07850656081832c8327181c5b34147953e2b1208acac70656045209cc2eb060639e207ec42508a901e6011807905d20bca05bc493108102ce0598a11016e4dcc48b40b7816628440ac80fd016e285207ec0fd056e263207ec139143202cc50880fd26e601744388917142a06f437983d50702210c4ec4139816628441b680fda72602cc50880fd19d6245a07ec159033202ce059806d131902ce09c81931432245c05989d901fa28544388b6907a903f607e8139122e02cc4ec81931432093c40e86130e16051c14340fd8326286405989d90cf604e448b813f049e1bd40e0881d13ca4e4c3098871022203f463c820309c60652059c0b316da02cc4d288710556017450a40b3832628648c9823b272602cc8ad4193842e26340c982b71429085e10b919513c9085e43881932721080e09c89170a5615541be8ce72165064e2aa8ce70272245c295808300ba279443881c122621ef485c83d510ea276408886070f2d051e438845f08d241f44fe4139810604e45a788ff07aa04e450a80091432464c4ec867b070621c450c930f0f8104e62468871022204e40048a190aaa339c0a3918f0325066605b8a10832b0cdc02d413990e211bc4f840b7922e120c06391f51536282c50c84e309f2281486984890f661ea43e483d4816701744f28147122e27c443880bb13fa119405b80830d26043c5088203066e02cc53587b5027208b411d8974828f33ac6738a11001228644f88871017627f423280b70362068c041881f028e02a4630819393b2155c1ea4139810643349d9827c816702cc05b81b103460cdc02e8607002a09840f183950272423c08784fa82b7088c6df4049809247da075c3b300120ec2045cf831f364cf4810404b864a0a240c94015802a012c00791848097020c07585d3002a085c193803d008209f4140822b0c0e03cc102808b0622030200ac0f30096174c01c8041010600f413e8281045603ac10b80150022003c51c864f040a16cc4498bb710ba262c268812706fe16ac97f8499057e0bd4976404b8082020c01e85d3007208ac10f80eb00260044093804b276201f2025c281074a09f430986070dfe2c640ad89d322020304219804b09ce16d40ca8198846f34ac2ca8c12845703ac1a68216843f00e401e80eb042e020c0208011001e0a04220812703020d3413e8281043e2e8c11d81ab0a4e2e4a10fca4d08820ed41268a450d561ac41b740eb8ada085c0418041007a003c0798103043e423c89383310da61b6c37180eb0ba608141e4805b0d6a033c27d421f8106010401e8ba3163249ea10bc2e50ba600e4007834f0841076636d8c8106660cc20d5c0830476224a07cc27d010500b607c895e801700d44a940078106001c6ce80610b7e45846fb8675096e12f46f985a70001001e0308613005a375c0ec824f0b7e00bc0478df504fa1684003926f0bbe0d8c87987cf1b5241b411b800a805b00b404782811b7a093c030808f0356017410b41ab9bea16a401780610c26023c6f5843f087a1774269847f0c36186434680af06be03b497d83cd1ac6000433a82ad0355085e0bb85bf011a17ac10b90fb1826217414d85ab032d085e2f5808d0b16181c11d83b5177a1c0c23f84330006179a10ac07b0d150836303860526b9082636a8f0284031bc49af86a081b74d7406d41ed85022e2a0bac211145a0d3a02cc4cd1aca141c651805902e907562668ca300322c6488041d382064b320e6c0dd19c6256a0d9c64b0c62008a044c0830112093c0db8f2d0e2206cc6f881d50b221d047c9873d0e923f8c0e981cd0ba6184c241805d0be6039c0198fd50a52290a0eac8b903a7014c88f807b230907367ba81b31be20a0c8e38cc125ae3f3a044c1b31be21c44044868b00b6447a044c06d036602246f841b7836637c4388916c8367018c0d5c71102bd065e2018dbc82ef16fc34a416b82d605dc0c9416f86764c620aec3550d1e0aba074c1a1220d00ae1408082801700ac074800a826f236c46e88d71182260c428411583720d8415740f986020b9a068cff50d323fca067c7090ac21d4a060d0ab017f1a1c0fc40918866261a03dc05b010645545bb860714ee330c01b8b191a5601740918093069e30b42d5807b1a3a34a203dc60714ee020c5bb8cc300b6024c8aa8037163234ac02e834f185a16ac09185b31a5101de054827c807700dc01d828080b701dc30d870b00b601dc381870b0da6181c2c5807b23b62b841048091017e45541608ad5018200dc0e6407b80ee1c2c1ca807b00ee1c0c38587090c361b4c30380cf01a236dc872905d15aa0eb482d81c9239e0ed447d40d180ee186c065807b0e061c2c38486d30c0e162c53b9155221e4b5c14b90cd042e473c0d882c1047623d42a7822b017e192c31b83b50ca1033e03d80770c361b4c40280911a3a081a060c60704c102fe01c82ee8123181c8ed858b0412) (ReplayFast.packedGroup 6 0x18f41c884750d8a08cc27a89ee823f2484083c86f037a283c2958107142e26dc08f80b30df21ffc32189390f7e1ef44f187e521721c1c0e7887513ae0e8461483dd13920cdc9744107820e26da08fc109141d041e5078105020e02ca084c4f113dd041e32280ed072e14ac43781bd11ca1ffc9b284f3067a1efc3de86770ac627243b190b90cca04f43468164820300740d740f387123262065c08321b621bc0de83ab073a285c4db89d701661bc41c040b980122452055d19515bd02762668c69194501ce14082090fb9006e06a80ab00361b7455a401ba1b6074406a801b1402020c039827b020630b42d5809d00ae299c1938c770ebe2a6c09380b8813b040c0b0833480e7006c9d8858b0b5a01cc89590db09a1006e58c80d50106006c86e80731b1e46ac009870903de2e6c170401b863e2c649d880830b161d0c13d809d21b61c242418a9b22ba079c17f875309c6049c27c801b01e644044928263190d027619180e1004e0274126861b0c32147c1aa40ab815601cc041828101c22c648a7827b004e4ec492580cb0db60c8c1b982cb033e468c42e40cb80e6020c140809d0c3209ec01393b12496186c28f80ab01c22c648a7835500ba02e6165885c81570274013801d002a11fc08f8342813b009c039808304f60a049d8924b182e027400e80ab02460174093846d035502ae00a8b6100d502760708b19229e01cc041827b0502009c9d8924b013a16f407980ab05960d9c2c5805d03a60d3c0d582d5014e0c840968411094902ae079807f0c0a1f7442e409d80e6020c14080a901c2009c0398083050209ec2cb809d1632453c9d8924b0156150421b829d0d46020455c8109025e0d3407980cb068102ae070802700e6020c140827b0b2e02749d8924b0156181483e845b01721f744c58241069d02ae070802700e6020c140827b0b2e027458c914f2762492c055891305960d0421d90ff0a2a1e34084812f069a032e26381aa815701fc079409d9632453c9d8924b22561eb401882cb06e60a7403f8b0926761504251406ba52e01aa039d0dd0026363c01381070b5a43cc8aa80e10106162c9d88b19235619242dd85bd00e602741a784d1150209fc0558b8d01962b3415881aa819721740d5816f05620c24549828f1b5d027601380730b5a2fb2039d1ab0b764ec486e80111b1e041c2d680830c3609fc0ee824d06d201ae02e81e8804f0384041858b0c0e009c30d93b100d643742d691ab1b1e004c89581dd0b7609fc551815d09a101ae02e806b004e020c140827b0476038404e93a3014e092c041827b04762c649d886070b160a24163834f23b60c9c0a9869118ed01ae04181bb004e0a04035843900e5027623f802680d7020c01382811632186c0dd8607012641fc21c93a300d6137c332834e80d7440c0564027837603840418027238e00c405d915700d608f48d582810c1a0274093812d0196010c08040cb8552071a04ec027238e020c03591ab050200c43a991910992032c22a9157182e06ec303809309ba10dc054899d0096047c0e3402781061d4c8c88c17163206ec30380930506093c9d1809d00f6137c0a7820f09ce16d41a090311ea6384c7bf900d205e167c0138f210e55053e9d18c170c0e024c04e84df00f6020c3a99191145a03842df91ab04f611b4144814f0032004c19b858b11a2088460382030e31053e04185bf23560a045be8174813b4e8c13280e10c0e024c0dd8a2d01061d4c8c885bf235609ec144814f050244ac904812f09c60cdc2c58175024e476c165809d0e62115a0a7c5bf235644ac904812f09c60cdc2c5801300320b1c1108127029e0b2c04c82b1095509969d180830ea64644516824b93a613ea107d0dd1c06262a0ddc64b01c303840dd41e78b160bfc49340e181062c6438190dd0b5a46ac6c78011002603840ee912b0b7609fc344919d055e0d6c37441bb81062c649d88703050209ec35b85ab22c203840ee912b0b761a249258aa3069e175468941b5803a10a20cac6a903b906360ca9206830f0ff41ff858f18d105f606b801d01e904e64af802d148d01e61798079060204e208ad207022a06520a8c01d1ab1050e8728db70375044e00e85b8812b047c089809481374dcc04d80a903cd026e04d87b70eda4dcc56e8143031a0de400e81c902a2061c18c81af02922d1c58e907923a20b1468f8b0a82a34dcc5a5809b0f621fcc56e818d06f2146c29f8b4d21ea19e40a8409ba6e605f404d853726e62d2c0c6809b0a362b740a18379168e06d458e9373041e06320dac67921ea1fcc3b3831b0fe241e45858d771685026e9b98add0c8a1a4c0a1801d0632026c4f08b4b0c960d247f341518a6e2d1a0a1d373031a0de400e81c900122d340a88187063205245a3809b07a22c743258b4b036a1fec3b88143090e201a107c3a303cf01b452941518a6e0d3c9b98009169a2d1c33c89e1031a05cc28d8add0c8a0cdc1bc81c9169606d43fc87f30ec61d9c10782c520f2054458e81e70746294a107c18d06f24dcc0048b4d168e19e428d8b4b036a1fec3b881c902e6299c04183a3163a1fc40a18b43090e16cc2578a32831b4dcc56e8009003a2e340a5818d0a3607247c3937306f62d1c58e801d169a19143408b4b0c9643d43fd87710286121c7fe417d80122d32068c0d11fed05a627691e72246)) (q (ReplayFast.packedGroup 6 0x49412282db00f100ee0348893021e00ea065c0cb020a1914121410596760ae446e403b82b6138c449808300ce057408287890c9600ec4ab813710ca02cc4f988e513d900ee03488930c0e020c00e8151000206a430682610e9a00ec13e828902f5057627d815a826f115c09b82b91cb22ce2033d12b02f2019a0adc89300b601a20abc1f904f9054e27384fb011104ce0bc8f588257452c0004129845243740ad411f9c3e10e466d410b909a26ea084c69d062d03de10283ba81c7089403685930cc636bc05590fb1c320c5418f87b904623782070cdaf1d06087474a40df9eb238641138fda81b700540f140cf80422d840f940c19a6a338205fc23b16d502d60bd83b4815702ac9c640ad8df619b4891855c8157156402e834f020616ac61640a1921a0a8c427403f982e00fa03ec0070ba501d625e8df6809b16fc2e8804d0756019c2e980031125019e008824f125201341d5806700ea16b413e85d30c1a0c9c3d685f706f216b438180030c0e1d4c8ad81b90622068c3438483066e1a4c05a813309c612ac0b389bd1a5e290203ac01100ce0c9c026827705160c4406085d280cf013400883ab069d004603a85d30006004402683ab00ce16b42c3892904fa01f430c80c10622224c02d80cf09f6199426788412086472a03ac5d30e0600440bb804d00ce161c13b807d0c320b4c21c8075215501f65828c170472461203ac1d90c15004602683ab00221e22026ca2700ce16b42c2828104f6492c1448075177a161c03e87ad009a0b2c055407da76e253c56f40758d7616b45974067874a004451385e50211006653582948023174c001c003177a00442df800322c2020c5828af516c244ac23685ad163243ec8c2810b00322f2c85882e110ba0d64166401180062ef4033801100061c0c301800922c2249c03a806119422ddc01b83b702560a7c5e58afe80eb01740338b190c06458400189270c0e18143718083179603540f48103150204b400c821680cf000c58c80750dc618143019161124e01f4050846d010619fc5e583ab00cd028630386050dc632845d88123239e04a457482d080fb01d4001860322c2249c30386e3002201845d883b7239e2a6c02e8805049e0e5407b81b680eb000c5de406b8e0616ac0ca4067a0f607a200bc33309a10046001870320fa1d4c30e860322c2357421e85e30022437469d808280071c0c30c8003002e019c0bc84831aba004c0308b77024a2d541a282df04ad004e38181791aba120c30c808301c20354081801304fa07e467f831080274ec486e91ab0026081a033c017000601160bc847f0872002430c87030d6e357411586b52236242c149804500c2020c1d581e901be04b406d404599422ddc01b81570359005e041912b0b5a005c140827d1aa2000c2df91611796002430c8703090611fc6ae92fb03f21aac18884fb01c6199406a833f00ea472c1ca8121008a094c0038f2919be019a00bc0030b7e45845e5912b0b5a138c30c845f0e061a4c047860d090611fc35b8d5d25f60de413b83ab05a6005c19b81272412337c1ea8d6b15da468437d83af1e5e2b6a00bcb5f09f5000e30c8003002e44ac2d580830b161c0c21c847f014e02846ae911b25f6196c16c80ac802f020c00b806b07d61aa400d406b8006288430c800304ee0a4c5e5801701aa33dc58c80090e0610e423f80a71aba446c1f3806b0921005e00193b1001218642c5870300b60f5c00b806119422ddc3da91d900fa160c0b685bb03de0ddc2a882b32496055c13d804f0d5201e4077407d887234345bb8b1922c2446c8e7850e802f000c1eb805b0c321c0c30986930b7e18345b0918521f645840f092ff166a0644085824f044610e485586b703d6076408f4003a762000c02d83d7017e16fc57a918503c2005c03e40bf80060f5c02d93b100c2328403e808280074ec42c587030036000c6d190dd0b5a0eac009912b03ba037c268400380061c0c041827d02a602fc35a415382a6006c06a86190622199424184e682a7035430c801b0006020c13e80c106220c9c3328bcb0e061aac1c38d5106f20cdc22f848308fe14d41f382d907f2048c97685b525fe0afc17a8d6a80070fac354801b07d61aa438186192762162c00185bd0b7616ac895819902be4edc186851d100a0e548b681ed0111054600e9106829f13340c3414b831e2f7209ec6930365047e19b830b04a24c04181840b1cfd04263cb8892820f4c9486240cb929a26ba05cc0cb122a4dcc5078107141221bc08489e30172285c33c80b31aa60e2c4db40b9819602e2084c0cb122a03c40414107819624540a581070a6e0542083c0cb122a4dcc5078009142e041c4f18083134623844eb8ba10165041e1bc80cb122a4dcc507852910de07141cf89d7136e19ec32281092399032e43781bd0166047c4eb80cb141e14ac3ff87bd21722b5c4db40cb8166032c4f1813d0166032c4f18159023e4dd40838a030caa13a443781bd0466190c4db411f820e280c059865509d221bc0de89b70c86047c06589e307120d1c119411f816626dc32180ed020e280c274886f037a283c37c852b0ffe24e40b487bf0f7a278c19e87a90fb2272425f8c29090e122450b8a0919f61a8c3638419084a11144fd4107820e032c4f180b3023e04f61a389b6823f21bc0de81070196278c08f8a170a5e) (ReplayFast.packedGroup 6 0x40bc98e8cd108124ce480840058b42001421b803d0b860094041824f0c2600a407387d50fae1e0c3a3859100d61d0c01a406b820e370a01acf532672048c040805b15d2126c7a88d0b053100a6041824f1e96407c98e84d70812383c99c900a800b00f42e180050106093c7aa902d263a135c2048e152672403a002c035000a02ac0d24005800a00a428d802502f2019c35d8d8f00d500d60bc80350052170c002851b004a019c35d806b804a042a01ac51b004a02ac35d801d000a173c11f4005809200d4002806b00de048c11284b71c3101be024800500d6146c25b84ad1352049406f406b815601a42c94035809200d425c8e82806b01240348593015600d2034c123024a08544a340499b1e00a6041804b05020096025802502f200a47aa8035896e3d62014c039004a00a481984b700dd00a60248035010609dc012824f0c2601a4014806b1bb208945a881791f3901ae30985df0ea212dc04e40299c2a00a47cc40698092020c13b80250c2601a47cc81d70fae1d1c306857b1f0101a60348179024a0692034cb77097212b48578ee2809300940258f55096e04ca014c5df0ea10096041806904ee00a403585a9004a089410f873d0e8241b47c984370b52020c1278613263a012499a8d3701150096014803500d2060c041827700d60094025824f0c26385c6d78dd9007a177c0bc84e5252e1c32034c039005301ac012804b01063a0c014806902f203e421e80c124860d7442e8139024e4c94009402980963d5c035808304ee10dc78685df0106093c309843d04f2370c7a58029014901ae0128083049e184c005827904ee01ac7ab8e831e1a049421b807b1e961a2c1c687de80d7020c005818304ee009421b806b1dce01bc09181251fb201ec18080ee80d7002c04185a9006e093c30980490fae1d1c2bd80710c1a410c74a402581060094005827904ee01ac21b84bd00de020c12784bd0b52002c30980490fae1d1c2bd860d02f23e12035c4bd026500960728083049e184c035827904ee009421b80771eae3d2c7868f0b014b1f7c0578283071a2d841f14077897a01dc04ece19012702ac04b40778b52020c1278613043e1d047c9804900df05e481b406b82f2012c01c870080cf04240684049a13e075c7cb403980720124033806b00de13fc03b406f8072002c025806901c501ae03380390016012c034806b097a06745b080e080d7019c03580390c260124059806f00ef12f4773406f8b522f143a08f930c7a17ca033c1790072002c02480231c32019c0b78415163240c4254809d205500e60058069009200e40bc8e1900ce05bc20a8b61092a40c2033d0371c32089427f403980de2c64001806b0c72002c025803900ce18c49b684da807318e401c806f1632012c1838077082a024c0938bd88127035c0258d2b010501de005804b0e1a37ec93d835d01f101be01c806b0016012c034931d228a0bd433190fb063e08946f040398016012c01c806b0b264c7201cc069001601845b086390096184c0248fcd266a2c6499f826f00ce089c059802d8c7a07aa005c04b00d205e4345813b0016004c58c806f00ee04940918039023a4ce414f849f014a024c0168e0b1099024e30981f10e823e4c25880930be640ba052d0310812404a049c4b10c7a02247bf821b016501de0378b1916ee012c00581790c26024c03b8e8300463b9c27284a7138a177477082cf1db901de3808613097a01dc81b409382f2012c51580f927622ddc650804b00d208dc1244077897a12e427284a9206a177481582cf204501be9d88ca1009601a4127824904b101ae025908480d3012c516806900d6020c582828104fa01842208289040a05dc0bd406b80d232849d88b050ea6016c60b87090042477c0664069820a01a42208607145a1d4c381802b01f2024c331808304760a2405a4069a21202cc19b8607145a004c0158bbd06f201a44f0886d1426070c1df87750fca1b3a034c37901660cdc27b92e5182223944f340678016184c70b8dc31c32139425e85dd094e12dc6d78e0f1c22178470a404ba2aa05e4879801318da05bc25e819c809301a40258d9f0c72174c0338e3d096212f45c18e651c5a049c72a8061009201aa025c06f1caa048c025406f80de399433480671c7a0c041ea406f824a012a024c40b009101ae4088e5c80cf019c034c1791cd1019e879804b897a38b2018c5d308fe00c2021c01d01d100ee00e8318802701a402e80690106224c01d8013002f2c6400d91ab0b5a09cc07d401380d2224c01d8017002601ac0968127026e181c041858b069e476c0228043028a012c03b404581064dcc01383a30dfe092a009c083160a019c022801280d700ec00b8127026e01a444986070506020c309806d02f24ec41a7826d003608141da88d504ee0d448ab90cd22560c7c2ce80bf137a29040b384310bbe08d43ef906d16b61cf410f4017802e01a400d803a802f04dc01d801722ce06d200bc89300d204dc01d86070106162c06587030f2e01ac9d8804d20ba433437f89d3116209dc00b83530b3a0bf43bf806f0149032e034889300760d3c0418205076a09dc3b790cd1a0e0c7c05f80cb0c96043c290854109ce40fa09bc03b00d2224c082c12f00f500ee034803b020a06a40304105912601a402d80830076433411d905d04da05e40d8806116ee))) (q (q (ReplayFast.packedGroup 6 0x24d41cb802080cb00d400480770d164504088807100ca003442e80cb069236f404b83071bed0196032801280e301dc00d8035801201dc4d190db006a27d444c403591fe268c03b808307b203c48ca8337069a21cc457863f006a226c424888d03820e5c2968657015a452430a9008806b268c03b8083115e465443983d9066e03c447f8009014a24da004c077010602cc42d80351342002402e80b908e622bc1ec80f1232a0cdc48292d910e500260048bab132e216c01a89a10166004c27b91f10f8e1de44cf89908013265c01a89a110b602cc00480b5002611bc0798990806b216c03b90db13461c240098071006901de03b80ee80f313dc009407786f2020c03b808100f2123400483a3013a0a8415181f51176233431f831b0cf60d2445a80af19ee138c04d83b91d522f42057c077013a02040418079091a069c03b809d054202040418079091a0a8c4668655001207d41d188bb069219ec31f837926e6031405482010a3600ec1c7409d810601e40048081091a01dc1bc8ceb0066027415c811103ea0d24472409d8102020c03c848d074633ac01980091122227c4478ba1113901e6040803900ee027415182b9010201e402e893480f301dc04e82a30572020403c805d154901e6040805d00ee0d2404e82a3057202040fa863f0de201e43cd80331402030454e8013028e019423283ed09aa031a03cc0770102027415c81f506920314057814680430a8c15c8079151a00840a380c506921e6c0198a0103a2002c05b897a80430a8c15c8079151a18fc1a487690042138c3f583b880f30d2432b807900421fac59040218f8602fc2718b9d0196287c010800b239e00cc60b845f232d02fe1a4879b011213e401940798c7e0d240a380bf0fc21f8c3b2876123d6470c10c82c50626032c072817900f102fe0a386f10c7e0d24063409d810201dc041809d0186227406480bf073a22741a4889f0c7e22440df86f113961dd43f287770f86227444f86f1018e051c06082c9113102fe44f80bf0769032601c8080818701dc04182a1018603241ce83a5119d032e8aa828c8193020402e80390769030e03b82a10102030c02e88cc8187027406186f10c7e01dc1a482a1078a020402e81a70caa031c3f587e10f5e1e74062879b0066280438488c3002617fc0cd80c908be19e48c08531118d031e8f380c589de004a061c077013a020402e8349015f02bc060c9d115690276040807710920a8402e80a0810301dc04189a307520eac1ce88730102027442482a510a9027647f863f134602fc15288bd063622dc1a688bd07c2097c47c809d11dd02fe31f888f063622341a683e104be226444b809d89da10ba040c8ff0de20af41518937037a0e0454b40778106020404e89a301720ea403b409d810202cc041805d016a00241d193731756027401980bf1742218a05fc05d010202d40048bab01060e8c04e867b01664dcc01983791aa502d6482890d054e2112040c08100ba02040ac80ed016a28045808bab027a074405bc015068502d607680b30c8602041bc80330df64b54279852b2242050409f89390f7e1ef404e886313be1ea485c84bf02ca121c0618155000902be01980a594de004a04ec9cd132a0a9c430408b891e21a2040c08313460eac1ce82ed10e60d34059863f138602e44d183e104be2ebc5b48963085d01de48282ab108901ce4d589bb120e058c4da407188be11943a9907d1335001e00380c5175208940954057935626d44dd8ba1135900fe092812700c2007409080150b7e410c07a80d302fa084c05d820d00ae00fa037c95109760dd457e406b8386214a034c3a901fd019e2c581128097162c4ac40498b16144a00fc58b003d00a6020817c801b00340148b1901060a0421c8e01096e32ac7024029805236fc006d0f302f2003425e8e04808f18d42f04029808e379c0558e05097a00a40064047808e05e4702404784460c0492b84b1096e129c25e82b11bfe38046fe8059001900e60018012806b120c002402d84ba062a014c4b1024e37fa012cc8b0909008e01181c9003a01b45bb802d004a00a416d402582920f040124029803a0724081813516ee00a400582450c1a13ec0bf8b5e805b00a40368023001600b402e83950152423c27d81008053008c0e4801d001600a402e9163072900b613482c2805300740e4802300da05c40128b7716320b82012c62718c20b0a011c01d02f2182c29b8179003a2ddc4208b19092d002e011848316ee2a6c09281790015008e2418a9b0e1204641f0839508ba1872005c0c713fe02da002c0230016363c002802502f200a2002c0250046002c0bc800503ca052c306812f008e32da012c023000a012c0344023809205e400280250106165c60b85930cc6008c2df8211063e0e64039885c80471d7c013400582f2020c1278035263a000c01c8005004a052c66a8067025e008c25e8bd303aa05ba011c083000a093c01a802503ca02cc48986131dce00b4011406787b602a408b403582f2001402480298e023a0a002c025010600140258280800b00a400281790276020c09285c3049e00d43ea87d70f061d1c2c88f591b86431425383e303aa3d4201ac0250106093c30980e70be6019c21b8bac8053020c002812502f2170c1278f57206e4c7499a84a703aa40a2002c03d0b86020c12780051eae) (ReplayFast.packedGroup 5 0x20c0048013050209f411d8003076900360068000803f2f54004400d8c1a00dc5bb800917aa174a000cdf500a2000425b8df28003012c00085a101b200bc6ce80971bee12c400f80891bd6177401280291c12377400681db0c4209c402a869b0e7e3afc22183ef029e37a2012c02f003e37ac04b8df7096202240168ded1b3a36f4027844b00c2110c012402d88be00b2017c439005b00042d3843d003f10cc016808d1b3a00bc0008ded006a010400f804b21da03644c381f703be110c6f4840708f1007e020802d012619d406c801e806b00046de847100a218e42588675011201640238de9006a30ca00fc08d003d01566ce827100ca015200fc01f150e04340484065a1e6000202acdbd079e013c50f40018002024c03a402d805a01460498df6805b36746eb84b71be612f4000802d1b7a01441418008805b18e433a8029061e3774016800c809f07940274051a1d61f9c83687cf0c8a29ca027c00901060a0413e8289012605dc6fb84bd000205ac03e404b812619d2022c1c926e62252008c5ab002100ee00e8094806b25740cb4031803a012a00bc5d3001700cc018801b02e6007402e81c90106002c03480170d7a011414483ca806700c400d8173039204bc8aa83c700a2020c1e58085006601ec05e40338062006c0b983c7017601da018c031003a4b1c04140318062017407580a901aa00740e481a100762c644918c2d0b5a055a018c01d039205240c483a3010500865ac807f0c7e23a200acce301ba01ac0e6400f85f222fc00a800f03c500262e9800900ee006a005c00900ee006c03b808313464a040e5800b1b1e43cc0c2827e8017020c03b82d68013002400582a3055602e4065800900160a8c15580b9007201dc04183db054e09ec3a18021135a2c648a7865105f2412c1b480db06ce013c018803f0c3618641338060806301dc004800b05460aac05c83db016619843b480c50115008603b808304f61d0c9d8824c801701dc1ec800b016601dc4d1886300722eac0bc8e4710b9002e00482a100421bdc0058039119d002e01086f700ee020c005802300cd002e00482a100422334378800b006601e4010800905422334378800b0066028451e87bb0eae00c40448349114900c601080090542015401086f700120a8403b808300c2033c0af81fb0b5a09ec11680b10062230a005c0210dee002415088cd001642dc0e881a7018a07f445a938f0286120c01f402180ee0f62004c077001200d4010889d00e20f6c448834b11160f6c44880cb0072227c1c58abd1e4e1a2c10c8f70804300d403b91410222002403282b9006a01dc42e801b0196287c01c802303ea)) (q (ReplayFast.packedGroup 4 0xb423f80090106004c9d1808704ee08bc0c98d0709ce12e408f4007800e0064017801d0076120c23f8439086a00f430c8039011e0024009802500524e8c13b90af05a6082c0ff80d90092139c12a811e805f001c0938019000e020c271861b0c32117c0558d8f066e00e4241847f0152017400a80090026009401493a306f2021c13b82d30416301466f8d6b14be0f5402f8aec803300b400380390b2e017400b801901aa001a016c01b000d00a60048fdd0105009e8e38008804b009c0044019877609dc1da80a7029a364c00440078072192c004860711aa020c00380a30061001e04180090c0e003c00c8006801f043c004400781060174004805b00c2138c003860711aa01b401c8613004a15040538439000a03f401f8a6b22b62b5413b800f00de04a440c4025800e0094111822910350096004805b000e00e4059823f004a00fc23f80132746136c5b74025810601740048607007229ac1718ad500ad001e00486070106001c00cc2750b860062003c2470012016c03085bf000e00fc01e812106ae41845ab847f18d60e140a940078106002402d806102ee138c02e86070072023c535813122b62b540e882770132001c17c8abd00e5003e007904a804700cc011400d8016003404f8042801b002c0a84001800200342e9802300ba) (q (ReplayFast.packedGroup 3 0x112001c0010032001c8aa802316ee014c02e80030e060eec1da8005031a41346954005800e03da001c01900022ddc02e800722aa008c28b8115007203da000c00300c2020c02e8b7722aa000c0038001072a040c402912708ba1b4c1354001a2aa018c00080038026001400c800300ba005c1dd400580ba004c06a80170206006400183b5191e006c01380050032003c00b8015066e0de4003825b11d22d6403f80210dfa0f4c3ba87730fca1f6408d82b521e9006e00180070c3607bc8d582050011006600c80070055006600d83d6801b008c0064007800e00dc3068b77003d001e00c8483000e00bc00c861b011e) (ReplayFast.packedGroup 1 0x174c00180010b7e46ac055800b00ba035419380190012181c0028551009a03aa001c05d00120064001800700020f5c89580050022020a003c00d0302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28886 : (runProg 6 (evenMask 217) (s28886,get4 s28886 0) p28886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h42 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R Z7725 u118 118),(R u1 Z3 1)⟩,⟨Z926,(R Z5299 u84 84),Z926,Z926⟩,⟨(R Z1814 u100 100),Z6058,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z6835,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4791 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5423 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2064,Z6200,Z2064,Z2064⟩,⟨(R u63 Z3140 63),Z7045,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4902 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1303,(R (R Z5582 u90 90) u124 124),Z1303,Z1303⟩,⟨Z2318,Z6474,Z2318,Z2318⟩,⟨(R u63 Z3274 63),Z7183,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z716,(R (R Z5198 u84 84) u100 100),Z716,Z716⟩,⟨Z1506,Z5832,Z1506,Z1506⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6684 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3635,Z7379,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z4254,(R Z7801 u118 118),Z35⟩,⟨(R u24 Z976 24),Z5316,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6095 u118 118),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2921 49),(R Z6876 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4813 u72 72) u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1187 24),Z5460,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 (R u34 Z2141 34) 42),Z6232,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨Z3200,(R Z7080 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z604 76),Z5077,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1370,Z5662,Z1370,Z1370⟩,⟨Z2352,Z6532,Z2352,Z2352⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z5218 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1530,(R Z5869 u124 124),Z1530,Z1530⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6726,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3691,Z7567,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4710,(R Z7851 u118 118),(R u65 Z69 65)⟩,⟨Z1057,Z5341,Z1057,Z1057⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6124,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨Z2980,(R Z6915 u118 118),Z2980,Z2980⟩⟩,⟨⟨Z366,(R (R Z4849 u72 72) u100 100),Z366,Z366⟩,⟨(R u24 Z1204 24),Z5507,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2191,Z6318,Z2191,Z2191⟩,⟨(R u63 Z3233 63),Z7114,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5105 u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1401,Z5731,Z1401,Z1401⟩,⟨(R Z2397 u106 106),Z6615,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3491,Z7247,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5237 u84 84) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5967,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6755,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3761,(R Z7632 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4772 u72 72) u84 84),Z139,Z139⟩,⟨(R u24 Z1087 24),(R Z5378 u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2035,Z6156,Z2035,Z2035⟩,⟨(R u127 Z3061 127),(R Z7007 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4878 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),(R (R Z5540 u90 90) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z6423,Z2241,Z2241⟩,⟨(R u127 Z3256 127),Z7152,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z5152 u100 100),Z694,Z694⟩,⟨Z1480,(R (R Z5777 u100 100) u124 124),Z1480,Z1480⟩,⟨Z2491,Z6655,Z2491,Z2491⟩,⟨Z3564,Z7282,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1657 u88 88),(R Z6023 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),Z6811,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3858,Z7678,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R Z7732 u118 118),(R u1 Z9 1)⟩,⟨Z941,(R Z5304 u84 84),Z941,Z941⟩,⟨(R u34 Z1820 34),Z6071,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u127 Z2846 127),Z6851,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4798 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5429 u90 90) u124 124),Z1167,Z1167⟩,⟨(R u42 Z2084 42),Z6212,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3154 127),Z7049,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5060 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1307,(R Z5598 u100 100),Z1307,Z1307⟩,⟨Z2330,Z6492,Z2330,Z2330⟩,⟨(R u127 Z3298 127),Z7191,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z720,(R Z5204 u84 84),Z720,Z720⟩,⟨Z1512,Z5853,Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6694 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3644,Z7391,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4326,(R Z7821 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z987 24),Z5323,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1901 102),Z6102,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2946 113),Z6889,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4818 u72 72) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1191 24),(R Z5469 u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 (R u34 Z2145 34) 42),Z6267,(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨Z3210,Z7098,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z608 76),Z5083,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1381,Z5681,Z1381,Z1381⟩,⟨(R u42 Z2360 42),Z6583,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3380,Z7229,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5222 u84 84) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1540,Z5895,Z1540,Z1540⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6736,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3710,Z7577,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4753 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,Z5352,Z1072,Z1072⟩,⟨Z2004,Z6135,Z2004,Z2004⟩,⟨(R (R Z3013 u90 90) u124 124),Z6939,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z406,(R Z4855 u72 72),Z406,Z406⟩,⟨Z1241,(R Z5517 u90 90),Z1241,Z1241⟩,⟨Z2212,Z6336,Z2212,Z2212⟩,⟨(R u63 Z3239 63),Z7120,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5114 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1409,Z5746,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6626,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5244 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5988,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6762 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3765,(R Z7641 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4778 u72 72) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1091 24),Z5393,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2039,Z6167,Z2039,Z2039⟩,⟨Z3087,Z7021,Z3087,Z3087⟩⟩,⟨⟨(R u42 Z466 42),(R Z4882 u72 72),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1291,(R (R Z5546 u90 90) u100 100),Z1291,Z1291⟩,⟨(R u42 Z2245 42),Z6432,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3260 127),Z7157,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,Z5166,Z702,Z702⟩,⟨Z1491,(R Z5783 u100 100),Z1491,Z1491⟩,⟨Z2498,Z6660,Z2498,Z2498⟩,⟨Z3591,Z7289,Z3591,Z3591⟩⟩,⟨⟨Z885,(R (R Z5269 u84 84) u100 100),Z885,Z885⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6030,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2744 113),Z6820,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3862,Z7698,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u72 72),(R Z7780 u118 118),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R (R Z5308 u84 84) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u34 Z1829 34),Z6080,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u127 Z2852 127),Z6863,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,(R Z4802 u72 72),Z249,Z249⟩,⟨(R Z1176 u88 88),Z5440,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z6218,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,Z7056,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z593 76),(R Z5067 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1313,(R Z5613 u100 100),Z1313,Z1313⟩,⟨Z2342,Z6510,Z2342,Z2342⟩,⟨Z3318,Z7198,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5208 u84 84) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1516,Z5857,Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6699,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3663,Z7426,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4369 u90 90),Z7826,(R u1 Z43 1)⟩,⟨Z1031,(R Z5327 u90 90),Z1031,Z1031⟩,⟨Z1923,Z6107,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),Z5495,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 (R u34 Z2150 34) 42),Z6276,(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z3219,(R Z7105 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u76 Z612 76),Z5087,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1390,(R Z5709 u100 100),Z1390,Z1390⟩,⟨(R u102 Z2376 102),(R Z6595 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3418,Z7237,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5227 u84 84) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1547 u90 90),Z5935,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,Z6742,Z2594,Z2594⟩,⟨Z3733,Z7600,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4758 u72 72) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1077 24),Z5368,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2015,Z6146,Z2015,Z2015⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6970,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4860 u72 72) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1259,(R Z5526 u90 90),Z1259,Z1259⟩,⟨Z2219,Z6348,Z2219,Z2219⟩,⟨(R u127 Z3248 127),Z7124,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5134,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R Z5752 u124 124),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6632,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3514,Z7272,Z3514,Z3514⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5250 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u24 Z1617 24),Z6003,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124),Z6772,(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u100 100) 116) u124 124)⟩,⟨Z3811,(R Z7658 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z4782 u72 72) u84 84) u124 124),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1096,Z5408,Z1096,Z1096⟩,⟨Z2049,Z6174,Z2049,Z2049⟩,⟨(R Z3095 u52 52),Z7030,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4892 u72 72) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1295,(R Z5561 u90 90),Z1295,Z1295⟩,⟨(R u42 Z2253 42),Z6446,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3265 63),Z7163,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z5186,Z706,Z706⟩,⟨Z1495,Z5823,Z1495,Z1495⟩,⟨Z2504,Z6670,Z2504,Z2504⟩,⟨Z3613,Z7332,Z3613,Z3613⟩⟩,⟨⟨Z889,(R (R (R Z5275 u84 84) u100 100) u124 124),Z889,Z889⟩,⟨(R Z1786 u33 33),Z6035,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2776 u38 38),Z6824,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3868,Z7713,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4197 u84 84) u90 90),(R Z7789 u118 118),(R u65 Z25 65)⟩,⟨(R u24 Z971 24),(R (R Z5312 u84 84) u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u116 Z2891 116),Z6868,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4809 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1183 24),Z5453,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R Z6227 u118 118),Z2135,Z2135⟩,⟨Z3194,Z7067,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z600 76),(R Z5072 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1355,Z5655,Z1355,Z1355⟩,⟨Z2347,Z6516,Z2347,Z2347⟩,⟨Z3328,Z7216,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5212 u84 84) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,(R Z5864 u124 124),Z1520,Z1520⟩,⟨(R u113 Z2538 113),(R Z6712 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3683,Z7470,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4406 u90 90),Z7833,(R u65 Z63 65)⟩,⟨Z1048,(R Z5335 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1965 102),Z6118,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2965,Z6906,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4836 u72 72) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),Z5503,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 (R u34 Z2154 34) 42),Z6298,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨(R Z3227 u118 118),Z7110,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z616 76),Z5101,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1395,(R (R Z5715 u100 100) u124 124),Z1395,Z1395⟩,⟨Z2384,Z6607,Z2384,Z2384⟩,⟨Z3460,Z7242,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5233 u84 84) u90 90) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1551 u90 90),Z5960,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6749,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3756,Z7617,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4768 u72 72) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z5372,Z1082,Z1082⟩,⟨Z2027,Z6151,Z2027,Z2027⟩,⟨(R u63 Z3036 63),(R Z6980 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4865 u72 72) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,(R (R Z5532 u90 90) u100 100),Z1277,Z1277⟩,⟨Z2236,Z6408,Z2236,Z2236⟩,⟨(R u127 Z3252 127),Z7140,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z5140,Z671,Z671⟩,⟨Z1470,(R (R Z5766 u100 100) u124 124),Z1470,Z1470⟩,⟨Z2476,Z6640,Z2476,Z2476⟩,⟨Z3547,Z7277,Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5256 u84 84) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1653 u88 88),Z6012,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2701 49),Z6786,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3823,(R Z7671 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4786 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1119,(R Z5418 u90 90),Z1119,Z1119⟩,⟨(R Z2053 u38 38),Z6188,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z3127 63),Z7040,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4898 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1299,(R Z5573 u90 90),Z1299,Z1299⟩,⟨(R u76 Z2275 76),Z6458,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3269 63),Z7173,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,(R (R Z5194 u84 84) u90 90),Z711,Z711⟩,⟨Z1500,Z5827,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6675,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3619,(R Z7351 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R Z915 u90 90),(R Z5288 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1808,Z6051,Z1808,Z1808⟩,⟨Z2806,Z6830,Z2806,Z2806⟩,⟨Z3876,Z7718,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7726,(R u1 Z4 1)⟩,⟨Z935,(R Z5300 u84 84),Z935,Z935⟩,⟨(R Z1815 u100 100),Z6059,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6837 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4795 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5425 u90 90),Z1129,Z1129⟩,⟨(R u102 Z2070 102),Z6202,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z3151 127),Z7046,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5057 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1304,(R Z5583 u90 90),Z1304,Z1304⟩,⟨Z2326,Z6476,Z2326,Z2326⟩,⟨(R u127 Z3292 127),(R Z7186 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R Z5200 u84 84),Z717,Z717⟩,⟨Z1507,(R Z5833 u124 124),Z1507,Z1507⟩,⟨(R u113 Z2525 113),Z6686,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3639,(R Z7381 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4314 u90 90),Z7802,(R u1 Z36 1)⟩,⟨(R u24 Z981 24),(R Z5317 u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1897 u33 33),Z6098,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2932 49),Z6877,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z290,(R (R Z4814 u72 72) u90 90),Z290,Z290⟩,⟨(R u24 Z1188 24),Z5461,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2142 42),Z6242,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3201,Z7081,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z605 76),(R Z5078 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1371,(R Z5668 u100 100),Z1371,Z1371⟩,⟨(R u42 Z2354 42),Z6575,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3375,(R Z7225 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),(R Z5219 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1534,Z5870,Z1534,Z1534⟩,⟨(R u49 Z2548 49),(R Z6729 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3697,Z7571,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4718,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1058,(R Z5342 u100 100),Z1058,Z1058⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u42 Z2981 42),Z6916,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4851 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R Z5509 u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2203,Z6323,Z2203,Z2203⟩,⟨(R u63 Z3235 63),(R Z7116 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5109 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1403,Z5739,Z1403,Z1403⟩,⟨Z2401,(R Z6622 u118 118),Z2401,Z2401⟩,⟨Z3493,Z7258,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z766 15),(R Z5239 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6757,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3762,Z7634,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4773 u72 72) u84 84),Z141,Z141⟩,⟨(R u24 Z1088 24),(R Z5379 u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2036,(R Z6162 u118 118),Z2036,Z2036⟩,⟨(R u127 Z3062 127),Z7016,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4879 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1287,(R Z5541 u90 90),Z1287,Z1287⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R u127 Z3257 127),Z7153,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z5153 u100 100),Z695,Z695⟩,⟨Z1481,(R Z5779 u100 100),Z1481,Z1481⟩,⟨Z2492,Z6656,Z2492,Z2492⟩,⟨Z3566,(R Z7285 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6813,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3859,(R Z7680 u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3982 u72 72) u84 84),Z7769,(R u1 Z12 1)⟩,⟨Z960,(R (R Z5305 u84 84) u124 124),Z960,Z960⟩,⟨(R u34 Z1822 34),Z6075,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2847 127),(R Z6854 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4799 u72 72) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R Z5430 u90 90),Z1168,Z1168⟩,⟨(R Z2109 u33 33),Z6214,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3162 127),(R Z7051 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5061 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1308,Z5604,Z1308,Z1308⟩,⟨Z2338,Z6500,Z2338,Z2338⟩,⟨(R u127 Z3299 127),Z7194,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z721,(R Z5205 u84 84),Z721,Z721⟩,⟨Z1513,Z5854,Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z6695 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3645,Z7411,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4358,Z7822,(R u1 Z40 1)⟩,⟨(R Z994 u52 52),Z5324,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u102 Z1905 102),Z6103,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),Z6890,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4820 u72 72) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1192 24),(R (R Z5471 u100 100) u124 124),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2146 42),Z6270,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3213,Z7100,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z609 76),Z5084,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1382,Z5698,Z1382,Z1382⟩,⟨(R u42 Z2361 42),Z6584,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3395,Z7231,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5223 u84 84) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1541,Z5903,Z1541,Z1541⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6737,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4754 u72 72) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1074,Z5359,Z1074,Z1074⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6944 u118 118),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4856 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1242,(R Z5520 u90 90),Z1242,Z1242⟩,⟨Z2214,(R Z6342 u118 118),Z2214,Z2214⟩,⟨(R u63 Z3242 63),Z7121,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5117 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1412,(R Z5748 u124 124),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6627,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5245 u84 84) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5995,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6763,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3767,Z7642,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4779 u72 72) u84 84),Z164,Z164⟩,⟨(R u24 Z1092 24),Z5403,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2040,Z6168,Z2040,Z2040⟩,⟨(R Z3092 u52 52),Z7022,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z476,(R Z4889 u72 72),Z476,Z476⟩,⟨Z1292,(R (R Z5547 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨(R u127 Z3261 127),Z7158,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,Z5167,Z703,Z703⟩,⟨Z1492,(R (R Z5784 u100 100) u124 124),Z1492,Z1492⟩,⟨Z2501,(R Z6666 u118 118),Z2501,Z2501⟩,⟨Z3595,(R Z7292 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z886,(R (R Z5271 u84 84) u100 100),Z886,Z886⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6821,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3863,Z7700,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,Z7781,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5309 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u34 Z1831 34),Z6082,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2859,Z6864,Z2859,Z2859⟩⟩,⟨⟨Z261,(R (R Z4803 u72 72) u100 100),Z261,Z261⟩,⟨(R Z1177 u88 88),Z5442,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),Z6219,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,Z7057,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z594 76),(R Z5069 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1314,(R (R Z5615 u100 100) u124 124),Z1314,Z1314⟩,⟨Z2343,Z6512,Z2343,Z2343⟩,⟨Z3320,(R Z7200 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z5209 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1517,(R Z5858 u124 124),Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z6700,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3665,Z7429,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4381 u90 90) u100 100),(R Z7828 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1032,(R Z5328 u90 90),Z1032,Z1032⟩,⟨(R u102 Z1952 102),Z6108,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2956 113),Z6902,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4825 u72 72) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),(R Z5497 u124 124),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 (R u34 Z2151 34) 42),Z6290,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z3222,Z7106,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z613 76),(R Z5088 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1392,(R Z5711 u100 100),Z1392,Z1392⟩,⟨Z2377,Z6599,Z2377,Z2377⟩,⟨Z3424,Z7239,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5229 u84 84) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1548 u90 90),(R Z5947 u118 118),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2607 49),Z6743,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3737,Z7604,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4764 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1078 24),Z5369,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2016,Z6147,Z2016,Z2016⟩,⟨Z3018,Z6973,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4862 u72 72) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1260,(R Z5528 u90 90),Z1260,Z1260⟩,⟨Z2223,Z6402,Z2223,Z2223⟩,⟨(R u127 Z3249 127),(R Z7126 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5136 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R Z5763 u100 100),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6634,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,Z7273,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z794 79),(R Z5252 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1629,Z6007,Z1629,Z1629⟩,⟨(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124),Z6774,(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u124 124)⟩,⟨Z3813,Z7659,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4783 u72 72) u84 84),Z194,Z194⟩,⟨Z1107,Z5411,Z1107,Z1107⟩,⟨Z2050,Z6182,Z2050,Z2050⟩,⟨(R Z3096 u52 52),(R Z7036 u118 118),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4894 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1296,(R Z5562 u90 90),Z1296,Z1296⟩,⟨(R u42 Z2254 42),Z6448,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3266 63),Z7166,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z707,Z5189,Z707,Z707⟩,⟨Z1496,Z5824,Z1496,Z1496⟩,⟨Z2505,Z6671,Z2505,Z2505⟩,⟨Z3615,Z7336,Z3615,Z3615⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5276 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1787 u33 33),Z6036,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2777 u38 38),Z6825,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3873,Z7714,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4201 u84 84),Z7790,(R u65 Z28 65)⟩,⟨Z972,(R Z5313 u90 90),Z972,Z972⟩,⟨(R (R Z1892 u33 33) u38 38),Z6087,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u116 Z2902 116),Z6869,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4810 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1184 24),(R Z5454 u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 (R u34 Z2138 34) 42),(R Z6228 u118 118),(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨Z3195,Z7069,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z601 76),Z5073,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1364,Z5658,Z1364,Z1364⟩,⟨Z2348,Z6518,Z2348,Z2348⟩,⟨Z3352,Z7218,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),(R Z5214 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1525,Z5865,Z1525,Z1525⟩,⟨(R u113 Z2540 113),Z6714,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3684,(R Z7472 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4574 u100 100),Z7836,(R u65 Z64 65)⟩,⟨Z1051,(R Z5336 u90 90),Z1051,Z1051⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6120,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z2969,Z6908,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z346 79),(R Z4838 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),(R Z5504 u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2155 42),Z6300,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3228 u118 118),Z7111,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5102 u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1396,(R Z5716 u100 100),Z1396,Z1396⟩,⟨(R u102 Z2388 102),Z6610,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5234 u84 84) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1552 u90 90),Z5962,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6751,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3758,Z7622,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4769 u72 72) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,(R Z5374 u100 100),Z1083,Z1083⟩,⟨Z2028,Z6152,Z2028,Z2028⟩,⟨(R u63 Z3037 63),(R Z6990 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4866 u72 72) u100 100) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R Z5537 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R u127 Z3253 127),Z7144,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z5144,Z688,Z688⟩,⟨Z1471,(R Z5767 u100 100),Z1471,Z1471⟩,⟨Z2477,(R Z6647 u118 118),Z2477,Z2477⟩,⟨Z3551,Z7278,Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5258 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1654 u88 88),Z6015,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2705 49),(R Z6791 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3829,Z7672,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4787 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5419 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2056 u38 38),Z6190,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3128 63),Z7041,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4899 u72 72) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1300,(R Z5576 u90 90),Z1300,Z1300⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6467,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3270 63),Z7175,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z713,(R Z5195 u84 84),Z713,Z713⟩,⟨Z1501,Z5828,Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z6676,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3620,Z7352,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z5289 u84 84),Z917,Z917⟩,⟨Z1809,Z6052,Z1809,Z1809⟩,⟨(R u63 Z2820 63),Z6832,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3878,(R Z7721 u118 118),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R Z7728 u118 118),(R u1 Z6 1)⟩,⟨Z936,(R (R Z5301 u84 84) u124 124),Z936,Z936⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6838,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4796 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R Z5427 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6207,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z3152 127),Z7047,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5058 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1305,(R (R Z5584 u90 90) u124 124),Z1305,Z1305⟩,⟨Z2327,Z6479,Z2327,Z2327⟩,⟨(R u127 Z3293 127),Z7187,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,(R Z5202 u84 84),Z718,Z718⟩,⟨Z1510,Z5834,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6687,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3641,Z7382,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,Z7803,(R u1 Z37 1)⟩,⟨(R u24 Z982 24),Z5319,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1899 102),Z6099,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2940 113),Z6880,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4815 u72 72) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1189 24),(R Z5462 u124 124),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 Z2143 42),Z6246,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3203,Z7095,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z606 76),Z5080,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1375,(R (R Z5670 u100 100) u124 124),Z1375,Z1375⟩,⟨(R u42 Z2355 42),Z6579,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3376,Z7226,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5220 u84 84) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1535,(R Z5871 u124 124),Z1535,Z1535⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6731,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3699,Z7573,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4751 u72 72) u84 84),Z88,Z88⟩,⟨Z1070,Z5348,Z1070,Z1070⟩,⟨Z2001,Z6128,Z2001,Z2001⟩,⟨(R u42 Z2984 42),Z6920,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4853 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,(R Z5510 u90 90),Z1235,Z1235⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨(R u63 Z3237 63),Z7117,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5111 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1405,(R Z5741 u124 124),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3495,Z7260,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R Z5241 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6759,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3763,Z7636,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4774 u72 72) u84 84) u100 100),Z160,Z160⟩,⟨(R u24 Z1089 24),(R (R Z5380 u100 100) u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2037,(R Z6163 u118 118),Z2037,Z2037⟩,⟨(R u127 Z3063 127),Z7017,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4880 u72 72),Z459,Z459⟩,⟨Z1289,(R (R Z5543 u90 90) u100 100),Z1289,Z1289⟩,⟨(R u42 Z2243 42),Z6428,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3258 127),Z7154,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R (R Z5155 u100 100) u124 124),Z696,Z696⟩,⟨Z1482,(R (R Z5781 u100 100) u124 124),Z1482,Z1482⟩,⟨Z2493,Z6658,Z2493,Z2493⟩,⟨Z3572,Z7286,Z3572,Z3572⟩⟩,⟨⟨Z864,(R (R Z5266 u84 84) u124 124),Z864,Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6027,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3860,Z7681,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z3986 u72 72),Z7777,(R (R u1 Z18 1) u33 33)⟩,⟨Z961,(R Z5306 u84 84),Z961,Z961⟩,⟨Z1825,Z6078,Z1825,Z1825⟩,⟨(R u127 Z2849 127),Z6855,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4800 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,Z5432,Z1171,Z1171⟩,⟨Z2121,Z6215,Z2121,Z2121⟩,⟨(R u127 Z3164 127),Z7052,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5062 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1310,Z5605,Z1310,Z1310⟩,⟨Z2339,Z6502,Z2339,Z2339⟩,⟨(R u127 Z3300 127),Z7195,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z722,(R (R Z5206 u84 84) u124 124),Z722,Z722⟩,⟨Z1514,(R Z5855 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2530 113),(R Z6696 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3656,(R Z7421 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4362 u124 124),Z7823,(R u1 Z41 1)⟩,⟨Z1023,(R Z5325 u124 124),Z1023,Z1023⟩,⟨(R u102 Z1906 102),Z6104,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z6894,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R (R Z4822 u72 72) u90 90),Z300,Z300⟩,⟨(R u24 Z1193 24),(R Z5472 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u42 (R u34 Z2147 34) 42),Z6271,(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨Z3215,Z7101,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z610 76),Z5085,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1388,Z5704,Z1388,Z1388⟩,⟨Z2364,Z6587,Z2364,Z2364⟩,⟨Z3397,Z7233,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5224 u84 84) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1542,Z5907,Z1542,Z1542⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6739,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3721,(R Z7586 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4756 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,(R Z5363 u100 100),Z1075,Z1075⟩,⟨Z2007,Z6139,Z2007,Z2007⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6966,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4857 u72 72) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1256,(R Z5521 u90 90),Z1256,Z1256⟩,⟨Z2217,Z6346,Z2217,Z2217⟩,⟨(R u63 Z3244 63),Z7122,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5127,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1426 76),Z5749,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6628,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z788 79),(R Z5247 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6767,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3773,Z7653,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4780 u72 72) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1094,Z5404,Z1094,Z1094⟩,⟨Z2047,Z6170,Z2047,Z2047⟩,⟨(R Z3093 u52 52),Z7026,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4890 u72 72),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1293,(R (R (R Z5549 u90 90) u100 100) u124 124),Z1293,Z1293⟩,⟨Z2248,Z6435,Z2248,Z2248⟩,⟨(R u127 Z3263 127),Z7159,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,Z5168,Z704,Z704⟩,⟨Z1493,(R Z5785 u100 100),Z1493,Z1493⟩,⟨Z2502,(R Z6667 u118 118),Z2502,Z2502⟩,⟨Z3596,Z7295,Z3596,Z3596⟩⟩,⟨⟨Z887,(R (R Z5273 u84 84) u100 100),Z887,Z887⟩,⟨Z1770,Z6032,Z1770,Z1770⟩,⟨(R Z2774 u38 38),Z6822,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3864,(R Z7703 u118 118),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u84 84),Z7782,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5310 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u34 Z1833 34),Z6083,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u24 Z2875 24),Z6865,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4805 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),Z5450,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),Z6220,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3182,Z7061,Z3182,Z3182⟩⟩,⟨⟨(R u76 Z595 76),(R Z5070 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1341,Z5643,Z1341,Z1341⟩,⟨Z2344,Z6514,Z2344,Z2344⟩,⟨Z3322,Z7201,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z730 15),(R Z5210 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1518,Z5859,Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z6710 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3670,(R Z7442 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4397 u90 90),Z7829,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1045,(R Z5329 u90 90),Z1045,Z1045⟩,⟨(R u102 Z1954 102),Z6110,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2958 113),Z6904,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4827 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),Z5499,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2152 42),Z6291,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3224 u118 118),Z7107,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z614 76),Z5091,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1393,(R Z5713 u100 100),Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z6600,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3452,Z7240,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5231 u84 84) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1549 u90 90),Z5955,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2609 49),Z6747,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3739,Z7611,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4765 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1079 24),Z5370,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2024,Z6148,Z2024,Z2024⟩,⟨(R u63 Z3024 63),Z6975,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4863 u72 72) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,(R (R Z5530 u90 90) u124 124),Z1273,Z1273⟩,⟨Z2224,Z6404,Z2224,Z2224⟩,⟨(R u127 Z3250 127),Z7127,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1468,(R Z5764 u100 100),Z1468,Z1468⟩,⟨Z2454,Z6635,Z2454,Z2454⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1644,Z6008,Z1644,Z1644⟩,⟨(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124),Z6778,(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u124 124)⟩,⟨Z3816,Z7662,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4784 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R Z5413 u124 124),Z1108,Z1108⟩,⟨(R Z2051 u38 38),Z6184,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z3097 u52 52),Z7037,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4896 u72 72) u124 124),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1297,(R (R Z5564 u90 90) u124 124),Z1297,Z1297⟩,⟨(R u42 Z2256 42),Z6450,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3267 63),Z7169,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z5192 u124 124),Z708,Z708⟩,⟨Z1497,Z5825,Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3616,Z7338,Z3616,Z3616⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5286 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1789 u33 33),Z6042,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2778 u38 38),(R Z6827 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3874,(R Z7716 u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4245 u84 84) u124 124),Z7793,(R u65 Z31 65)⟩,⟨Z973,Z5314,Z973,Z973⟩,⟨(R (R Z1893 u33 33) u38 38),Z6088,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6873,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z281,(R (R Z4811 u72 72) u124 124),Z281,Z281⟩,⟨(R u24 Z1185 24),Z5456,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2139 42),Z6230,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3196,Z7070,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z602 76),(R Z5074 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1366,Z5659,Z1366,Z1366⟩,⟨(R u42 Z2349 42),(R Z6526 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3357,Z7219,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R Z5216 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1528,(R Z5866 u124 124),Z1528,Z1528⟩,⟨Z2541,Z6719,Z2541,Z2541⟩,⟨Z3686,Z7473,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4634,Z7839,(R u65 Z66 65)⟩,⟨Z1052,(R (R Z5338 u90 90) u124 124),Z1052,Z1052⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6121,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u42 Z2977 42),Z6910,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4846 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),Z5505,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u42 (R u34 Z2156 34) 42),Z6302,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨(R Z3229 u118 118),Z7112,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z618,(R Z5103 u90 90),Z618,Z618⟩,⟨Z1398,Z5726,Z1398,Z1398⟩,⟨(R u102 Z2389 102),Z6611,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R Z5235 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1553,Z5963,Z1553,Z1553⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6752,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3759,Z7626,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,(R Z5376 u100 100),Z1085,Z1085⟩,⟨Z2029,Z6154,Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z7002,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4867 u72 72) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),(R Z5538 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨(R u127 Z3254 127),Z7145,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z5146 u124 124),Z690,Z690⟩,⟨Z1478,(R Z5774 u100 100),Z1478,Z1478⟩,⟨Z2478,Z6651,Z2478,Z2478⟩,⟨Z3553,Z7279,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1655,Z6016,Z1655,Z1655⟩,⟨(R u49 Z2706 49),Z6806,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3830,Z7673,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4788 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5420 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u102 Z2058 102),Z6192,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3137 63),Z7042,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4900 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1301,(R Z5577 u90 90),Z1301,Z1301⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z7176,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,(R Z5196 u84 84),Z714,Z714⟩,⟨Z1503,(R Z5830 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6682 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3632,Z7365,Z3632,Z3632⟩⟩,⟨⟨Z922,(R (R Z5290 u84 84) u124 124),Z922,Z922⟩,⟨(R Z1812 u100 100),Z6054,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),Z6833,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3879,Z7722,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,Z7729,(R u1 Z8 1)⟩,⟨Z940,(R Z5303 u84 84),Z940,Z940⟩,⟨(R u34 Z1819 34),Z6070,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u127 Z2841 127),Z6849,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4797 u72 72) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R Z5428 u90 90),Z1155,Z1155⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R u127 Z3153 127),Z7048,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5059 u84 84) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1306,(R (R Z5586 u90 90) u124 124),Z1306,Z1306⟩,⟨Z2328,Z6490,Z2328,Z2328⟩,⟨(R u127 Z3294 127),Z7189,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,(R Z5203 u84 84),Z719,Z719⟩,⟨Z1511,(R Z5837 u124 124),Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z6688,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3642,Z7387,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,Z7819,(R u1 Z38 1)⟩,⟨Z984,Z5322,Z984,Z984⟩,⟨(R u102 Z1900 102),Z6100,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2943 113),Z6884,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1190 24),Z5463,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 (R u34 Z2144 34) 42),Z6263,(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨Z3209,Z7096,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z607 76),Z5082,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1376,(R Z5671 u100 100),Z1376,Z1376⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R Z5221 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1536,Z5883,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z6735,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3701,(R Z7576 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4752 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,(R Z5350 u124 124),Z1071,Z1071⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨(R (R Z3012 u106 106) u124 124),Z6933,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z375,(R Z4854 u72 72),Z375,Z375⟩,⟨Z1236,(R Z5515 u90 90),Z1236,Z1236⟩,⟨Z2210,Z6334,Z2210,Z2210⟩,⟨(R u63 Z3238 63),Z7119,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5113 u90 90) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1407,Z5743,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,(R Z7263 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z768 15),(R Z5243 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5982,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z6760,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3764,Z7638,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4776 u72 72) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1090 24),Z5392,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2038,Z6166,Z2038,Z2038⟩,⟨(R Z3068 u124 124),(R Z7020 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z465,(R (R Z4881 u72 72) u124 124),Z465,Z465⟩,⟨Z1290,(R (R Z5545 u90 90) u100 100),Z1290,Z1290⟩,⟨(R u42 Z2244 42),Z6430,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3259 127),(R Z7156 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R Z5156 u100 100),Z697,Z697⟩,⟨Z1490,(R Z5782 u100 100),Z1490,Z1490⟩,⟨Z2496,Z6659,Z2496,Z2496⟩,⟨Z3589,(R Z7288 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z875,(R Z5267 u84 84),Z875,Z875⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6028,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6818,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3861,Z7684,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3990 u72 72),Z7778,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5307 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,Z6079,Z1827,Z1827⟩,⟨(R u127 Z2850 127),Z6856,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R Z4801 u72 72),Z247,Z247⟩,⟨Z1174,Z5439,Z1174,Z1174⟩,⟨Z2125,Z6216,Z2125,Z2125⟩,⟨(R u127 Z3166 127),Z7055,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5063 u84 84) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1312,(R Z5606 u124 124),Z1312,Z1312⟩,⟨Z2340,Z6507,Z2340,Z2340⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨Z723,(R Z5207 u84 84),Z723,Z723⟩,⟨Z1515,Z5856,Z1515,Z1515⟩,⟨(R u113 Z2531 113),Z6698,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3661,Z7422,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4366,(R Z7825 u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1025,Z5326,Z1025,Z1025⟩,⟨Z1911,Z6106,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R Z6899 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4823 u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),Z5487,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u42 Z2148 42),Z6275,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3216,Z7102,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z611 76),(R Z5086 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1389,(R Z5707 u124 124),Z1389,Z1389⟩,⟨(R u42 Z2367 42),Z6588,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3417,(R Z7236 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1546,Z5931,Z1546,Z1546⟩,⟨(R u113 Z2576 113),Z6741,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3722,Z7587,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4757 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z5367,Z1076,Z1076⟩,⟨Z2009,Z6143,Z2009,Z2009⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6969 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4858 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1257,(R (R Z5522 u90 90) u100 100),Z1257,Z1257⟩,⟨Z2218,Z6347,Z2218,Z2218⟩,⟨(R u63 Z3247 63),Z7123,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5128 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5750 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6631,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,Z7271,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5248 u84 84) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1606,Z5999,Z1606,Z1606⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z6770,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3810,Z7655,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4781 u72 72) u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1095,(R Z5406 u124 124),Z1095,Z1095⟩,⟨Z2048,Z6172,Z2048,Z2048⟩,⟨Z3094,(R Z7029 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z480 u12 12),(R Z4891 u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1294,(R (R Z5550 u90 90) u100 100),Z1294,Z1294⟩,⟨Z2250,(R Z6444 u118 118),Z2250,Z2250⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨Z705,Z5183,Z705,Z705⟩,⟨Z1494,(R (R Z5788 u100 100) u124 124),Z1494,Z1494⟩,⟨Z2503,(R Z6668 u118 118),Z2503,Z2503⟩,⟨Z3602,Z7331,Z3602,Z3602⟩⟩,⟨⟨Z888,(R (R Z5274 u84 84) u100 100),Z888,Z888⟩,⟨Z1771,Z6034,Z1771,Z1771⟩,⟨Z2775,Z6823,Z2775,Z2775⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4194 u84 84),Z7787,(R u65 Z24 65)⟩,⟨Z969,(R Z5311 u84 84),Z969,Z969⟩,⟨(R Z1843 u52 52),Z6084,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2880 u52 52),(R Z6867 u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4807 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),Z5451,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),(R Z6226 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3188,Z7062,Z3188,Z3188⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5071 u84 84) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1343,(R Z5653 u100 100),Z1343,Z1343⟩,⟨Z2345,Z6515,Z2345,Z2345⟩,⟨Z3325,Z7215,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z5211 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1519,Z5863,Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R Z6711 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3680,Z7461,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4405 u90 90),(R Z7832 u118 118),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5330 u90 90) u100 100),Z1046,Z1046⟩,⟨(R u102 Z1959 102),Z6112,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,Z6905,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R Z4835 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),Z5502,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u42 (R u34 Z2153 34) 42),Z6292,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨(R Z3225 u118 118),Z7109,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z615 76),Z5099,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1394,(R Z5714 u100 100),Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z6603,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3458,Z7241,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5232 u84 84) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1550,Z5959,Z1550,Z1550⟩,⟨(R u49 Z2610 49),Z6748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3741,Z7613,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4767 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1080 24),(R Z5371 u124 124),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2025,Z6150,Z2025,Z2025⟩,⟨(R u63 Z3025 63),Z6977,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4864 u72 72) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R Z5531 u90 90),Z1274,Z1274⟩,⟨Z2229,Z6406,Z2229,Z2229⟩,⟨(R u127 Z3251 127),Z7138,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R Z5138 u100 100),Z669,Z669⟩,⟨Z1469,(R Z5765 u100 100),Z1469,Z1469⟩,⟨Z2475,Z6639,Z2475,Z2475⟩,⟨Z3536,(R Z7276 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1645,Z6011,Z1645,Z1645⟩,⟨Z2700,Z6781,Z2700,Z2700⟩,⟨Z3817,Z7668,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4785 u72 72) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1110,Z5414,Z1110,Z1110⟩,⟨(R Z2052 u38 38),Z6186,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3126 63),Z7038,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4897 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1298,(R Z5565 u90 90),Z1298,Z1298⟩,⟨Z2259,Z6452,Z2259,Z2259⟩,⟨(R u63 Z3268 63),(R Z7172 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R Z5193 u84 84),Z709,Z709⟩,⟨Z1499,(R Z5826 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6674,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,(R Z7341 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5287 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1791 u33 33),Z6050,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2779 u38 38),Z6828,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3875,Z7717,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4246 u84 84) u124 124),Z7798,(R u65 Z34 65)⟩,⟨(R u24 Z975 24),Z5315,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6094 u118 118),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2912,Z6874,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),(R Z4812 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1186 24),Z5458,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2140 42),Z6231,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3197,Z7071,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z603 76),Z5075,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1369,(R Z5661 u124 124),Z1369,Z1369⟩,⟨Z2351,Z6530,Z2351,Z2351⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R Z5217 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1529,Z5867,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6724,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3690,(R Z7481 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4694,Z7845,(R u65 Z67 65)⟩,⟨Z1053,(R Z5339 u90 90),Z1053,Z1053⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6122,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨Z2978,Z6912,Z2978,Z2978⟩⟩,⟨⟨(R u24 Z365 24),(R Z4848 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z5506 u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2159 42),Z6306,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3232 63),Z7113,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5104 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1399,Z5728,Z1399,Z1399⟩,⟨(R u102 Z2394 102),Z6614,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3489,(R Z7246 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),(R Z5236 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5964,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6753,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3760,Z7629,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4771 u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,(R Z5377 u100 100),Z1086,Z1086⟩,⟨Z2030,Z6155,Z2030,Z2030⟩,⟨(R u127 Z3057 127),Z7004,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4877 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z5539 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,Z6420,Z2240,Z2240⟩,⟨(R u127 Z3255 127),Z7151,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z5147,Z691,Z691⟩,⟨Z1479,(R Z5775 u100 100),Z1479,Z1479⟩,⟨Z2479,Z6654,Z2479,Z2479⟩,⟨Z3563,(R Z7281 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1656 u88 88),(R Z6022 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),Z6809,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3854,Z7677,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4789 u72 72) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5421 u90 90) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u102 Z2059 102),Z6198,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3139 63),Z7044,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4901 u72 72) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1302,(R Z5580 u90 90),Z1302,Z1302⟩,⟨Z2300,Z6472,Z2300,Z2300⟩,⟨(R u63 Z3272 63),Z7181,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,(R Z5197 u84 84),Z715,Z715⟩,⟨Z1504,Z5831,Z1504,Z1504⟩,⟨(R u49 Z2520 49),(R Z6683 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3633,Z7378,Z3633,Z3633⟩⟩,⟨⟨Z925,(R Z5298 u84 84),Z925,Z925⟩,⟨(R Z1813 u100 100),Z6055,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6834,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3880,Z7723,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28886 ok28886)
