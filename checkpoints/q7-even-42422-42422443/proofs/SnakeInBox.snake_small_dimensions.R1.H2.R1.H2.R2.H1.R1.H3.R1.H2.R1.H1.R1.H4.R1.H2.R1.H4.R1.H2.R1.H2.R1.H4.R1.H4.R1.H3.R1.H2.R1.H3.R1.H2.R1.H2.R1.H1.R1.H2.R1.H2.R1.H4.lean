import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123158389456992) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 860278798225293332) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 765703202024013862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1827007)) (node (node (lf 13624369291) (lf 9150449837458353291292) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 1099000916973879352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 8560280149878373056580) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 12416376969) (lf 94563637559340) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 9002893888271801679880) (lf 1581247) (lf 1581247)) (lf 138554170441900) (lf 837759150552727568)) (node (node (lf 12953329821) (lf 9298167921729048674362) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 7305712375291212873748) (lf 16040714443) (lf 16040714443)) (lf 16577650871) (lf 102265520603188))) (node (node (node (lf 7158066364012550996100) (lf 79170474770448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452239) (lf 882810541331480612) (lf 16040452239) (lf 16040452239)) (node (lf 6241869909) (lf 990883183661350950) (lf 6241869909) (lf 6241869909)) (lf 1157563659344150720)) (node (node (lf 7600842263877932630150) (lf 864785690750451752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 1004418179181199434) (lf 66524279136309) (lf 66524279136309)) (lf 7852597349) (lf 3424599)) (node (node (lf 12550643867) (lf 864791188308672564) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 882795691481792524) (lf 1663171) (lf 1663171)) (lf 202318730371182) (lf 837759151358033948)) (node (node (lf 29139809902597) (lf 1135024762163740756) (lf 29139809902597) (lf 29139809902597)) (node (lf 981902380672499858) (lf 990873288056700948) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905641238713) (lf 963877534855512118))) (node (node (node (lf 13221666949) (lf 85765396955164) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 1004410480183771174) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709890977949) (lf 990889780731117618) (lf 123709890977949) (lf 123709890977949)) (lf 3490065)) (node (node (lf 10403094675) (lf 119852807651368) (lf 10403094675) (lf 10403094675)) (node (lf 3959775259) (lf 134155384815704) (lf 3959775259) (lf 3959775259)) (lf 1892455) (lf 3260771)) (node (node (lf 990879889489084564) (lf 981897974504865844) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 93464394285068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16309182643) (lf 10939170856)) (node (node (lf 1035927981531652258) (lf 860288693024784392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133264076821) (lf 6789203550022498926628) (lf 51133264076821) (lf 51133264076821)) (lf 16846315739) (lf 927848738507571264))) (node (node (node (lf 1122313) (lf 1008892084880834588) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 1004403883919212594) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 1044936275599753272) (lf 1827031) (lf 1827031)) (lf 3244331)) (node (node (lf 10537312403) (lf 1116998268757737512) (lf 10537312403) (lf 10537312403)) (node (lf 3959791645) (lf 8117306057544056471560) (lf 3959791645) (lf 3959791645)) (lf 13282196226605860044900) (lf 3424633)) (node (node (lf 1269911) (lf 136347495825460) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 111056580591628) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 138554908754148) (lf 107213927120940)) (node (node (lf 32438747488267) (lf 122607492284428) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553951430) (lf 9002893903664964468772) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 974959) (lf 1008919579315667022)))) (node (node (node (node (lf 1138821) (lf 1135043458626453624) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 1004410478975811604) (lf 3020201997) (lf 3020201997)) (node (lf 121510733373595) (lf 8560090982201348735014) (lf 121510733373595) (lf 121510733373595)) (lf 8658067553)) (node (node (lf 3020038157) (lf 981870486714220572) (lf 3020038157) (lf 3020038157)) (node (lf 101717107859607) (lf 1004418178778546244) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 945866978328461386) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 12416458889) (lf 963864884029325356) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 9002956938666584981512) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 927831143100301328)) (node (node (lf 1843361) (lf 963875879145603136) (lf 1843361) (lf 1843361)) (node (lf 16040714383) (lf 828743701202665492) (lf 16040714383) (lf 16040714383)) (lf 66528306077785) (lf 13086916660))) (node (node (node (lf 2483101701) (lf 1134986279256490000) (lf 2483101701) (lf 2483101701)) (node (lf 12953444497) (lf 1004418176631062564) (lf 12953444497) (lf 12953444497)) (node (lf 6241869853) (lf 828755795830571050) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 1224996691971784712) (lf 981879282806915112) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542185) (lf 1004423676739420234) (lf 35737953542185) (lf 35737953542185)) (lf 7852564517) (lf 3359067)) (node (node (lf 12550627467) (lf 102260219002932) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 90165859352588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8255348851) (lf 927848736091652124)) (node (node (lf 88255274414894044026257412) (lf 1135030259721961556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51133264076883) (lf 9003056024455457079316) (lf 51133264076883) (lf 51133264076883)) (lf 1153058410315284664) (lf 100066497790006))) (node (node (node (lf 4764803079) (lf 1008892084880736284) (lf 4764803079) (lf 4764803079)) (node (lf 837769598262853778) (lf 1004418176765280294) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123160135155868) (lf 7453367412465659838520) (lf 123160135155868) (lf 123160135155868)) (lf 3326229)) (node (node (lf 14161207443) (lf 138546787024936) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 738665108095467528) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040927463) (lf 3285391)) (node (node (lf 270359) (lf 123151745450036) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 101160975794188) (lf 1630345) (lf 1630345)) (lf 68727597867061) (lf 105564055535656)) (node (node (lf 31338833174565) (lf 1004418174752014344) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 801730899531415588) (lf 64327672045637) (lf 64327672045637)) (lf 16846119099) (lf 963877535526600768))) (node (node (node (lf 1188972292932182020) (lf 819740899725983772) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7852204085) (lf 1004418177570586674) (lf 7852204085) (lf 7852204085)) (node (lf 12986944728738600517664) (lf 891820484265033796) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506479)) (node (node (lf 3691175943) (lf 123151745450024) (lf 3691175943) (lf 3691175943)) (node (lf 8389140533) (lf 6567788562548890320904) (lf 8389140533) (lf 8389140533)) (lf 136355080093924) (lf 3416479)) (node (node (lf 1237135) (lf 963870381587464246) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 134148203937804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447) (lf 837765199141748782)) (node (node (lf 90068884478223274941366282) (lf 122608834625548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 9002920925262728740900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105583) (lf 123158389325908)))) (node (node (node (node (lf 1138823) (lf 702640712344371216) (lf 1138823) (lf 1138823)) (node (lf 1417381) (lf 122605479329812) (lf 1417381) (lf 1417381)) (node (lf 9224371956933029675162) (lf 7748515307749944885286) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 5301739535) (lf 1134992876326518812) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1044957722250641476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 990907372917162066) (lf 1892515) (lf 1892515)) (lf 3375437)) (node (node (lf 101165137297544) (lf 9150548925446248644652) (lf 101165137297544) (lf 101165137297544)) (node (lf 17248559289) (lf 8560280116893024223240) (lf 17248559289) (lf 17248559289)) (lf 16040943823) (lf 981891930814890000)) (node (node (lf 303139) (lf 1135012667535818816) (lf 303139) (lf 303139)) (node (lf 1843345) (lf 8117450179329202356244) (lf 1843345) (lf 1843345)) (lf 113643749955258445950943288) (lf 10939662388))) (node (node (node (lf 4630618117) (lf 9298023783451228373008) (lf 4630618117) (lf 4630618117)) (node (lf 11678351504) (lf 1099000915631702052) (lf 11678351504) (lf 11678351504)) (node (lf 8389402717) (lf 828760193877082162) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 1319057) (lf 95663149137960) (lf 1319057) (lf 1319057)) (node (lf 12953526455) (lf 115461539430482) (lf 12953526455) (lf 12953526455)) (lf 15638241477) (lf 3375457)) (node (node (lf 1286173) (lf 1135009369000722484) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 828753594659684364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577896691) (lf 981891931620196380)) (node (node (lf 1026915284114751620) (lf 122609640030271) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132995625029) (lf 7453232293481722200100) (lf 51132995625029) (lf 51132995625029)) (lf 2056315) (lf 102265520816186))) (node (node (node (lf 11208302727) (lf 783712100559470620) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273685835922) (lf 1044940128051331110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553499295900) (lf 9002893914660080746552) (lf 138553499295900) (lf 138553499295900)) (lf 3178789)) (node (node (lf 1220629) (lf 864793387331960872) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1044909887320064008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911047) (lf 3482023)) (node (node (lf 221199) (lf 1008923970718318644) (lf 221199) (lf 221199)) (node (lf 15637979273) (lf 891820483057057804) (lf 15637979273) (lf 15637979273)) (lf 112434676557187077582389300) (lf 123156241842216)) (node (node (lf 57728185999399) (lf 105013292728332) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 828752497295687716) (lf 1761367) (lf 1761367)) (lf 16980599005) (lf 1008913531800387648))) (node (node (node (lf 1187977) (lf 837755300114546716) (lf 1187977) (lf 1187977)) (node (lf 7852171301) (lf 1099000916571226162) (lf 7852171301) (lf 7852171301)) (node (lf 17248821469) (lf 9002920942854914785348) (lf 17248821469) (lf 17248821469)) (lf 3309875)) (node (node (lf 1499287) (lf 1008923970718318632) (lf 1499287) (lf 1499287)) (node (lf 8389042221) (lf 8560036922513145774088) (lf 8389042221) (lf 8389042221)) (lf 2056427) (lf 3506559)) (node (node (lf 2214830097) (lf 864793390553235514) (lf 2214830097) (lf 2214830097)) (node (lf 6241689613) (lf 6789140490831622602772) (lf 6241689613) (lf 6241689613)) (lf 16712130803) (lf 107214061338670)) (node (node (lf 129205167038635) (lf 12818513932) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526963769429) (lf 990882084149723172) (lf 66526963769429) (lf 66526963769429)) (lf 2056431) (lf 138551552344148)))) (node (node (node (node (lf 1335435) (lf 1008885487810969616) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1004393987374891044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555817045) (lf 909818390100131878) (lf 53332555817045) (lf 53332555817045)) (lf 17249050817)) (node (node (lf 13892706443) (lf 1134992876326748188) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1004418178912763974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1098999263142838360) (lf 1990851) (lf 1990851)) (lf 3490127)) (node (node (lf 6107144219) (lf 95663149187118) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 81369766199308) (lf 614467) (lf 614467)) (lf 16040714415) (lf 774708756574732316)) (node (node (lf 1351843) (lf 1117005965339295822) (lf 1351843) (lf 1351843)) (node (lf 102158438002440724053245970) (lf 9002920916466635718676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905775554745) (lf 138551552344116))) (node (node (node (lf 10000343173) (lf 1134986279256752144) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 1004400584578973734) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820701) (lf 882803389405626418) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 5570224147) (lf 105557411659816) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261814) (lf 1099000918718709842) (lf 136352328261814) (lf 136352328261814)) (lf 1876133) (lf 3490145)) (node (node (lf 85837127537679366701088780) (lf 1116998268757737524) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893165191) (lf 1098969576328445964) (lf 13893165191) (lf 13893165191)) (lf 16577880275) (lf 107212853608476)) (node (node (lf 88859811084653856798556166) (lf 1004392885984198664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 9002758795676143108132) (lf 46734814781461) (lf 46734814781461)) (lf 16980599027) (lf 1008913531397734458))) (node (node (node (lf 11208417415) (lf 864776894657495068) (lf 11208417415) (lf 11208417415)) (node (lf 3557187621) (lf 1004410480452206634) (lf 3557187621) (lf 3557187621)) (node (lf 778327) (lf 945857082723811384) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 10182981059645553156114) (lf 105558753935400) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8389140539) (lf 6567779555349635563528) (lf 8389140539) (lf 8389140539)) (lf 15503777959) (lf 3277173)) (node (node (lf 1319063) (lf 1117012562409111604) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 1044942872669356044) (lf 6107553867) (lf 6107553867)) (lf 139104933028083) (lf 136350381572136)) (node (node (lf 57727112224777) (lf 122606686879756) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215052822) (lf 7453367401470543560740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609606975708) (lf 1116999922857476160))) (node (node (node (lf 5033517067) (lf 864776895999770652) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 1004413779926663224) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 9002956971651933814852) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 14429642887) (lf 783720896652492844) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 828737104132898824) (lf 532543) (lf 532543)) (lf 15772246187) (lf 89619861766160)) (node (node (lf 6509830161) (lf 1008908577555513402) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 9002749779680795328532) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16577880279) (lf 1116988376039227438)) (node (node (lf 8633913991695816810658) (lf 127558314950668) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1794139) (lf 9003001990056021557284) (lf 1794139) (lf 1794139)) (lf 2023647) (lf 1117010368419266646))))) (node (node (node (node (node (lf 155655) (lf 1117015865977405536) (lf 155655) (lf 155655)) (node (lf 3020251173) (lf 1004400583371014164) (lf 3020251173) (lf 3020251173)) (node (lf 121510733439179) (lf 8560054953404329705510) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286)) (node (node (lf 13624500363) (lf 9298023790048298139676) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 1004411581708681284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 9003002007648207601732) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 10805747849) (lf 1008900880973856812) (lf 10805747849) (lf 10805747849)) (node (lf 1564859) (lf 7748542312855034740744) (lf 1564859) (lf 1564859)) (lf 15705342124) (lf 878304191582781456)) (node (node (lf 15100813469) (lf 1135009369001164858) (lf 15100813469) (lf 15100813469)) (node (lf 13893197967) (lf 7748434233061047418900) (lf 13893197967) (lf 13893197967)) (lf 9150697582724241866934) (lf 105564055535668))) (node (node (node (lf 1089541) (lf 963849490866274320) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1004410480049553444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605909) (lf 1044926379995103270) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 1187857) (lf 927836086473162792) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 111063492919370) (lf 35737953558569) (lf 35737953558569)) (lf 7047258181) (lf 3178841)) (node (node (lf 14698127515) (lf 100061195714612) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 891802890870751244) (lf 1728707) (lf 1728707)) (lf 1657395039200723048) (lf 864780749122306076)) (node (node (lf 55528894308389) (lf 1008926169741606996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1089988771729391762) (lf 1098959680724205588) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303956185273) (lf 981884785264377910))) (node (node (node (lf 13221798021) (lf 837755296490520604) (lf 13221798021) (lf 13221798021)) (node (lf 92487031319405306755432466) (lf 1004411579695415334) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 1098976173398622258) (lf 139103053766813) (lf 139103053766813)) (lf 3522833)) (node (node (lf 12013707411) (lf 123151745187880) (lf 12013707411) (lf 12013707411)) (node (lf 8254873643) (lf 1044957723861254236) (lf 8254873643) (lf 8254873643)) (lf 7047274567) (lf 3309923)) (node (node (lf 120957017759898) (lf 1117005965339246644) (lf 120957017759898) (lf 120957017759898)) (node (lf 1630405) (lf 1098976173398310924) (lf 1630405) (lf 1630405)) (lf 9224480056519836713138) (lf 13086654504)) (node (node (lf 1035923583015338118) (lf 882810539452432392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610181) (lf 7231925407792333471780) (lf 64327403610181) (lf 64327403610181)) (lf 16846315707) (lf 105564055699520))) (node (node (node (lf 1188959098322862084) (lf 85769423585308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412501) (lf 882810542271004722) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 1098979471933505592) (lf 1827023) (lf 1827023)) (lf 3359023)) (node (node (lf 10537312389) (lf 1135012667535654952) (lf 10537312389) (lf 10537312389)) (node (lf 8389091357) (lf 8560027915313891016712) (lf 8389091357) (lf 8389091357)) (lf 13282196222757368004648) (lf 3449251)) (node (node (lf 1269903) (lf 138546787516468) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 115454627168268) (lf 981897982089117834) (lf 981897982089117834)) (lf 138555110105316) (lf 963877534184423468)) (node (node (lf 58827831894059) (lf 122607894986764) (lf 58827831894059) (lf 58827831894059)) (node (lf 999917328870719638) (lf 909817290588504100) (lf 999917328870719638) (lf 999917328870719638)) (lf 115457138689183988937637950) (lf 117653516222499)))) (node (node (node (node (lf 1204357) (lf 702640709391581200) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 1004413777510744084) (lf 11611234469) (lf 11611234469)) (node (lf 138003407855771) (lf 9002812839971183280166) (lf 138003407855771) (lf 138003407855771)) (lf 8658034801)) (node (node (lf 3020136461) (lf 1008892084881096732) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669479) (lf 122608700555332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 9002956974950468698186) (lf 1925351) (lf 1925351)) (lf 3342661)) (node (node (lf 828750302433935496) (lf 1008900880974118956) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8657575969) (lf 990866690986934280) (lf 8657575969) (lf 8657575969)) (lf 7584211023) (lf 927848735286345744)) (node (node (lf 12953329809) (lf 981890277923520576) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 9002839851673342902292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306077753) (lf 117660831105076))) (node (node (node (lf 4630585349) (lf 7896026197850478526480) (lf 4630585349) (lf 4630585349)) (node (lf 12953428113) (lf 105014367027236) (lf 12953428113) (lf 12953428113)) (node (lf 6510321749) (lf 882798991359115306) (lf 6510321749) (lf 6510321749)) (lf 3285391)) (node (node (lf 1224996691971768328) (lf 1008900880973791272) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023605) (lf 1044957722653294666) (lf 66524816023605) (lf 66524816023605)) (lf 6778560549) (lf 3391835)) (node (node (lf 14698111115) (lf 1008908577555300404) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 990882084149297164) (lf 125357547602052) (lf 125357547602052)) (lf 7852679251) (lf 89620667334684)) (node (node (lf 94569074278532) (lf 1135043453861691476) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933972369477) (lf 6272640672762163413028) (lf 48933972369477) (lf 48933972369477)) (lf 1121531563521933496) (lf 864793393975787578))) (node (node (node (lf 4764852231) (lf 1134992876326158364) (lf 4764852231) (lf 4764852231)) (node (lf 1089973376620322978) (lf 105014501244966) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232520860) (lf 7748515317645549535288) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3391773)) (node (node (lf 12013756563) (lf 837769590141796392) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 747672307484426248) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16577798375) (lf 3375473)) (node (node (lf 270351) (lf 7516880948) (lf 270351) (lf 270351)) (node (lf 15637995657) (lf 990893079265738764) (lf 15637995657) (lf 15637995657)) (lf 66528305913909) (lf 107215269134376)) (node (node (lf 22542605918217) (lf 122604674023432) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995510293) (lf 8117369123332002562084) (lf 51132995510293) (lf 51132995510293)) (lf 9298289549712696230074) (lf 981890282822516800))) (node (node (node (lf 9731907719) (lf 7084387479601361141788) (lf 9731907719) (lf 9731907719)) (node (lf 31339638464533) (lf 105015306551346) (lf 31339638464533) (lf 31339638464533)) (node (lf 106390194929471084095537184) (lf 9002902928456405270596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162419)) (node (node (lf 5838921751) (lf 7516880936) (lf 5838921751) (lf 5838921751)) (node (lf 4362444829) (lf 6789149491433807593480) (lf 4362444829) (lf 4362444829)) (lf 1925227) (lf 3359103)) (node (node (lf 1564823) (lf 7600923351756606799930) (lf 1564823) (lf 1564823)) (node (lf 6241738821) (lf 1044956066809085964) (lf 6241738821) (lf 6241738821)) (lf 7986896951) (lf 864786796906020910)) (node (node (lf 90068884532266470469812234) (lf 122609103093772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332287348821) (lf 945846087607533604) (lf 53332287348821) (lf 53332287348821)) (lf 2105567) (lf 10939662420)))) (node (node (node (node (lf 1204359) (lf 9297861653864642740240) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1004423673115541524) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 882796792335859750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8657838145)) (node (node (lf 5301985295) (lf 8265123215508996046876) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1098986074036666436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 1098993765584666706) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 101165808402568) (lf 9150593961442522431532) (lf 101165808402568) (lf 101165808402568)) (node (lf 1153027620231119008) (lf 738671705165299724) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943791) (lf 1008913528579162128)) (node (node (lf 319523) (lf 9298167925027583557696) (lf 319523) (lf 319523)) (node (lf 15034073232) (lf 8560172037099036901396) (lf 15034073232) (lf 15034073232)) (lf 113643749955258445950812216) (lf 13087146036))) (node (node (node (lf 2483200005) (lf 963849490866536464) (lf 2483200005) (lf 2483200005)) (node (lf 12886327440) (lf 860280998456541222) (lf 12886327440) (lf 12886327440)) (node (lf 6510321693) (lf 9002839868166017318962) (lf 6510321693) (lf 6510321693)) (lf 3178761)) (node (node (lf 1204243) (lf 1008901980485435432) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 122609640079442) (lf 136902151184567) (lf 136902151184567)) (lf 15638241445) (lf 3408225)) (node (node (lf 1946329101) (lf 105558753935412) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504384708614) (lf 882796790993436684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846332147) (lf 1008895937198424092)) (node (node (lf 1368103) (lf 105012487356424) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 747687704002871332) (lf 64327672045651) (lf 64327672045651)) (lf 8389615707) (lf 107214866645050))) (node (node (node (lf 13355786375) (lf 783712102706954268) (lf 13355786375) (lf 13355786375)) (node (lf 3825639475) (lf 1098983323579875366) (lf 3825639475) (lf 3825639475)) (node (lf 1826911) (lf 891813887195267128) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 46732801187861) (lf 102260219002920) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362559541) (lf 6051198663690790535176) (lf 4362559541) (lf 4362559541)) (lf 16040911015) (lf 3506545)) (node (node (lf 188431) (lf 117655261069364) (lf 188431) (lf 188431)) (node (lf 1908873) (lf 909834881834975244) (lf 1908873) (lf 1908873)) (lf 112434528969722038816768052) (lf 123158389325864)) (node (node (lf 57727112241161) (lf 122605478772748) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106587207) (lf 8117396144929766834212) (lf 48934106587207) (lf 48934106587207)) (lf 17249050869) (lf 105564055928896))) (node (node (node (lf 1812045835) (lf 9150422815860589019164) (lf 1812045835) (lf 1812045835)) (node (lf 7852171285) (lf 882810542673657912) (lf 7852171285) (lf 7852171285)) (node (lf 15101304993) (lf 945863679793578052) (lf 15101304993) (lf 15101304993)) (lf 3424567)) (node (node (lf 1761431) (lf 1117010363385823272) (lf 1761431) (lf 1761431)) (node (lf 8389042205) (lf 8560054936911655288840) (lf 8389042205) (lf 8389042205)) (lf 1925323) (lf 734172510832263184)) (node (node (lf 4362346525) (lf 9150449853951027707962) (lf 4362346525) (lf 4362346525)) (node (lf 1495245658788495372) (lf 7231862348601457147924) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 16712130791) (lf 963877534318641198)) (node (node (lf 102816082649227) (lf 14965997580) (lf 102816082649227) (lf 102816082649227)) (node (lf 1549291054346977364) (lf 1044925280483475492) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2056415) (lf 981902379597906006)))) (node (node (node (node (lf 1597579) (lf 774698304234946576) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1004400584444756004) (lf 11745452199) (lf 11745452199)) (node (lf 6510321755) (lf 9002920926362240368678) (lf 6510321755) (lf 6510321755)) (lf 17249018081)) (node (node (lf 11745222791) (lf 9298275991627431346204) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 122608834773062) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 1099005860212703320) (lf 1990819) (lf 1990819)) (lf 3162451)) (node (node (lf 6107389979) (lf 1008901980485484590) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1098959680723648524) (lf 680003) (lf 680003)) (lf 1076488969238724782) (lf 783715955829489692)) (node (node (lf 1368227) (lf 1135020364117213262) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 945837291514511380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905775456441) (lf 837769597188259894))) (node (node (node (lf 11074084997) (lf 8265105194513416765456) (lf 11074084997) (lf 11074084997)) (node (lf 30240126951443) (lf 860288695038050342) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718556701) (lf 9002893911361545863218) (lf 68725718556701) (lf 68725718556701)) (lf 3375377)) (node (node (lf 5570256915) (lf 113254932578344) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 120959097602136) (lf 1531963) (lf 1531963)) (lf 16443547845) (lf 3514795)) (node (node (lf 121506572230805) (lf 1135012667535654964) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909063) (lf 882798990016725004) (lf 15503909063) (lf 15503909063)) (lf 16577880243) (lf 1116982328255512604)) (node (node (lf 100617059360903) (lf 860278797419986952) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158293) (lf 7231889378995314442276) (lf 64327135158293) (lf 64327135158293)) (lf 16980599019) (lf 102265521045562))) (node (node (node (lf 13355901063) (lf 85767544537116) (lf 13355901063) (lf 13355901063)) (node (lf 3557187605) (lf 1004411579963850794) (lf 3557187605) (lf 3557187605)) (node (lf 778319) (lf 8117513249515194957880) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 10182981059645083369476) (lf 963875879145439272) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857197) (lf 6789140484234552836104) (lf 3959857197) (lf 3959857197)) (lf 9076870068535266164902) (lf 3309941)) (node (node (lf 1319055) (lf 123152819290164) (lf 1319055) (lf 1319055)) (node (lf 7181295691) (lf 1098986069003108364) (lf 7181295691) (lf 7181295691)) (lf 139104933028069) (lf 94568939159596)) (node (node (lf 57728185999369) (lf 105014769303564) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116164807) (lf 7748515306650433257508) (lf 135804116164807) (lf 135804116164807)) (lf 1056891) (lf 1135014321366990912))) (node (node (node (lf 11476787339) (lf 8043645193033766928412) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 1004423675531460664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 990899676335767620) (lf 942183) (lf 942183)) (lf 3473729)) (node (node (lf 14429905047) (lf 819749693805723692) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 8560117987306438590472) (lf 516155) (lf 516155)) (lf 16980467885) (lf 107212047810576)) (node (node (lf 6510092321) (lf 102262098264122) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 6567788569145960087572) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880247) (lf 1135002774548742190)) (node (node (lf 8633859947400709554314) (lf 134153237331980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133398278219) (lf 9003056033251550101540) (lf 51133398278219) (lf 51133398278219)) (lf 2023615) (lf 1135024766928781398))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135030264486920288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1004403881905946644) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139091) (lf 7231925408891845099558) (lf 138003542139091) (lf 138003542139091)) (lf 2105473)) (node (node (lf 909820593553129611) (lf 927827290783072284) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107957911) (lf 1004413780731969604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 9003056050843736145988) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 12416458901) (lf 94565516607532) (lf 12416458901) (lf 12416458901)) (node (lf 1564855) (lf 909801897425715208) (lf 1564855) (lf 1564855)) (lf 16913350828) (lf 864780748316999696)) (node (node (lf 1319057) (lf 9298276008120105762874) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 8560090972305744085012) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 107215269134388))) (node (node (node (lf 872488965) (lf 1008885487811067920) (lf 872488965) (lf 872488965)) (node (lf 12953444525) (lf 1004411579561197604) (lf 12953444525) (lf 12953444525)) (node (lf 51133398294557) (lf 1098969576328855590) (lf 51133398294557) (lf 51133398294557)) (lf 3187075)) (node (node (lf 1224988445433233416) (lf 94563637493800) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 122609103208522) (lf 66524816023607) (lf 66524816023607)) (lf 7047258149) (lf 3211609)) (node (node (lf 12550627475) (lf 1116992771199516724) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 909817289648668684) (lf 1613893) (lf 1613893)) (lf 202318730371176) (lf 878307490923020316)) (node (node (lf 88255274378863047984037892) (lf 1117012562409111636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1089990970752647314) (lf 8560280123490093989908) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1153058410315284712) (lf 1008906383028650038))) (node (node (node (lf 1105927) (lf 864776894657396764) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 1004413778718703654) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 9003001997752602951730) (lf 139103322218653) (lf 139103322218653)) (lf 3277077)) (node (node (lf 14161191059) (lf 7516618792) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 1099000919389798492) (lf 102816351084699) (lf 102816351084699)) (lf 7047274535) (lf 3211625)) (node (node (lf 120956816408724) (lf 117653516222516) (lf 120956816408724) (lf 120956816408724)) (node (lf 13356277897) (lf 882806686598234124) (lf 13356277897) (lf 13356277897)) (lf 2007157) (lf 107214597963816)) (node (node (lf 1035927981061849222) (lf 1004410478170505224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 7305712384087305895972) (lf 48933972254741) (lf 48933972254741)) (lf 16846250203) (lf 107215269298240))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548339228) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3825639461) (lf 1004410480989077554) (lf 3825639461) (lf 3825639461)) (node (lf 1843297) (lf 9003002001051137835064) (lf 1843297) (lf 1843297)) (lf 3440943)) (node (node (lf 85771907383428) (lf 113255335444520) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362510381) (lf 9002749773083725561864) (lf 4362510381) (lf 4362510381)) (lf 16712016103) (lf 3187075)) (node (node (lf 1564827) (lf 1135043453861691444) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 1098993765584617484) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023543) (lf 95668450787374)) (node (node (lf 90067113590792198824411146) (lf 107764957872140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568553951382) (lf 8117477209723059650596) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105595) (lf 117660831105108)))) (node (node (node (node (lf 1335429) (lf 702640710196887568) (lf 1335429) (lf 1335429)) (node (lf 1417387) (lf 1004418175557320724) (lf 1417387) (lf 1417387)) (node (lf 9224371956933029675210) (lf 828753596807315494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034785)) (node (node (lf 1171471) (lf 85769423847452) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 1004423676336767044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 990902974870650954) (lf 1990887) (lf 1990887)) (lf 3162439)) (node (node (lf 87970997764232) (lf 1116987273641623596) (lf 87970997764232) (lf 87970997764232)) (node (lf 11806492703664705568800) (lf 1044909887320686600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584210991) (lf 107212048072720)) (node (node (lf 15101075617) (lf 1008911876090396736) (lf 15101075617) (lf 15101075617)) (node (lf 1843407) (lf 7748515297854340235284) (lf 1843407) (lf 1843407)) (lf 70926621024345) (lf 123156241842228))) (node (node (node (lf 1409392645) (lf 837748701165731856) (lf 1409392645) (lf 1409392645)) (node (lf 105564794618000) (lf 122606553071652) (lf 105564794618000) (lf 105564794618000)) (node (lf 68725987057749) (lf 9002893906963499352106) (lf 68725987057749) (lf 68725987057749)) (lf 3293443)) (node (node (lf 1187983) (lf 1116987273641295912) (lf 1187983) (lf 1187983)) (node (lf 66524279119913) (lf 1098989372571549770) (lf 66524279119913) (lf 66524279119913)) (lf 1908965) (lf 3490139)) (node (node (lf 14698373275) (lf 102262098051124) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 1044925280483049484) (lf 1630279) (lf 1630279)) (lf 7852679219) (lf 107212853379100)) (node (node (lf 125355869642914) (lf 9298167939321234718810) (lf 125355869642914) (lf 125355869642914)) (node (lf 64327403610195) (lf 6567788577942053109796) (lf 64327403610195) (lf 64327403610195)) (lf 1153058410315186360) (lf 878307492936286266))) (node (node (node (lf 4764917767) (lf 774704901304713244) (lf 4764917767) (lf 4764917767)) (node (lf 1089971177395601554) (lf 122606687289382) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135030266232520860) (lf 882806687940509752) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440927)) (node (node (lf 14161240211) (lf 864791188308672552) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 828737101985054728) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638257863) (lf 3441009)) (node (node (lf 516129) (lf 136347495596084) (lf 516129) (lf 516129)) (node (lf 1908933) (lf 1044936275599491084) (lf 1908933) (lf 1908933)) (lf 68727329169461) (lf 117660831105064)) (node (node (lf 57727112241189) (lf 1004423672310235144) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045589) (lf 8560090981101837107236) (lf 64327672045589) (lf 64327672045589)) (lf 2072701) (lf 981891934036115520))) (node (node (node (lf 1122439) (lf 837755298235498524) (lf 1122439) (lf 1122439)) (node (lf 64325255864341) (lf 122607492595762) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695200) (lf 7748542345840383574084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227955)) (node (node (lf 1237139) (lf 136347495596072) (lf 1237139) (lf 1237139)) (node (lf 8389140509) (lf 747672310840082440) (lf 8389140509) (lf 8389140509)) (lf 7181262891) (lf 3383707)) (node (node (lf 1826967) (lf 864793388674187322) (lf 1826967) (lf 1826967)) (node (lf 5033730061) (lf 6125057704176870785044) (lf 5033730061) (lf 5033730061)) (lf 7986798647) (lf 878307492130979886)) (node (node (lf 102816082665643) (lf 115461539381260) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882133) (lf 8117513238520078680100) (lf 66526426882133) (lf 66526426882133)) (lf 2105535) (lf 13087146068)))) (node (node (node (node (lf 1597575) (lf 79168327188496) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 1099000914557960212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 9002893904764476096550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050873)) (node (node (lf 11745239183) (lf 9298140883638609985564) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 1099000917779185732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 9003002015344788996178) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 101165808386184) (lf 819750793317351470) (lf 101165808386184) (lf 101165808386184)) (node (lf 565315) (lf 882786895388639244) (lf 565315) (lf 565315)) (lf 16040911055) (lf 1116982327450206224)) (node (node (lf 352291) (lf 1135012667536048192) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 9002893894868871446548) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848) (lf 136350381572148))) (node (node (node (lf 4630683653) (lf 1008885487811330064) (lf 4630683653) (lf 4630683653)) (node (lf 12886311056) (lf 860285396503117862) (lf 12886311056) (lf 12886311056)) (node (lf 68725987057693) (lf 7305793456577180106802) (lf 68725987057693) (lf 68725987057693)) (lf 3211529)) (node (node (lf 3422724115) (lf 100059182432296) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1004423677276291154) (lf 16711622839) (lf 16711622839)) (lf 2007269) (lf 3440993)) (node (node (lf 6241361941) (lf 1008911876090232884) (lf 6241361941) (lf 6241361941)) (node (lf 14430101703) (lf 990883183660941324) (lf 14430101703) (lf 14430101703)) (lf 16443662547) (lf 1008913529384468508)) (node (node (lf 30239724216359) (lf 122604673400840) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995624981) (lf 8117315080136474017828) (lf 51132995624981) (lf 51132995624981)) (lf 8389615675) (lf 963877535123947578))) (node (node (node (lf 11208351879) (lf 819740897712701468) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 1099000915765919782) (lf 31339638579237) (lf 31339638579237)) (node (lf 794719) (lf 909828285704781880) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 10182836931262867980292) (lf 1008908577555300392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362559533) (lf 6125057697579801018376) (lf 4362559533) (lf 4362559533)) (lf 16577781959) (lf 3539313)) (node (node (lf 86441664369572614215221262) (lf 1117010363385823284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556637982856) (lf 945863679390810124) (lf 127556637982856) (lf 127556637982856)) (lf 112434676543674628493180980) (lf 10939662376)) (node (node (lf 31338833158153) (lf 105014366601228) (lf 31338833158153) (lf 31338833158153)) (node (lf 65426915254343) (lf 8560118002699601379364) (lf 65426915254343) (lf 65426915254343)) (lf 17249050845) (lf 107215269527616))) (node (node (node (lf 2885787659) (lf 9297996768450533867548) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 1004410481391730744) (lf 64324987297813) (lf 64324987297813)) (node (lf 1153045214564941984) (lf 8117513256112264724548) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3473719)) (node (node (lf 14429642899) (lf 123152819290152) (lf 14429642899) (lf 14429642899)) (node (lf 8388976669) (lf 7231925392399170682888) (lf 8388976669) (lf 8388976669)) (lf 1925291) (lf 878287698908119056)) (node (node (lf 6509830173) (lf 9298023806540972556346) (lf 6509830173) (lf 6509830173)) (node (lf 182525104832524) (lf 738671708655091732) (lf 182525104832524) (lf 182525104832524)) (lf 16712130775) (lf 1008913530592428078)) (node (node (lf 129205167055019) (lf 120959097602060) (lf 129205167055019) (lf 129205167055019)) (node (lf 1549304248486510676) (lf 1098968476817227812) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2056383) (lf 1008923977362178134)))) (node (node (node (node (lf 1335443) (lf 837748699420852240) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 860288694903832612) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057755) (lf 8117513239619590307878) (lf 68725987057755) (lf 68725987057755)) (lf 17249018049)) (node (node (lf 13892706439) (lf 94561490010152) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 1004423676470984774) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 9003056064037875679324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277139)) (node (node (lf 10537361555) (lf 1116988373152989230) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 747687700647411724) (lf 1614019) (lf 1614019)) (lf 1657395039200723048) (lf 89620667072540)) (node (node (lf 1400995) (lf 1008923970718318676) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 8117513229723985657876) (lf 133605092909203) (lf 133605092909203)) (lf 141303956283625) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 9150548910053085855760) (lf 13221568645) (lf 13221568645)) (node (lf 63225878470707) (lf 1004403883113906214) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369885) (lf 7748542335944778924082) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 5570453523) (lf 5637570600) (lf 5570453523) (lf 5570453523)) (node (lf 3959840811) (lf 122610311200856) (lf 3959840811) (lf 3959840811)) (lf 16443547813) (lf 3539297)) (node (node (lf 121506840682645) (lf 113255335444532) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430036103) (lf 891806189405683724) (lf 14430036103) (lf 14430036103)) (lf 16846315731) (lf 1116999920441557020)) (node (node (lf 127005875364007) (lf 1004393985495842824) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133264076869) (lf 765702102512386084) (lf 51133264076869) (lf 51133264076869)) (lf 16980599003) (lf 1116994973108994106))) (node (node (node (lf 13356032135) (lf 963856087936040988) (lf 13356032135) (lf 13356032135)) (node (lf 7852171315) (lf 105014769680426) (lf 7852171315) (lf 7852171315)) (node (lf 1843423) (lf 9002956965054864048184) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 83418980840616371454885892) (lf 981890277923356712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959857181) (lf 7453223270889304653832) (lf 3959857181) (lf 3959857181)) (lf 1908841) (lf 3342709)) (node (node (lf 1564833) (lf 1117015860944044084) (lf 1564833) (lf 1564833)) (node (lf 7181393995) (lf 909835981346619404) (lf 7181393995) (lf 7181393995)) (lf 138555110105330) (lf 837764099630121004)) (node (node (lf 1400875) (lf 122606955347980) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 882795692824231972) (lf 118211661586583) (lf 118211661586583)) (lf 1056879) (lf 113262784577614))) (node (node (node (lf 13624270987) (lf 8265006121918684200988) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1044940129259290680) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942187) (lf 1044942872669519940) (lf 942187) (lf 942187)) (lf 3506497)) (node (node (lf 10134659209) (lf 837764092583641132) (lf 10134659209) (lf 10134659209)) (node (lf 516151) (lf 7748515291257270468616) (lf 516151) (lf 516151)) (lf 16980418733) (lf 819744752043212816)) (node (node (lf 1319069) (lf 1116994970223018042) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339913230) (lf 7231871355800711905300) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577781975) (lf 100066497314868)) (node (node (lf 8633913990596238000266) (lf 134155384815628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104575551798932480008470554) (lf 6567806593440074252326) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1958111) (lf 1008926176385433690))))) (node (node (node (node (node (lf 1106053) (lf 136352529055856) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 882810540257738772) (lf 3020251149) (lf 3020251149)) (node (lf 121510733439131) (lf 7453286337776762372134) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569)) (node (node (lf 1946296333) (lf 963856087936303132) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669491) (lf 945863686705791044) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 990900775847395398) (lf 1876163) (lf 1876163)) (lf 3260741)) (node (node (lf 12416360585) (lf 1116987273641361452) (lf 12416360585) (lf 12416360585)) (node (lf 1564847) (lf 8117513223126915891208) (lf 1564847) (lf 1564847)) (lf 16913301676) (lf 878307490117713936)) (node (node (lf 1581217) (lf 9298086860234290741312) (lf 1581217) (lf 1581217)) (node (lf 13893165199) (lf 9002812830075578630164) (lf 13893165199) (lf 13893165199)) (lf 66528440295513) (lf 10939433012))) (node (node (node (lf 1409359877) (lf 1116971880478572560) (lf 1409359877) (lf 1409359877)) (node (lf 11745468561) (lf 1004413778584485924) (lf 11745468561) (lf 11745468561)) (node (lf 8389369947) (lf 8560280133385698639910) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 1224996691971784716) (lf 963864884028997672) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136297) (lf 990902981514461258) (lf 66524279136297) (lf 66524279136297)) (lf 7852564549) (lf 3277145)) (node (node (lf 14698111123) (lf 864793387331960884) (lf 14698111123) (lf 14698111123)) (node (lf 6778691653) (lf 945846087204503564) (lf 6778691653) (lf 6778691653)) (lf 1990771) (lf 927831143905607708)) (node (node (lf 88255274414891845003001860) (lf 1117015860944044116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929206034056095482002) (lf 9003001981259928535060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9445854497302812360888) (lf 1008913531129298998))) (node (node (node (lf 2617319431) (lf 85767544438812) (lf 2617319431) (lf 2617319431)) (node (lf 133603213598867) (lf 945860936248999974) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553499295962) (lf 9003056040948131495986) (lf 138553499295962) (lf 138553499295962)) (lf 3293461)) (node (node (lf 12013723795) (lf 136347495333928) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 666607512983797768) (lf 138001260109979) (lf 138001260109979)) (lf 6912794663) (lf 3309929)) (node (node (lf 120957017759892) (lf 119852807913524) (lf 120957017759892) (lf 120957017759892)) (node (lf 1908935) (lf 909828284765110284) (lf 1908935) (lf 1908935)) (lf 68727597867093) (lf 102265520603176)) (node (node (lf 8486322024707295297670) (lf 1004411577682149384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610133) (lf 7748434241857140441124) (lf 64327403610133) (lf 64327403610133)) (lf 16846250171) (lf 963875884313002048))) (node (node (node (lf 1188972292462395396) (lf 1134992876326256668) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825639445) (lf 1004411580500721714) (lf 3825639445) (lf 3825639445)) (node (lf 12987084341976450695256) (lf 7453376426261984362564) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3457327)) (node (node (lf 3691175955) (lf 117653516222504) (lf 3691175955) (lf 3691175955)) (node (lf 4362510365) (lf 6272640657369000624136) (lf 4362510365) (lf 4362510365)) (lf 16712016101) (lf 3219847)) (node (node (lf 1826971) (lf 9150449851752004452406) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 120952453791756) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8121147479) (lf 819750800632234030)) (node (node (lf 90068884532267570048622626) (lf 122608700391436) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1108007568553853078) (lf 8560199067492894195748) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105591) (lf 119859854393428)))) (node (node (node (node (lf 1597573) (lf 7084252365015470014480) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 105013293285396) (lf 11611234469) (lf 11611234469)) (node (lf 8191345281055680184474) (lf 8560118003799113007142) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657969249)) (node (node (lf 3154255887) (lf 1116978477548601372) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 1044942878508122180) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 1098989367538155594) (lf 1892547) (lf 1892547)) (lf 3293511)) (node (node (lf 101165808402580) (lf 8265105209906579554348) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526433) (lf 1098953083654438920) (lf 12953526433) (lf 12953526433)) (lf 7449731119) (lf 963877532305375248)) (node (node (lf 1335331) (lf 1116998268757901376) (lf 1335331) (lf 1335331)) (node (lf 1695889) (lf 882786896731209748) (lf 1695889) (lf 1695889)) (lf 66527500640313) (lf 123158389325876))) (node (node (node (lf 2483134469) (lf 7896071233846752313360) (lf 2483134469) (lf 2483134469)) (node (lf 12886327468) (lf 1004423674189283364) (lf 12886327468) (lf 12886327468)) (node (lf 53332555767837) (lf 990885382684606506) (lf 53332555767837) (lf 53332555767837)) (lf 3318163)) (node (node (lf 1187977) (lf 95661001654312) (lf 1187977) (lf 1187977)) (node (lf 66524816023593) (lf 1099000918181838922) (lf 66524816023593) (lf 66524816023593)) (lf 16443580645) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 1116994970222805044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 1098968476816801804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7718199347) (lf 963877533110681628)) (node (node (lf 125355399856260) (lf 122606552866852) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972369429) (lf 6789149506826970382372) (lf 48933972369429) (lf 48933972369429)) (lf 1153058410180968632) (lf 927843788759089210))) (node (node (node (lf 4765048839) (lf 6862963500321660567580) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 1004423674323501094) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138553297944732) (lf 8117450199120411656248) (lf 138553297944732) (lf 138553297944732)) (lf 3490079)) (node (node (lf 14161436819) (lf 1116992771199516712) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998013082) (lf 882780298318807048) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15638257831) (lf 3457393)) (node (node (lf 778273) (lf 138546787287092) (lf 778273) (lf 778273)) (node (lf 1613961) (lf 1098979471933243404) (lf 1613961) (lf 1613961)) (lf 112434676557187077582389332) (lf 119857706909736)) (node (node (lf 31338833174537) (lf 1099000913752653832) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135043605) (lf 9002812838871671652388) (lf 64327135043605) (lf 64327135043605)) (lf 16980599029) (lf 1008911880586788928))) (node (node (node (lf 1122437) (lf 8264979100320919928860) (lf 1122437) (lf 1122437)) (node (lf 3557072917) (lf 1004423675128807474) (lf 3557072917) (lf 3557072917)) (node (lf 12987084341976450662432) (lf 909834882774548548) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3277107)) (node (node (lf 1237127) (lf 138546787287080) (lf 1237127) (lf 1237127)) (node (lf 3557138461) (lf 8117315064743311228936) (lf 3557138461) (lf 3557138461)) (lf 1958123) (lf 3473791)) (node (node (lf 8191210140627507527822) (lf 8265006138411358617658) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738765) (lf 6567779561946705330196) (lf 6241738765) (lf 6241738765)) (lf 7986667575) (lf 95668451049518)) (node (node (lf 102815948431499) (lf 122609640030220) (lf 102815948431499) (lf 102815948431499)) (node (lf 66526963769431) (lf 9002956954059747770404) (lf 66526963769431) (lf 66526963769431)) (lf 2056439) (lf 136352529055828)))) (node (node (node (node (lf 1204363) (lf 79170474672144) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 860278799299035172) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 7748542329347709157414) (lf 1810525) (lf 1810525)) (lf 17249050849)) (node (node (lf 11745222795) (lf 9298167905236374257692) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 1004413780866187334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 1044956066809086040) (lf 1925283) (lf 1925283)) (lf 3408207)) (node (node (lf 1269787) (lf 837765192095268910) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 945837291111350284) (lf 581699) (lf 581699)) (lf 16040911023) (lf 89620666974236)) (node (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 909808494495481876) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554793) (lf 136352529055796))) (node (node (node (lf 4630814725) (lf 1116971880478834704) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 801731999512805414) (lf 1466419) (lf 1466419)) (node (lf 8389369941) (lf 7748515314347014651954) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 5570207763) (lf 102258474123304) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1098993770618060882) (lf 16711688377) (lf 16711688377)) (lf 1876165) (lf 3473761)) (node (node (lf 6241361933) (lf 105560632983604) (lf 6241361933) (lf 6241361933)) (node (lf 15503843527) (lf 1044926379994693644) (lf 15503843527) (lf 15503843527)) (lf 16443662515) (lf 89620667564060)) (node (node (lf 56628540203047) (lf 1004384089891045384) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327135158341) (lf 8560036937906308562980) (lf 64327135158341) (lf 64327135158341)) (lf 8255135803) (lf 1008908582051905594))) (node (node (node (lf 13355835527) (lf 837755296490618908) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864371) (lf 882810541734133802) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 8117477220718175928376) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 10182981046450943836164) (lf 1135009369000722472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362559517) (lf 6272631650169745866760) (lf 4362559517) (lf 4362559517)) (lf 16577781927) (lf 3195253)) (node (node (lf 1319067) (lf 1008926169741606964) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 107758045659148) (lf 1663051) (lf 1663051)) (lf 112434676557187076642734132) (lf 13087146024)) (node (node (lf 57728185999397) (lf 122606552645644) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038939215151126) (lf 9002839860469435924516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980549853) (lf 1116998271643877440))) (node (node (node (lf 5033271307) (lf 7600923335263932383260) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 1004411580903374904) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 8560235113882099269700) (lf 843877) (lf 843877)) (lf 3277117)) (node (node (lf 12282159239) (lf 1117015860944044072) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126495391788) (lf 9002812823478508863496) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 16040943819) (lf 89619861667856)) (node (node (lf 4362346513) (lf 927843783457488954) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 8560027921910960783380) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 95668451278894)) (node (node (lf 6862972516324592599178) (lf 122610311200780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1549304248956297300) (lf 8560280132286187012132) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 2023663) (lf 117660831318102)))) (node (node (node (node (lf 1597587) (lf 864770297587728400) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 1004403882979688484) (lf 16040452263) (lf 16040452263)) (node (lf 53332555816989) (lf 9002956955159259398182) (lf 53332555816989) (lf 53332555816989)) (lf 17248821441)) (node (node (lf 13892968591) (lf 819749693805658152) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813353) (lf 1099000917913403462) (lf 31339772813353) (lf 31339772813353)) (lf 1876069) (lf 3408215)) (node (node (lf 10537361547) (lf 837769590141796404) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 828752495148040204) (lf 1630403) (lf 1630403)) (lf 202317723713640) (lf 819744752848519196)) (node (node (lf 1466531) (lf 1117010363385823316) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 9002956945263654748180) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 141303956283577) (lf 878307492667850806))) (node (node (node (lf 11074183301) (lf 9150593946049359642640) (lf 11074183301) (lf 11074183301)) (node (lf 92487031319406406334308386) (lf 882810541465698342) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 139103322218715) (lf 9002920932959310135346) (lf 139103322218715) (lf 139103322218715)) (lf 3457297)) (node (node (lf 10134659219) (lf 117653515960360) (lf 10134659219) (lf 10134659219)) (node (lf 8254873651) (lf 134153237332056) (lf 8254873651) (lf 8254873651)) (lf 15369543845) (lf 3162467)) (node (node (lf 87971467575444) (lf 963883575726948404) (lf 87971467575444) (lf 87971467575444)) (node (lf 118211393151111) (lf 945849385739436044) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 95668450738216)) (node (node (lf 819750800901554310) (lf 1004400582565707784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672078421) (lf 8560054952304818077732) (lf 64327672078421) (lf 64327672078421)) (lf 16980598971) (lf 927847087293972544))) (node (node (node (lf 7305658333200028598407) (lf 981870486713958428) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 1099000916034355242) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 990893079266000952) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 10182981059645553156100) (lf 1008911876090232872) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389091381) (lf 738665111585325064) (lf 8389091381) (lf 8389091381)) (lf 66528037642281) (lf 3252619)) (node (node (lf 1826977) (lf 1135030259721961524) (lf 1826977) (lf 1826977)) (node (lf 58829174300683) (lf 945866977925742604) (lf 58829174300683) (lf 58829174300683)) (lf 136355885498596) (lf 864785697394393132)) (node (node (lf 32438747504683) (lf 105015306240012) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116066455) (lf 8117450188125295378468) (lf 135804116066455) (lf 135804116066455)) (lf 1007727) (lf 963883583041880142))) (node (node (node (lf 11476885643) (lf 864776897878818844) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 1098983324787834936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 1098986069003272260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 12416376981) (lf 864785690750517292) (lf 12416376981) (lf 12416376981)) (node (lf 516143) (lf 882780299661443080) (lf 516143) (lf 516143)) (lf 16913350884) (lf 878301992559493136)) (node (node (lf 10805813393) (lf 1135009369000935482) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 8117315071340380995604) (lf 13893198023) (lf 13893198023)) (lf 16577781943) (lf 107214597963828)) (node (node (lf 8633913991695749628042) (lf 1004392886789505044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357961242) (lf 7231889380094826070054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079) (lf 1117012567442522202))))))
set_option maxRecDepth 524288 in
private def p19049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349269cc3bb18e90ffe08d85b7072e0ffa69bc5bf059511be22a846e91e30fc41f688f085230c1407882909a6b1ad4370c6e30dc134ce26784e89a63086c0fc4d2f89721b7a696cb9518fe0ebc63c4d2b974e320c1dc8c949a530c5401a80db19ca0ca21d1c5410745349e08f813e9a4b11842be833b07cd348e50a8ab907722a52690c189021d0e8e06783a296ff0d541bf8340966b2dfc0998b349a3f11740c4861708e90b3618182cc9a3b055c0b0810a9a370e941cf80f507cd0cae0c484748087010c1954d19818a0e9268bcd111a292fae5f583b107522f725f5cbeb077a2f6a68ac0510389344e22f8461073d344626b84d30c05343e0f682ca8483065c1204d0d82fa042a4bec88f12fa0b5c4c74d0b864603141d14d098b7e0b32189c6190625341e19183a29a0b130c0248d0389c6019c36386378d5e18da5e9c5fb0bf22f4a680c0f1052d33fe0cd84cf038132be18081870625198e657866299fb023c10c42cf86060b3a67dc3030b7e0b3a67cc121028506c60cc84bd036133de25184e283cb065403a81e499eb145c289849c99e70f4c1fa4cf186aa0e141a04cef8bde17942d64ced81e60f92675c15702c2043203cc19500f207aa344c6af0d1112fe0ab8161022506be25f8043035d33a605b803304ea0eec65f8cbb9976036a323c6af0c8d339e0cf80ef018e0714246824c99cb1a2c324c6790c9120d626c883499c70c0430f818d0625338628682ff011e085a66fc50d0a41337622a860f08d9336e2dd86150c05336618f846308c20d0266bc59b0b46180a66ac22300fa027c1b24cd380f207a2335c6e50cd504560cc803f035d044608881590229334606783a684ff0bf413f4ccf87361a1257cc2f915f1332e18f8057013e0d020e1c19b00ba087c0e14cc98dda198a663c45508da04e4359864b8dd2192a662c0f30225330e65786948b7716ec2dc849c98c3066c0e14835833620d262fc3010625315625785a109d1314e08c8400986314342914c298a1a06d410c4c0d88aa05ec57c846d171319f435cc6bb0d712be60bd830c8d1b03c40c382b1022519162a080cf0499051e298849d0ae6157a0a2c14502ae051a31ac4a5034d18be263804f066518960c281128b5f072c0d285ab80ca194c1cdc6e70c69011602284ad18c10dde0248066808b12dc0228af9189a0e6c1bb8cd287a316bc2f385aa873700ac01483d118990dde1cd848709060ddc18b8c5306fe0d921bbccd1096a318c1cd804515f218bc34186250d1a121c24183768c5f127c243848306520f241db8ccf06cd0e6e0228af9096a318c24f80171692009425b8c4d062a18bc19486450736317a317c04515f22d2401280831852332c24f86890c5e195c25c8bd10c5707640d24045808a12dc626862b1852020c669464586e22d22315c4b917a2303425a8c63093e331c32b862f0d122d2425b8c4d062a30340228017096a318c24f836d06e2315462f83290737121c24283b71989011625a8c63008a12e45e8862b07363342315c489090e09d41308b89186200e40618020873712d463184870906330c32886250d3618ac01c8b4917120db41b883cf18aa317c1cd83668c57330c32a862b0c8a12e45e88037008a12d46318489090e00840598cc917120f3c06d4cd396920db462a4cc98cae18bc3448315096a318c24f80c518b20edc1944cc389722f4401b8191008a127c0d381a9198630a41028b48998f064413882030351303625c8cc6808b01146068cc797a200dc6684c0d808a12fc6638c4c808b01146648051181a064c25a8c63093e073413881a687a312fc5e84045802601140298c5307a2334625b8c4c87a3195c31786890ca2189434684c3062e12d4631849f090e1214199832907a20edc1d18c589987122424081cd19850dde1b2837706fe314c26180490661333e62f840318b133362c080fb0529332e1028cc989722f42663c0311691331662c84030749330e606821b0385040e08180fd02dd33061dd80b701b932fe254827503510fe62c080fb07c90e6e1fc840318b20c6c29580b7073532f606e8cbb8caa32e63648644996f16f42084cb58b8e0b2a05fc0c1017e05ba659c4630a320e2a64fc19f193d1a3e357868e9963178c29186eb195f1bb43654cad8c4a1a3232fc6e50cbd32ae25b832a8d8b03cc0b7469d8c561a72314c6290d8932a6271847b0a9d19be315866e994f12cc6514ca5863a0caa36fc199035d19b618e84bb065506ae0cc81aa8cb71b9432d46618cda1b7c3304ca3833206c24b3c4c509c52386055863f8d6e141e368863e81f303d407c80208a0b141c2418504919f03bc0768020906f16f40918410906b01740e246318a1a183c22b817908da1adc2b1c6310d9e14822aec0c304990aae2b184850ab90a8615082ab053a0aa446742a18542259c14f88e085430a8415688cc906720dc41a83ef1065328665083a9077a312a650cc4d0762316264fc0c30a6e093262bc15902c2050a624cc49189e0db462b4c4986de0dc46244c6582fa03c40894c33823e048c1b34bd3827604f40b74bc182b6058c0a14b1398ca09c45e941a583220692569cad304d2094c1328bce95a72b4c12e827117812b4e5eb825918652b1e02a805902dd00b61d583bd1739009e013802d004a00a4589402d804e2b4c0178ac6804f009c01680331591) (ReplayFast.packedGroup 6 0x33862bc86028ddb0d6433ec50f06f514ee29d86028c97143c10b44e389c618a4329463d8cfa1ae423742f59a1e050a09cc8651aca2584376882710ca021c17a896519c235f449c813905d6241a09cc61102e2231c68d863d0a0e192c33d82d7061a24bc14d82a30b7e07b449282cf031203c408b81389a3705c468d4d7d8dda209c432808702e2089448382e1125e0e3468d89430c76142c04886951af93666674850b1b230e344a14ce185ea25944b0882710ca021c0b8891d011e029c31d863d0a0e3324325867b19c207746c889390c220b5c186892f053633ec08b815702c204e609c8d9781a2043a6c8c91d12c2209c43286ed19c605c4043808f014e18ec66482ff118e30a46c84d958c4619440d442f592c2209c432808702e2181c6c9891d05ea0894176893885eb219417a89069b27023c2868ce88ddb209c432895d12c210cc04381710c1e357447086b700c2141c0538151011e1bb448e80d11b2624e417686e305d60b5c4b2829b120e24bc0f68d1d19f5364e0b880870866357435b8507014e023c48e81530d921ad433988e10c1e0894463890705ea148428f8965030e17840e981db062609f46c8c2b11249363e2fb82229b1b10d430483329b171adc36485070d623324047850d18621b3c0e980a89b1332dc3228d0883f313d40fc46c588c21b126c3c0e301c200826b1cd630a4135f62df837b06ae0d644ac843f1af9361632c868a9b0716dc1ac840086fb024c1be4d818b9210526bfc0f1052935f609684129af7056c0b4810c9af301446304d77899e31826bac4b9035935ce09184129ae305442eec50b06f514962fb83e68a3f14942ee851e9adf14c42af4d6d8c8219f24a6c42b129935ae01d86de9ad303c415c4d678d92148a68dc38d1a36029a36ac67f0da9359621c894c9ac7354c2374d61811a02a26abc3331aa71ae43694d518d2a18ea321c0a90c86148a34ec69d0d0d34c60b481129a5b357431f80a89a3702444a14d17807e12cc36f4d0f82462562326c0050c99340625684e899fb0fac4a648e191c23572674c0a70a42190e32186d499cf129c6a84cd5895a34ca669c0cf0a82093a663c10d197f001c00980e496ff0c845bf4ca98646346a629c4a1195118c620d8630981b066c6ab46f1860a3402377c19b1a2d1bb60ba8cc68dd70c8466a46e980e218922d7c0290b5d1b9e5cd8d2c8dcb181c66f46e385f2303236cc3031aa50ffe22b83fe8da3066c69846cf85fe33f235dc3071a1d1abe0788ce68d5b0644674468189da334a31ac45718a511b60198cbe88ab064431a430d85f20c3210bc2ff042d079e0ca81e683d706540f541e9832a07a2199c45508d90a0618b833284fb0bf414041b9832606e210cc2ff043109ee17e827c84870bf413d421585fe08520d3c191034d06a60c881a8832f065c121423f832e08fa1ccc31b07310cbe18b832e86630c5c19843fd88ae0ff2200c45708010dee22d837a8cff1a0433f46438d02190a0aac6bb02a91a6635d86988cf31aec35646418d76190232cc6790cb118e633c8638800b1abc00246c98da21b3a333c6d10ccd1a8637186a08d571ba435546938dd21a4a35fc6ed0d7d1aa637686a88d2b1bb434a46c38d921b62353c6c90d4d19de36486768d4b1b9c352464f8dca193a311c6e50c451a6e372869a8bc71bbc2f146c18de2178a35fc6eb0bc511fe360847e8c9f1afc23f464d8d8611fa0aac64f02a918b63268154800b18b400246278c4e0012311c6230009357e0208ca487af11641eb43d988b20f621bcc45b06f10df622d837c88cf1154233446988aa11a2016c3c5005932ae18e8caa9a87117c6a1446b82f611aa69bc3031a6d32de22f8cb686270c04189432b88ba0caa68ac19b1a29010e18e804299db11846764d098606342268cc3231a3135760bc8cdc95f3184c57c407989da01e2668c54119a118be18b862e996b0c0c65a4837888620da0d5c03f0355088e1838222835b06640d6438b88c60e2a0fbc19d03ed07ee0ce81fa83f306740fc440d88be10321b4c32106d10d8e190836286c30c841b0455d833e1572149c30505250a5e182829685330c1414c439f86460e7a168c30305a10b2e18182ca85930c0c16441c5833607120e0c19b0381071e0cd81c683fb06740fe4249833e0922126c19f04990e9e19183a687430c8c1d041bf833606fa1f4c46107d10f9e23083e687cb11841f24295860a0a52128c19f04a1092e0cf824a849f067c12741ff833a07fa1a0c31f06810d96190836486cf0c841b343a586460e921f0c46107c10f8e23083e288eb117423a441588be1052208c45f0821103e22f840e8827117c2094c33864230ca69fc31f1a7d34ee15a8d3a9a270c8c6894d5b897a04520d7c199035d0fe623083f88c8b067c3224ccd860a3332336c0410cd9356602a8c609aaf20d40e284cf06a9070e26c81c29aab00d41944ce599ca0ca2339c6e30ce5354e0f682c89aa3154c6a7c3291a9b1a2436d4d4b816a34a26a4c13f0246111a6a3c6470db535160c481129a8704ac65b4d4180a201741aa4d3f80ba13641a0409b8136025c0104329862a0ca269ec48f002a318269dc3050aee03c414a446b88aa184c2354d2782fa3434693806d00412e6e5cd83ad078e0f0c5c64b9b97360eec1db8b8e97372e6c1e78c7287470c8c1d14d2581e6)) (q (ReplayFast.packedGroup 6 0x69a27cc303060a2a4c48a8a62810713e404181fe947701a41828307147612040e04a538016329251dca5300d1138e25082631475115625284e308a9341625085891a0928ee2968a3a94a70c141838ca5000e06fa528c305060e136402e81c6948f0c141838cfe933f0f4c4cf4a3f85ae0bb44bf4a3b8b120f1c2a94a3586060c1c27a8cab001207fa2a8c6550d861542519c03301b5285e18183051403033c2a08250937713cc27f4931841a07e6181830703f1245629b824a91f70b5c49848678bae0aaa24fc13f0266095e42c885705b2219a12ac5890271077e2618cf680d30c0c1828257142e01a451a824b0c8a241c6cd8537148e28040ef8a5304021ab2116c1a90aa61b0c32a406984ae285c24f8305060e0c04116825f04aa280451d82b9020e26ec0148d9f00d236dc0d24069860e0c04034422d947e077e1828307045a2454181891f11f6077c0fc8a32947f08b41828303123e0af41068a3284af36946d38a35035e28fc1168a5304ae28046da8035079e294429682410ce2191c06d4da786060c1412582491b47121400586de94a3366c1318a3484af294c18183050602241c01f8dab146a1b7c12b84b31476292e6d482b8893f127c52984a9094e292a24fc49f142e12ac5288a3f0cda280224fc49f1b3b08440d64a5194a203446d74a519b3a294424f8d6b142e12ac1a88a3e9b3b12942518a4b942e06bc51f422d9b5a368c50b8db1149636cc0838a011b4e08b425284a91b39369e1e283c7147e294c25d8cb9807a3292116cdb11b66041c5008db51b46285c0198da701b632e432a81a9040236cc1838301015e08b26dac303060a02cc05a8249146936ce5258305060236c46d18a171b5a16146d3816b0606057418389bb021a00a44838a351b6629442d08a53095214b46da85530dba19640d48db7840208ba6dac3c3147e12c62588d5e9b67368c50b80290602369c18381d908aa01a632b863700d2028c1194db19b5a05ac2f6815d0bf616b41a981129b4736946d14daf82d605740864da39b5a369c2f685fb1b5616940b5815d0966368a6d6cda7060a0c0409c82b914760a9415388b89b57294c1828301007e1b7c2598a511b5204e415c858b147536a62f685fb0b49369e6cd8a351b4e096450b4da79b3628d42f683050bf60c046d28a5304c6095c5008a3b022a0ae427385a49b4b05ac0ae8d5b097a368e36f803b0219368601d84bd0dbd366e18183051b35367e0ec82611b3b29442d08a529b37092c1248907090a14dc0058a010dbe294c13a8a169b330c141838d9380a206fa6c8c2fb0b6a1afa6c2cd85034936361ce83e88a7714fc29d479589ba1e541aa467d812619f26c5c0f30219104609685c9082135f630d85a89acb186c6934d4d9ada0c32304c609083a0cca693c18308e9346e25583288bc31ad435b86e10d9216542f0851c9a1f142c29040c9819a03240b74d09886210cc20d889499fb10c4219842b11212596181812102dd258609082ce92bb35342a7479781d61e5a4acc90715a5255627a81fa929b048468449438a6e157a49cc1710c0e24be0438d9286eb1afc1ba463f8c7e029a10cc1210431247648e812704912476322891d049524960ba8d8c923b14fc208490781860922463c0fb07cd219607983e6904f0c8c190840e8f2f15bc13f479580c202a2359c6290d091a4e257855e8b8705f40a143d98d561aca17ac2b119c505366c28328827304e41c8814c843307b467d414d92c2257430781390432052c0a6817b127202bc114891d118e0a343468924851b143461486630a4108664b0895d0c1e04e410c886502fe0bd419986b70d921484285838f1285047608e811f0041086614689390c1e04e421983330dc61ac435b82eb19921b244838227123a231c2868c3103a208641c7809312850a36307813903160a344328229123a143429086d30d720ccc17ac41708360bd2146c60f08660ccc35b86c90452337c48e41538246050a09cc13902a6060c413828d02ee24e430f847502a60a340a5896102721104222895912ca181c3498d90851b054c14686050272060c4b0860712ca111423a428d82a6209c14680911b210a364138961051a241c0448d9902a50a3614683d9123a08943cb428d87b224741128939060e04e40a9818308ba11144b282d9125e048436c81ed059e17c42e18795011a05bc11180c7051a09323cac153027211144b283d9123a089449c844112b2258416c892f024207b416785c30be21b64183818308ba04fc061824d0d26250c04f816f051a088a349c50b06b21e521ecc69307b21e5e0a98139030624e467c892f05b2259430b84748f2b1484661837a8d431aac34b43d992c2209c047815302720f646c8469392c2209c047813902a6187c1c6894306560f66286844112b21bb434a83758d9614821abc12119f5054e4ae8795072608c404f8519120e25844a688270112183c0bc8d5d0d6a1acc35b86a10d26141c3648375014e14841ab81530bc20e2c196833512aa33f41ec479592ba258430781391a1e0c1c11288c712720e4c231809f1a361e544a686e28f2b315c0a2809f0f2e1e54151892502fa038c0708143023e008403683390376017a68dc7970f2a105c371829b054624940be80f102de047409d8d1d00de349a687c91d12ba2584307882702f2231c6c5894d1ab9) (ReplayFast.packedGroup 6 0x2a4a470c58b0362275a453c46108c6289a451c029008e340a450c26504b2298206ec5af0362037433689e681bb06c406e435d81ba279a1adc45f08c60d741ad89408c5706c431589d28da305e4470462b81ba37544f345af8362274a2c5c1b10972274a275c0470b5d06c66dc81b08373131402381d303710fee252862a85e3162c09c41b1933e0fec6ea84eb036200bc36841b1897222841048dcd145227e46ea820103622aac5508a310d0e0edc29586c31146154c178854e9147162451648a19baa12e46eb41b1894a128c2508a2303622a52368c023006234bc51144eb87f6267c27584b91baa228a0fec4f503f913ae6e6845d08be2b0c01789f9094a37542758a9515421a2c32c81a503ae07645408107139d13ae01789f9094a13ac550868b0cb229e2275c9f9094a06444508dd50bd617e45428a891bbe299418c80bd0a5e09846e786510cd6193c0cb84eb09da0aec52c820d0da229040e688a6914337544fc85f302ce36740618a0b1142084410682cf11460644252802f152e194432b868915422a1454a8a891bbe296418c852b09da193a550c32906da2a841db8aae952f00bc25281a514f2075c0e68a811b62295253cc2711b9d289e26284c31153286469f8a249143375445081ab1147288c1b68a26914327e46ea88a3114222a40e681d9020e26f2454ca0b1baa22a2505c537036d22a62f585f9114f1694453446b82f6184c1868b8908d5229e23088a708ba22ac45683ef15160db455248a193f205b42f585f9052e327c2d38a790bd6057c0eb889f115a0a9462f88a0914736746ea8a0b1146075c4548a7994ea0db453c48a98be6059c14182cf120d228e01784a508c2117c0d288a9114e195c34488a315422a141cb83289147117c454846306b2228a505c5eb02be086c4aa8011037e0a0c62f822e933f371c1fd444b827e112a1fdc15f02ce282c1fd8a13028228544fc85eb08ba17e450885a50b120efc6f089a7083e223a1fdcdd314160fec1b789f9155e2a5c4cf858915492a5e2f585f90b49267e5578dcd15420ecc5528dcd154211841a1899f152d377e2308463098a130c541ca411a7e2a0a1fdcdd3141627e42f585f90b4a377c5428a95151616241df8de107f6378e6e68a889bc3117c4d24ddf86e2374a6eec46108c6293469f8a9a9bb311842318a551a7e2a7a6e9caa91baa376a527ca4f1a7e2a72505ca0b0cda374c6ec8ddb86da2a326ecc36f1ba5375e1048a229ba72aa41b88a84941737240af816708be284c5058141141a0fec6e98889075228426e9c1371425373e252802f0351351e29b8cd98186093a11ec4ab047933062958d471981014e0298cd895230d3c08649f9952227e2561c5d7088d2aae2eb8dce9523374c5618dc71baa2a446dc836d1555375625b8d5e9b8f11740af816708be371a6e9cdb906de2aaa6e8c537049d373e22e845f088d3676230845f1b81351e6a385548c97024c32541b1807e06c20efc17503be0cca6b3c16d02be04324eec6110a1605dc09ac13506191b1e3078d5d03bf354c29141359ace19ea06ec9f9094627cc06e81351b3a372c0ef858513ba0ca434586591ab6275c0d386c704b22782363c4b51285077e4f980dd1b9604d46ce89f90946077c363868913ba0ca26e5c3ab1b7f37344f74d9d93f236fc6ad89e313ae076408389b493bb00dc6ad89d6826b03744f989f90bd617e44fe85a50b1204e41388dca81bb27cc4fc85eb0bf2274c06e89fd0b4a1624139813881bb274c4fc89f3078a00d42518329096a1a2c32c86491b9e36744eb826f01ba08f409a8201040627dc4ee85d709ea14026e7c46108be02cc05b80b513de27842a083a69b9b118422f8dc49b97275c25cc4b90229372629a8d129b8f04fc2244dc5818a0e826e1c4b91b3937061918cd09b7f075c0ed89d7136a36f601d8d2e9b7727a469f89d89b73117c231896789e60d820efc4a308c2118c0ef89e91a7e259c4ec4db78c2e11146934db5912210744444d358b9204b416745939a6a164a6d9c04f0371138610484e09b630a0c1244dad84e208240d44dab8b7a103265ec4f50a0513861378133197a06a218dc4f306c902ee2c484e080e70c6c05d80730c4527d6223812308a127b6091841493bf05f409f43318986012419849db8506071248fc13301b90c5607983e2847b00dc0d441ef805e00a4567412983de04a416441f9817a09640cb823d0351064e4ef8259032627c41de83ab13ea27b429a81b6832700dc25581f90352194418a81931262276a11ec66b0ca106de2eb84b50ac1064e034819306060c1418389231252246411e81b683f3080410181f913b5035632b864701a9245e48b891f1b4b06d445b4cbb86060c14180891f12420b5c42a446d88da369c4ea4a5185c625b234ec3290d3a0e624e8c0b314a111b64f289b313a201a401b8a17032627b46d2891513f609d465d846c922b0c0c18289149b4b0c1c1808db699770eec05b8cba836f06dc0f1864e93670c141818906804b26cc01580249367270c01889b2948f14d46834a3b857a295a034c069148e28ea55bc49303fd294605b8303060a285c1288537156d009601289e4841f083c0fc462d8ce618b251dc069147629426cfc48b09fd366e24984fe8d9f337c33186ce9a970f3c6a54a5194a236641aa4a4b860a0c045254a93829a))) (q (q (ReplayFast.packedGroup 6 0x7e2375cd13195103e62bc80f8832711b40c9424188320902270c02f09c11b3e28686ce8dc7366437746b5860e1baa359c3c30c7d161e264858688ef05e423b469d89463552340c0930dd9046e08d8d828ce30bfc61443fb80520fea0f7c03703dd19be2bc8d8c8ca706246624195832a1a0201dc03b194d193e068858a8c8f117c41b40d58776035231fc4a7065103e624d849901f2008419e83e68c1302fc07245a78b02231a2c6c4c90996180a0f6c1ed1a69161e27784ad0939015e02b816e8a230f241e78ba489db356c08a84b31495064e0c989e48987344456381c4898314ec127447f85a60b5c430447b8a22127223bc08f0c7e3572204c6130dc50fd60c6861f08e90fce040840906cd0d7e30a85a48503060462f427d8a161b1a13bc3af078e0f1423b8a9484830fac1ff83d908d1035e0bc860881ab00cc13a8cc0809b09d41318a1a8007000c025c4bb0cda05b40af8cb90219000e26e8003036227cc02584dd000616bc6e6858b03620d7c251805313c227bc4eb8dcb0a5e02f41e980370d39012e26e80030b5e162c0d8835f04ee327c14189f30946010c4eb89e31b9600dc0eb858f06521acc67b400380060354013835f0946012c53680b51a52097c6d08a2c809703541af8027094636746d08ab3145a02dc1378d28800709dc06a806106be009c02984a3006a0ca434386a70d1619243418cad01a202bc00183d3009636841208dc9145229a405a825f1a51012e0b6815f021d000e01380d100a6010c14083f507e6000c026804b0b1a161c2c780d702ea10cc0b6846102be1b8c19986b50d6e19cc283827d015220ac41782b1021d0da647383ef11d10d7e0b6815f06be0344086836908ef3724544436986be009c05b8da11446129401984e113cd0d7e545805309ba162c2d78a231b9a2a241e98053065a13741aa8a8b0bd611842fc84dd020e16b453a858f03ae23ca1adcdb511150cc610582ce85e3096c1378a1a848317cc0b38537050609341258013048109de4ec8277148236e41b68a4484ef27640b6815f09ba06c40688a90848306fc10dc21b059d009e23b82f1006612940c8802700a60c5c021846108be118c1ad8a41152a09d41dd8a89064633441d08d1314ca02cc00b8013091a149c2498369150a0cc44e28d1504ee3184120866f08fe086c2768a5886b70bc42528191004e034402983170086118422f8463079e348c52a832319a20e846898a710166005c009848d0a4e124c12f8369155e0d6c120827703890cc62528191062e01245198651195a188c327835f06610d6e337835b08fd0bc601382f108ee11ec51183cf146111ee068846108be13041e7847b1a451306230845f151211ee1d08da31a2511de17880271b922a246e483c515650bc601383b9075e2a2a013c4b71972014c230845f035e009c52983a0804f009c4e483af1395009e068802705e228a41d78a2c85e312940ec83770736194c1378a3284db118423188a880a713740298a7884d711842318a8283d30a0c15c405380a603560688d6680a70d240f48a251146014c24684dd094a06c4135826f0066082409980d5035109ae230845f016602dc1d389c683d3014c2408d6a80a717ac2fc84dd00a607a4524847713d209ac512858b1b4237642d3826d05e109ae0f48a4908ee27a413284dd14f207a45248d9d138e11dc4f4803303ae12940d386570c8e377405b83af01b507a60298a4300a205b42fc823703d20a540e241e980a6290c68a8d7904d607a45128da11bb2098c11b8d3b1bba368409c85891bb107a613584a504be084c521821b14b6228c019820500ea06a4328865f0cd607a423e867084d7137454b404389ba130426284c30086267c4de805304d6162c453847b04b2292223dc4c1098a130c4cf89bd00a609ac23b8a3d13d111de029847a84d71314261899f137a010c2608a4304d6229c6b58da1090a3764136826313d2276c524426b84be09ac524847713d1267e030816d02be267c533c0d10219276e5218283049a004c4ed499f89ba267a524c46108c6292251ec04309ba162c13288a68087130c26280431bb928ce0ec81a6944f004c0e2467184ee0a0c53380b50481010e26184c50086289c6ec447b948611de02889da8087130c26280431b92271a021ca93097629dc23d84770086229a23bc4c5098626f453b847709ba00a40ec81a70cae191c31b8067000628cc33685ae88f728f426184c508f6130426e83451486345402889db04ee06bc53388a7017a0904338864714662a5e08385ae9527377c53b84c3098a137453c8477016e34a253bc4c3098a29dc5498dd894ef130c26284dd075a0f1c53b89c69527130c26284dd1b92271c1d78a78947b130c26284dd147a29e60d888a294ef37342d74a4994ce34fc51c4a3d82da057c6cb49c788c2118c5248d3f153126f62308463138e34fc4de4a278a8a130c26285eb0bf213742d282551bb927a6230846314ee34fc51e499f836227e426284c3114711842318dba8cb706c44fc846108c6196c26284c31b75196e06e81b113fa23842d780dd0bd617e432d82830aba123468a85a508c6118469f81b113f227a44cf81d9005234144f9465b91c216bc0d889f9020e228a319c65b0c65267e4cf89ca93a707340ec89bc914712944ec89f3136a07342c488a2933f09c412a4941806e) (ReplayFast.packedGroup 6 0x96c0998856834b0c1c180822e807701a40e781d1138600ec54740b7841628ea013c0390c1204ec0814005800a0e6c5464005800a06bc517400594de27dc0178377139a00141a981d6800b0ddc4e6845f08c60e6c546800515520d842418cb8800b0ddc4e6839b151a00142528350800b27dc03b8377139a0e6c5468345153a0c5c0178a6f0322069432b8627016e00140278623004e0d461a889f88c4f0d440d84623816e13821cdc9f706da0e6a1bbc377073736e4554437786ee2b1425489f7005e29bc1cd81d7069a376a1cdc07706320e6c0178a6f032206941b68651151a188c05b834d03610dde1bb839b88c2118c0238049149d0dde4fb802f14de06446dc8aa9063201dc1b68a8d0cda284c05b834d0686189c0eb8a9d07360dda537c20913ed02de05b80b514dd075e4fc81d703b2073453d89cd01b22b1455a8bb1004e09d4116858915792ec60838a12956b14b42958a6f94de367455a4baf896e26ea34fc2b718bd145e355869e82ff0c1c28b8602825705fc0a141278256049a5d5c0f302fa04325d4c4b509fd172609685c905992e9615b8cae824f049c0104019803212725cec12d1b0117062e085c509392e4e24585029713101c1d283a10af22192035c06b0c492df630d832a958f0c142bb8602838f2b1c0e34b738afa0f9a2a6c53b0495131e1e984c6845b12a411645498a921fc4404854b0f3115262a687ef0a921e222a6c5470a992d6629e85390c050fa62bc86030a7a0fa259dc4cf038914ce29985310c0518f6309817b0c792cde2b985710939290e27d8a42965b1104195427f82ee09fa58ecc5918c60edc6264b11856a1bc213fcd4d015108ee11d827e961313945844b0d8b7a16e42f7835f0ab6231c19d85ba9613139c2dd466389be182c0478c310cc619c200cc01906cd2bee2ac835e95e715d41f34a4189aa180a0a0cceb0281267e30d8474930f038c0708307013605bc08f8d8692d7066c11146ef9b1e0a6234cc2df05d225b233ec423072e3252085c0f1021519e6240848b0a0103ee07d85a707f21364377464b830e0c4a06fc64b0cfa1a6433440d9800627e2000c0df0002036228ec4ad091613c466b84e8884f083465e41df8c1e077a0a8c3590a16181c21385b30a3a1b4c33c8699080205441bd484385b2210a43bc87712d60b8c4c348e3908a238c17188d091330b6444c450f879e053206ac4a901a90df6287837c8d6700ac359482f8b7a267a347c581105d136626c868e8cdf03d4337428d85fe0a3244dc89b14812bc663d8b6706da32324e3c9c707f12bbe3738b9b078a0eac5cf4aed807a32aa4d1c4290866268a575caaf02662b9a1ddc3bb16a92b46568820304122cea573cb7316fa07345c94aaf96662c840e68b588373137c0dc417382e61b5211ecaaf047a07640e58c2689a7134c0e045218c1e355c29046d58daa0c32376cceb0dd916ae25280490b552b8e5868aed039a2b7a570c4d1070a146a56dc17b02ea211236ac6d514912b5e1d783c119292b561e383bf075a2e72568cbbb040e2c82565c2bd03f12b0e6a1831a955f2bbc57081cd16212aae59681cb166d237e46f8ac9040e2b5a552c4b70a29237e550820511bd2a8656581cd15a12a6659681d3163908f65fb81d31769053611e84ab006e0532549c4a717f5076e5f381d31761075605b83b91a5107260ea81c915c62b540e88ada8393076c0eb81c915e1076e5498afa83ab2a640ed81cf03aa2eda54cca99175e074c5ea4a9983b2072c6074a93839a2baa262c4c51507073422a4a798056339a032c1d300c929d60e58a7491bf2bcc0e68ae691ab237c42482d711a929de53b81d303b22eaa53bcbbf0396300a53ac0470b5700a42d581a694d30eac1e18b0894b700d41e78ce6946715045194a5981920e82529cb9d076e2e42186c611061929263088520930b354c28f463d8c7a2be2453c60f1ac5226e18f831d06a921ce44d82d905da21ca44dc89b05ae2612441c4d1114d13de2f48475087e13da418c16102d2021446744f789ee0e041b0481f90620bcc40f467585ba0b7c44146678cce19d2522c4ef09fd21ee20e887a88df05ec2374a4389fa1272519c0cf0749204e40982e905da2032409c81305ce20a2451c33900bd17f62ff85fd018e228a4b8c4d1068124de29b824c90ff28cc49b897105ba21fa51ec481147926564ca887f05c625c243ac2d305ce0ba443a4a4199e213441aa4a3d8906146a2c9c5690b2528ce4f4886305ae24b24f4c2e705a621c24f1c4f706c9276e03f816e8b270fc42c949c781f6271c14c48fd891a124c28d484f909e213416b88fc909f0b9c169884e81ef0a5414980f718c127660cd819f0525132626484e88a2b13bc281447b8a2a11ea4e3c19f0646150424e49bd81e20ad431245938c1a152c2158592918f0f9c46383e08d4301ec0fd411b82361a84340454d8a9a04e22c9c59308cd267e2218d7291cf183423743d781f60a62075c0eb07ad18ce2f485f70b49131e31984c68373182c0dc48c781ea0e92454c413081a049c68348a7866a146a451c0cb02dd20de096812507490fee01483fb009216aa417c0fb052d131e2638db2905701640e246ef99a60a62347c05d18c119765c98511175118ce32e868f0c5d06e628e85950dc21b32032c02b008e06e431980648ddb05fc09f41f98a5e)) (q (ReplayFast.packedGroup 6 0xee464940df8c860e3c2da87db06420c8c06f86070f99037e36887c10fa216d43ed80a90eda106c1ac868102361a5c34a87ad0d561ac42ed872506ae077406f45db8c6a176c19946d18722190e05482328c0f2e7432387250f5a0b743c245e382f2029a2dac5cd06ed116e21f82fc815302a411389d088b3182c048850b09be190a18ac31f0646116422d83150fbd16ce54c81d91555159e2b388030c1e201a2b3c60b0c1a20022b1c179114d09f60c08312815309f405442fd86420c8c6d5427d844a27420a8c3ab16bd02a6054874a81af02441b685dd1986343a054c7d501ae1f6c05489250f820c7418f8321064609f41aa84dd09da054430d87cd165a2e7439282e30f5909f6492839281af2494190832301ae1f342de840d087e0e4a06bc0a90faa1c1c49287c1063a0c7c06b87d106aa13742b1827c81af1c1c18e83210646347c3e284450e4a0d640438b5f16c20eac5a940a98faa1c1c49287c10122018406b87db05fa1f342b387d11b6e1c940b88359015235442ee456785fa1f340bc80a90a0e1adc6ae856388321f1217ec321064620bc2de8725081a105c21f87d105f7021c36840d78faa24943e0850b08b60c7c19083230c0e0bf43e68b9d0f5a0bec2da856301ae178c3ec85650ace21943e445638c0e158a17ec7d5124a1f04303850b0b660bf42b180d685fb1f543ec84df02a1035e3038061124a1f04285845b064627dc20f80d70f920ad43cf82fd0ade178a492c51913e1035e3038323083e1f2422c80610642142c06b87d108ba0d4c3568cef0b5a2b1c2b28d0f0f3e1b2c36482fd1b22178c3d685b3173a1f3206bc09102f202a428386b71aba035c49284170f9a209c39249f786420c8c2f285e90c3618544f887d10fb61f040bc80910152141c35b8d5d01ae105c20687cc93e30c7c190809f071527960ad822293b7324463d83b71931271e18f83230629209e09188268ec31cb408bc1170fd20f6668f8376822f170c09187e70ec21c3408b87c513a208944e341178b86058c3b0870d02461f9c09087b30b6e045c3098179063e0c843f6841b07b11d862e181230fce04843d985b702c6045c18f832113b61d8420d822b0f8a05ec30987ed07b30f643ee838b0a1214824edc20113a3121c24a8502938f1dc431887ec932b027c659498384e22f224bac53d073d25960be896491f70bb406a487581aa21d447d420592ea09c4102497592ea2de412e8b6e92eb096c1398bce928317542e8860292630dfc18d492f85620a42444c41b086610ac444492186e20db4553491589de13c4301432989560ca2479c33b0b02271a473c8c307e222f244cc6150b5921c64ca889910e20bb44c1489985ae2262067c2d1019e0fe2356c5f70bd216b22adc5590ab612720ebc4150746075a194c0371b0a0ca2335c15b021d025e1838097010205ba30ec2f312e9171e1f883eb11e5155662583ad18a113865ca83bf1721127e3138b63076e2da2241cd4f0aa90e7618f833b01ea0f941ce849c88fb12ac4a0446d8bae2ea220fc0f30aea0f92199c175083e0cca153c2a712410fee0bc88e687af03c4415400199ca0002168c58107ad042e0c3810a84af07c42e382d0847f073c119420f96b20e92102c26f04b22e1a0ffc577162107e62178408814b35b405241eb82e224ba0e7c61d174904ce24184930ac1020e0ec83fa80eb05740b28083141e04fc03a813313e101d603a8cbb00d20c1c42881b5108101d603a8083141e096c48a8a6a81ab095c43a867510d501d60418a0f157e09cc0e785cd03d628ac0418a0f157e09cc03a803b060605740b289f1027e04cc42b80d51562285c5358a35057a29720f5c075035e00ea0e7c083141e0c0c0ae81650602127c4f8408380ea375401d40758106283c4f8832502ba059409f8075026629ac48a8a17157e2e6c139885a80eb01d41078a5d057a020c50789f1060605740b2813f039d020e25c8075810628ac0ff8a6b006e12ac4f8823f040a096410481a90ca219ac32f8075057a07ac0fc807908fa2ac455181970a6a100c05983a4847f0dc455d408381062afa102c93114b9079625684fe810728ac4f881ff14d6098401b8303060e082405586510cbe19ac0f28a5d01060db455141e580d20c0c15e823f1b4a07920ffca171562138455f832508da0c0c1828307120e092c1248a0f0926005c0ff8a5d040a1ab2270ca1715620c9423684ab060615146a38a0f13a20ee427049d588c233824e6c60719d1233624284fe87bf0f7c1a040ab895236b2052c0a5029602aa1ecc41b06b20ccc1ec84008cf319e4680418b8c3a062c62f42158a1a06d4466821493871204246856092d726146ae491782c204fa0fbc1230886050a03dc1f700f6276a466c66704f508fe29682bd047d232e51e8a448327064c4ea468f89462a4a313c3ab07862d92311c4ad09fe13e6245848309d113b6247848709d10e6e248848909d10dde24a848709fd0d460ce896a84f3169c26c868e83af15dc14a41d18aee1bc205bc11d027d00ee01d8a2100d20c0c1828307016e074412c891683a302dc0d282bd041a295a05bc1a5040200ec5108303060a298c27c8a01120e2a1c3568a06807708441808da714c601a405b8a7304f20c0c182803b1196233416a889e816f13b45038da714c60c0c0ae8165034a02dc09f89e5039f) (ReplayFast.packedGroup 6 0x123c19187a7038a0a7c0fd8c5b17da307408381cb160d07ee18e8323077a2fac6508c11020e072c57e411780363594413831d0646045c1f5802d0ffa0e5c5c683c118e9045e00d811682a305440fd801b104e126424383230abe045c1f688030ffe347c40485490cf9054600d815107b21fd217cc3a917190a4e2aa83c30756317203cc52f00f108de0be813f02c2043a0fdc3eb07de1fba0a8c7e507e21fe206bc1cf01be0b9c3c4401b85f2006c0a880d703f61fa41f68803046e175c31386070c5609743c74237846e34ec3d383210646111c5ce87b904721e3a0fdc15107de0fac06b8417090e125419184ff03f60c5414941fb82a20fbc06b81fa862b191c1bc42bf89da200a0eec2ed0d010746307850b03a1035e1bb81510722116c1c681dd01ae19fc388870b06b2175c18a41dd83ba0afc3ee40d7810e035a0eec15103ba0d6415f87e6862b0c541908323072e0f0c6454315863a0c7c19083230b610afe2eb860683bb0c7c190832316ba0f4c5af4151938e05420e8c6c10d720cca0a8c1510fea07443978db706ed07460a887f50fee0e4438781d1071a1f7a0e8c171010e142c04889cd014e1fec31d845b0d2a1fcc1ac85dc82a31f941f887f902a20afc39741518fca0fc43fc801b046e34ec3d08321064605445ce87b504721e2a0a8c46503a2111a00dc9c700360544397837703a31f9424c8db70fea0fc43fc81cf01be007c3c582e505a61d8c3da8219129a0c5412641518036035c190832303a205441f583ed088e200c4028b9d039e184c3dc415183a2006c06b81dd0fe205443f7461385b2037a0e8c01b01ae18d40e841dd87de1fa20e8c3210036035c149882f082e0de41f588030ffa0e5c0e780df1002184c1ac87e1071e1c4c0bb8321105e1ff41ac87e1124a1dd4047850d0c22126400f8ce90d9e1b541b681b3053607740e8824c8c270c741908323187a31b45af83c3141618aa1bcc7ef0fd21f9c0e780df0c2605ec3f68cdd0d621adc34a86a90d92190c33087dd1ae20de2330c0df02f61fb466e86b70a0e0c7418f8925071e1dc4386850d011e1e54363464386b21f744928cdf0ee10a4e39a83eb0e59035e18e832106460ddc6db845b0e5a1cc41f683970e7a0e441c681cf0dea1ce439480df06b2184463680d716bd05460e780df05d21e2200dc643052605441f685850cc2006a33fc3910e19198609882e701be338c24c801f090e003c072855f0562093410246438526054431ac3ef09db0fb43f441518526271c0a887f507e21f920a8c31d06420c8c27687fb08b61fcc3f28391071a1c3c3ef808706b205445a944ed89da0e4438744ed8fee24e417680a90ee50a4e4e382930ff20afe34082e70f150a4e2768131003e0c7400783230526037c17682e7057d006e00d8391010e1c32315c31d06420c8c645836d18f1189e18e831f07560eb41e98c6a8c0f0c74191862716aa0eb45ad42bf8f1203943cc85d715dd0a4e0988499003e003c67185db01ca0a4c158824c85270a4c13782be8bb7073c09c44ed938e13b40fdc13106420c8c2ed87ef039e037c16b81fb0f65176e098832106460fac40181cf01be0b5c0fd87b889db04c419083230ff2073c06f82d70f6a07ee5ce84488037006c24a831d064613b41e98b2716aa053410082eb040602a40fd8b3e89db006c24a831d063e2d44591814d0406080417584ed167916c663683d318cd11de104814c87fb021c23b437988020ff42ef83d306f111a661f8b4306da30ea15fc31f06462f1c1e98bc485270c7c1918b8307a62e020eec31d063e0c8c61b83d31869065e0b386028323127c5ab40bd8aee0a4a03cc0bd057a065c330807882070484164409385f2024a03bc191005e01dc6ca40938b62176c243849509fe0c7419084450126175c2ea82bf04e21e240ee8103020e0a0215fc31d06420afc63f410381be175c6db84170126018403a87890f1e0d4c0ee817b08d2034409d86b70c5601c408185071ac21bea2d8c5b10bb6007c00780e503ba1e242dac27104de2e8a2d8c499063a0c840db84448a4723ec43a444595e21114637836f16ad13b605481fa88df09c463f444586d60dc45b043159a7a07fa17cc487001e1b7a15fcb6906da323a14ec5ef0bca16a2049c31f063a0d54049829d01be063430f869f09d90a7604982bf0536351407882f90e8a0a743a142f981e20aa4151877e857f024c1c68315138e111430882f906120e4418f831d06aa13744e884ed046611bc2da870b0e1e1bfc285856f0a4632c436685b10ce61e5c11b82bf0d761c0a2dac177061a16d433d45db863a0c845ee856797c60db45944445863e0c741aa89d10126181c06f84ed08de2df424c801f0f26093424a820d03ca111469b89e888df03c415a8d4481270c7c18e83550c6a024c400861308de1af433f8af90eae0aa43c94093863e0c741aa84dd13a2176c2b3838f0456089c3f080df09da34f43a987750126184461886cb199219c40ff87a68acf190c30885670d03073c06f46438bb61c4c32183090e260c7c18e835509ba08cc3a989250fc22774154878e8c870c7c18e835509ba02a406f87750a1a023c3a985230d963324338868d0f4d176e18f831d06aa183c2ed846f0c6b037c303c1cf09d9176e18f831d06aa13744c245b58d92147a0eec31d06462e6c63f811b9746)))) (q (q (q (ReplayFast.packedGroup 6 0x34dc053828d1b6e052c0538a490d96332410b830b02f6053c17f819f03361edc3d282c301e20a642b2837482a7023c05e819d0456067c69b87470e920b4c3a041499b6e1f3a074c19f03360a6c148879d053e1e0a069c2910545023e1d7808f014e067c0ce80bd1a6e1c043dd874706661e6c33181cf0f79023e05e801d075e09f4069808f0eaa03a419987a881d3029c0cf81990336124411c81b5175a09c41378c0b16f6315460481d9020e2ba2047c3af017a007413e80d3014e067c0cc819b0922023c37b83330dfa08e40da8bad04e2302c62a81751811023e053801d017a0ebc0c081f701a6023c19987a30c6236dc3d2408f801e029c047849b0922122424b8019017a007413e829b0472054c0a480e90e9e18c46db875081d308e405382ff033e06640c7819b033a06d43388a3717fa2eb460386650cd2078c0f082c10346068418c867302aa09ec07480e70ada15ac3264149814e023c05e801d04fa0a6c0a48215036a19c43338242842b073c3ac41538ad208540a980a708ae198c3a74215814e16dc16182150e9d054e2b4860b014e143417f86bf0d96337a069c0a70df21e441d7874106661df433185da803b067c0ce80bd1a6e034c39081530332007438e82050bae1c741698723031a0dda069c19f033a02f469b80d307521c0416e86f8803b007400680e487530ea40ce822b017a067c69b840e81a7034c05183ae881f103c22d87aa881f0b5c24340d3814e02f40a9861701a60b743c88741066610945d286630271034e05e819f033a34dc06983330f35034e05e819f033a34dc3a38781014e00740cc819b001a06d43d880e501a62db412c8b7a82a7067c0ce80bd1a6e10bc0a9819f033a02f469b87bb0e6e0b743c8417589be073c38a4153875205d4207822b014e143429084170c1e10cc20d86f302a61c5a207c40f07521f3c3e98175014e143421d8520890f0b743c1442f8f6e10bc399440f833a02f40cf8d37090e103c3904487833a02f40cf8d3705ae116e173878082eb05ec0bc81750e4608ac379443b88661c8a1d4c19f033a02f469b83a8885f0b743c644258e3e0b743be440f85a61c721ecc0f105310ebe05382130465054e053808f051a0ebc0a983330e3d054e0c08152875f1e8c199c19f033624ba05ec489092e13fa053c333014e089c11480bd07b21d7c1d787aa87b30f6416a82e50f010f663ae82d30eb50ebe16d878287530ea41d7875d05de1c821d7c2db05ba1c621d4c75b0f020b8438e42a38e820a8c3be435181e62bca053c3330752029c1c94323812209fa186c177061902f60cf819d05920b2c0b185f106a1029e1998369044a0e441d4819f0912125c0cd819d09fe34dc6db80a706460ebc37987370e461c5c0bb850b0daa0a6c15782a30e7602f438f43af810e1c1416b870086471c240438726814f067c0ce8489092e13fc69b83a9014e1c9c3df82d70f5d029e0cf819d0912125c27f8d37075e185c0cd8491014e0a6c1ec8323081e31542ec84750be22792207c19903360ffe2d98aa115910c8e244849709fe126c00e800d0bae10fc65283a50646127c0cc819b16662b3c0e58b2087b30a6c244849709fe126c00e800d020e347c2eb843f194a0e9408d83238fd61cac3e1850b02e5029e244849709fe067c0ce8d37093600740cc819b001a029c68f85d7087e329456983a506a61e1c24f8aae814f067c0cc8489033612440e484dd09d202f41ec80a70fa60a8c3d440a78a3e1b4c32083230e0a1c8c0488171014d0c8e151832287b306640cd8b31163e072c56643af8e921c5c16b87468753027c28c83508737145c1ff43978a1629221b4c489092e140a199c36906650de62de85d886670ccc3b5877b06f20bb438d43798ef60ccc3b5837905b21da21bcc19f033a040a1bbc49b0912267c2af436986661dac0cf819d1a6e1da4169876486670da419987690936067c24483770eca1ddc39f81cf05621de41cd876709be08e42af8c4686ef1d94199876905ba0b7c38d827d0ef50da63b281cf0ede152c3bc4333833e0674081871b0eca34dc179877a86471e6c16b871e8643144c111431d89be0c7218fc51913c50c760bd850b01d50c560e981d917650bf64788368857f15cc26d411b97361b9c577811a83f70f0c1d68c7483bf0efc1de83a918f10776212843b085e26b20a8c2e3127504d620a840f0b7a114208bc11705d20b9c4484117929e0bb442d40eb8c2204d200fc56f003d037e6248b4a81af17bc2ec40938c1607aa00fc39701d5006e28681de802b0b2416581570bca317a007c093138e006c06f8b7d01ae003c0a88804801f035c00d80df16fa1fa400a8735003e003c17e87fd084a045a0a8c01b01be2df406b801503ba1cd206fc01b07b2035c15f80de81af037c1f583ef0fde037c1f580150e5a037c1f580d6826316fc2ec40df8fca0054397801b02621fd41fa818908ea037c30b82ed0ff504c600a872f003e003c217811781ca006c18e8323015300b45c883af18e900560a8801b1aca00543fa88270fe61f9420c80a90f421d343c5829f022e0adc20480de822f006c18e832318b60eac62740a98e9a07fc69e80a90f160aa42044015803635944138131022e1d8400d8487063a003c19183eb0ffa1e3c1cb87530dbe005415a81ff1a7a02a41548ca118b500563a9801b002a) (ReplayFast.packedGroup 6 0x16840cf8029069a07d403984a9029a0ccc11685530db61b7431b8659034e072c100826b0092018a0a6c5850b4201cc25480290016346c0a6868704021b0c2ab85cd0a0901ce0058a9500e605320fac27703ea2a5450a83ab1b9a2ae20fac27707860eb46f18a08833f03740058a3107be067c4ff8dcd14520eb453c84b11445067e06e83df0016296c1a68a228007161406e800b02da17ac0af85f913f21694021800306f6067c53388e0833f00a422a4063856e018c051823482f3129c13140e782da057c08940dd87fa359a05cc48d0abd013600589c519ce273a015c0291a36333c023400b8016013405c802b04de2a5a015cdc30056096c50d853706ba06dc00240b9805612bc005804d0b42370c12d894305e2041c501404d8056370c005825b009a26e44df826f0a6e26d418481b080cf06c44f9404d809a00ac6b380d101b901360158dc30016096c2d084af009a250c50d404d805601340e584af0016168412d89431a6628e2026c02b095e002c2d0825b009a250c536404d8056002c2d082528057370c005819f005628c41378a151582019c0398107139e013405c834d152902e61d5832880e708041018a5f095a32f2026c02b1b8628c4033826f142a096c538800b0be6059c0e5804d14a9019e13781b113f9011e01480470396019a015cdc30016096c13882731436196c6e1827103ea288c13989ff04b6286c0058a2d01721a0c65680731432133c1418d15005502e600586b3020e26e2039cdc304e228b40cf802b06960984512402b84e2370c4dc802b033d01361418cff0436241a015c27103ea288c01583b704b6286c4d7852b009a002c0ff845d08c2114c4eb8a2d0d661a0c3458687195a1a6c31c86a7066209b450c8457009233cc14187e312d20e64197899d00e6018c2b480b901ce02440bc862c8663098421741f584e209cc4ff89d7096206c20cfcdc3009a28a41388ab8809b0e546e48dcd0099002e0ff800b150209c41398a1f07522812005c1ff04b629840b685f9033e03640d98297193e10040ff825b14c214dc2fc816d033e03640d98297049a002c12584bd03ea328a0cfc16d02be067c08741f58be6059c198419f895e07fc12d8a610a6e067c30085f302da17ac0b385f9193e351c0fa829684b707fc12e825b04b2109421d83af1409109650a8a31084a193a21dc8e10b420d744338004885f0d1c51244259a2e28c21d4cd170b150a7e2d08295895e1a4c24684e884a7117423083a905fa082e2e388f683ff094c0ff829509661b7c005829f0be6059c0d6820b059e37446ad826714050a7e13481ff052a345c1338a14852b07fc133858a83eb07d44a141ff885e0a6c0b6815f0bf207fc0d98297087507fe217829b01b212bc200842f053618042f9816d0bd6059c2fc842513b20a5414b85371286351c0fac29f02aa07fc0fa82ce88af28a41e9826c88771094087442f84ca09a451844258536327c45082531435103e6a081c484c7098c6a54401880209bc1328a048803287c13389fe87fb345c32740bb808602ea130c3d30c5d013622f8461009a37041308a0c87bf14ac2968a291b3a286a1d7cd5b143d0ea622e846105fa23b21cdc88707de223a1bdc1b313a6074c4dc4377836227ba019c03315050dd61f789aa86e71adc28385e284c32ae413a8a28809b013450a89ff04c2280a026c04d14e2097c518436989261214281435d86d236e41ae837286d30dac1b789e706bb0d346dc836906de0d746dc836906de0dd41a789b486eb0dd46ea85ae86eb03440308d6686d30da41b9ca8506e227aa1b4c16d02be0d3c4f58a6703610d6654d834315150cce295852d1512367453241ff856a15dc0ff85ad099e35e4630811118ca32fa18ec24f0531046608c835906e61a4434a86a906f6177c200427b895600dc1db848281eb09ec07a83e286331a1c34286c30c52314a185c5750b510c262d0869285ff10cc1fe42c3895e158202bc05b00ad0b0627384e502a904b60968d888547347409f429f8366344426780d8813b0274010429182fa245a146c1791a5909ee1f085a70af20932121c491099e133411dc05f004108e62688a40803f0e6c00f400f801e156a10bc00f1485085600785c0824f003c09340b7801e02da08ec00f023907ee0078b0883ef003c58641e3801e2cda0f0c00f130d06e600788308347003c23d41a1801e161a0ccc00f1b0d065e0078cf4831f003c66d4147801e051a0bdc00f0b7505d600788ce8043003c0104155801e12720a9c165032d053e157831c82970efc0fd41498612148a073c0e7047502ae26a83de805f00bc055412b89561a3a085c2b1021501ae077806a814f15c457d409b801e084c053809a81d310e44d140d383b216aa05ec3c715ad023e1698674803b0274451401986d2023c0cf819d017a34dc1158153029200643dd81550fa5006600e80bd003220bc11580a70a1a034c07483910255034e053850d033e066c36a829b0552034a095c6d50f9e1f2c20d85208033003c05e801d0936122424b849118660064221812a8293029c047822b029e1f4c286815301d2052c0cf819b0292183c146879d05a203c40ff82990f8e1f5c2b283ef03710526047822b003a052405e414f814e05d4286814e82eb067c0ce80bd1a6e1eec0aac2d30f21053e185814b02a6007405e819d033e)) (q (ReplayFast.packedGroup 6 0x7c613782711715049609281f0878f0ef41e3428f88c20a3c270446198f631fc1e68b8e878f0f0c1e343b588c2118c17482ed10c10ab6138825d17950aa61548859055a22021a5c3b5069631e2231c93505e621f2230c89713260b9c4af445f822e11764c882f310f1116e2a0883719a5115e6858414845b098c007822c83e300640f882ce8817102c0144455819600a2229c45508a50b7622b845b126a0b744b7445b88fe0b9c495445790fa11fc437445591c60bb416b88d688a7212c4218844848f10e421e89a883e307c412382cc82a30544493444b822e24ca21dc08f0c39020e64b8bf1190e020c58543339a560ccc69c81d4886b01cc0c74331866200ca1ebc5fd049107d61eb818500aa07d46304053833617bc1468052885f078c1d485cf0065054e0918152855f061405681fe85530aa41578138872b13640e4431595c60c5461181cb17e5054e0b2815302420e52212c425085e244c1f6890e885f10bc1f58910884b2434212890a80cf01a4033442f87e210961f78908807300640a181450072047220cc2e110b10e8e0058202840f237c53b82070b650bae1d1811a858f0b1c065825085ab0b54175885688270b3c092821b0595080e2098b4104062ca2209c20704122ef2205c1270101100600b831a854310cc215884682cf059c5b9815480af0a8402b43fd88322252153c05b01e60d020edc1db15b9015e02b8139055e0a9a1f4c43308110f9e1468d7e87bf05a4335439d87b600ca07cc0f9073a19ba1eec4ad0a050f5605d8c5487a7182c2ca43c7851e2e9a1dcc5f70bd216a21d7c5fb02d60f9a1d4c1e30b490e9e21a887a8733031c10d4395833e172a000c00106810e2e06e8d0684d70cd413542fd802e0282005c2fd00150dee02a81be86ef2eac2c14367851a00ca1aec067038903d632280f486b3262c20d898c86970f2c0ea433383aa0f3c695433193aa15f40aa432f879e2da2194c83910420b7c416432587ba00a218ccb670b1e2daa18bc3b9079e2d92184c0731a0d0bc658a8b1b076e2c5a152cb490b122d32147c3c5078e0f04641428d8afe15ec0aa427b842a049c209416f82de003a13bc5990b3e00ca13ac4f502a909b65ee8b7507962fc2135c3f5072502d60d98069016a0a3c0cf8154848f091c0aa426383c6012a130c5d301b5096e1c5839284ab12dc28142538b120f0c18c86b2834323f40d04239810a0082116c5fb0bda16a210dc0b5049904be205815280ef16f4097404f862e013c03b420f824a0082040c08106cd082e25689ba83ff0c14078802883eb061404a802880b3185c21f847480ab016402a802883c30f9c5798d6e83ab07540f08b9f07922e320f0c3b107662e520eaca53174d074613a850e838f0d241f34057854222d409c82a51171000600080568363000411c41a78002153204bc001012d067e0008914831f0004107417f800225920bcc001128101ee000807a82df00040bf40278002009a0b6c00114b1059e00083e882bf000426040e78002078206ec00116b1036e000853281b300040e340d380021472068c001158d03260008608817f000426140bb8002163205ac0010a7501ce00080c880cf0004688405380021b8a026c00119ad012e000818e806b000405f40338002180a014c00102dd002e10588ec800b048c22185c28007078c2d4400180020014001800b06a627e425180291566075403340298002373450880051b923674560817914d90006014805300960f4c00085af036236fa000c00500a6012c1e98001009a00d44fc800b0d3a1a1c3618073016a28c42c48032816b00140058476806b27e46e480d901a228a2000c9f900a6012c1ea83d3000a0c94001858b04ee1a7434586870d0a1924361862900e6368400283250b1609dc01a89f9001617ac2fc85a500022ae46ce8a71016a036a000c005064a09dc01a84a300161174229845f08c6162452d80bb0a52149c06989b11332269c4d281d10001034e002832504ee00d4005846108be0e9c059891e80e727bc6e48d9d13fa138c4f040538052000c1a489f900a60134068807314490346002800b039a11f2039c9f90006002c2f585f91b42169412a8a9e8097000c025835308ba1184026899c809701cc001800b08c201c4411804b12a501ce005846108c624fa026c005064a07d41d582771b920dda002c005069e000a002c0051515012e001806106ba012a002c00503ea2a54199800300c2002c1ae85eb08ba11842fc8463005227e42d284a10b12154c4d389990dae01c431488330176012e048828c800b012c4f38005036200a61a98002800b0d7400280d108ba057c0b3845f0051010e295827a80670f7c52d40298bae112a001c0e7000600a422e8463072500a64e580dd145a002c051802915160d641a680d313f100a605189cb01ba28b4014800b08c2118c19284ab14ea293469f8355099e315456089f3005e195c3448d1b076e0f3c5598dcd1421000e0738003009a273c0cf80dd1372002c2c285a113f203640d3804308aa00cc01b89b71baa2712026c16d02be04342a28dcd139214ac1d680731baa03744dc89c5006e0132039cdcd13920eb403941a781ba27e41bd80d88007039c001819f801604e4039800b08ba11840a6c3f107da2542039c00b08ba1184031c94907de2512024c48509d1000e2c2800b0006) (ReplayFast.packedGroup 6 0xf4c1e1859087970ecc2e883bb8776092c47e81a687770b3c209816311fa03421d9c36f089e34d4125438382e221da1c0c3a1071610fc465426f84de09c458d8ae706da2e62127c36f049e113a1bac36d17d10cbe46288c3102a22bc17f884086472bac431885110aa198c40641e581a60792156c2ad17f20964622427f84fe09744c1427f988609645fa408189e60202016c019069202bc13f82b10059093e69a824e863b145c41a8994805b00641a480af005a09fe119810100de042403681cd860e0e4c0e6899484f72644191899a83c321e413f8810805b041c016404f876631ca016c2251b260c44187830106a602bc1a48019056e0404037806d072600b40e6804f10ce12d40f080b3812a1112027c0190602089405b8393039a0844100827b089210d42e8812709fa13ec014841502ce0e2404a838b016603d41758c7d182631a45ee8b5718de129402742eb865e0db45cb83cf191d09ee09c844501ea239c1f883cb09be256a0e6c4f30706102a07ac91910b6252c4a482ff104100b61808311044a0c3c05b83930032083410880f509fa13ec0b382eb10ce157c4a1848d01b614d41c082e504f6111418e800b005a073418b80e916690bae180820505d61764098853f04950bae32280190892174469a8127034e0e0420a413785d6081207ac22504220aac21a820501ea04da18fc919117a252c4918663104104de10282eb062e04dc17981b2862f223c446886910a6204433188468377253c48c885b129624e4410409789e61ad404b831e836726841ba89a8826f16d4594813717e101de431896305c624b2009c1bb01e2039c68640118382019c2df81b300d207040df837b00ce0044009807685af22dc42082d711710bc6178831707762d6a290c28d0de10cbe1978b18885f204c40f880e87d7236423588e887d3211c46c83e911d10cce2ba8af3118e05ac199429385262c72189c13907da22fa11dc0dd073d083e419820f10760fb441f420f87e20fac41e414d88920e2c09a4095827205340314085810a06e411d408b812a338c107408981160224408418b880a00ca032c06517e50346063824c812b14ac035818b012a0f4425a8cef0d5a0c4c29180190a0a10bc30a84f501a10256189822f012a14ac31280f3001603c4189852100ae0112290c52b0a46140425f85210a06122c0fa452b862608d2294c28d037a1bc2020c04101910c4e0c383130a091496153835483170f742568525137a01ac59d85010a42062a292c1cf0469148e0ae816b022514060ad8d30899f22fc09c83ef1185025604a81a5022212fc280806b0c4a07d407884811abe303204ac111012a06ac0e44095812a133c25f81a503ea14062808234812b14041ee8235045e025427385208a03073c08885010356061c346811301de0724606882b09160952280c1870a01018e03181388a0313e425683130a010346068845c8a4332f428a82228a3b022c044880a80cb2b7c5ee8bb30112019228bc519013e088a285c0330362160a0c5c18b0461117611a822f015a088a152c2a5169d05660ac831304690f8e25a83690abd0f7627c83dc80ab01546bb404b8b3a165c025418b831608ba161c3f9106a0f841f184d71055012e02580db0585114e063824e886b1144216cd49028907ce0f982ca841f0e4411a41f3859a07cc10742f988a621c428584df05f10ff6445898d05ae25e20eec1dd085a0ff21e0c92b05b2257a17cc43512e60b8c4cb425f822e117449940a998822e8412f8bf0805b00b405483c105f10f1e1e3828e89330ef41df849886470c8c41c451398262f740e68c7c8a2313ec27e84aa8a0f087c14c44838a0e120c52889908a1f25bc16f89928a17114c43884df10e503ae4a580eb1265023e047814912d9141e51f848289df067c0f244ed81d2222a274c48b1a2a0c82268c49509a210ba271c27109c3096461d44db97c209745e1436389f60d8a261cbe117ba0eb45ed4499982a32140e68be088fb30e46398c6f00f230aa22ac153027d10d64398880879b174c2e783668697236431e88e8818f031c22a4333842a00ca0eac33303aa0f341a5436b8c36185c15540df9892037c24c836b168d04be0978434879719741e5847c898312d42ac80190582068c21744bd91fa036a259cc550c32173c05d413382662ea2068c0d106b912ae0538197085d128e1828577033d12762408d9e8937141430a84590b49059e2928166893331245a243cb8cba14441e58c9c892f18542ec43af875e0cc21b3c30506cd1256053821686c713f4217427793c60d941b185c504ed12462218144858b034c1ee4251858a2adc128448f8bde17942d24049891a01221d8c3b11925122646988d905b223ba243c995072510be30a842e890721b444882d910f111fe2f785f109b511f664283cd1901116625a85d3033e140a0b8c17108b10e662408b9286df124c466431d84de09645c242e585ca0c745ef836f16410c761b5836d16550b965928bd906e22f9216ac0f1063902de00c80b681cf05f407342478866091a163c2c7109d014e2f38052858f0b9416a41fb82d60e620fbc1fb03ed04c630c8130806f00dc68d40ab8a7e0b1a02dc05b0155019e0d9806688f7182c2f04477815e0c52231c8f30b4d03360668b8881f7160407d414182fa0502069c4ef01a5118667e82471115))) (q (q (ReplayFast.packedGroup 6 0x6400e805f028a060c0a18cf9023e03041fa8db71a4e359408185e7057206641b78d4105a9007e45a88b7117e2304210801e824709641388af703b2311a081c6230c36166c23a815d09dd017e00e83f500be00b4106818916fa11d415c85e50bd203c4086810303d2048c167816304460e441194123831211d430b836f19b1040e0c484750c2e0fd424182cb059217940ab847481f309240d3824b018e0e2447e40e981ba342a02fc01d07ea083402f8109009f013c0a5405f80be0074106818916fa11d42f282cb01d2025e07c82f9012e0ef41df8c8481f30be464b8c9d07863202074cb7d0c45025e64d83c918f9023e21b84390842225202fcd1f003b00b402f80f902a6040c047801d06de078200ec1451366030c62b820d0212006414d83570c8e057c1ac81e902fa038c0a1811d03f60af457c867b0d920074169897b072e25da047c20d02a603e402f81df011e0834081810902a603e402f80e9111234d42de891d196e350c20682850506055c04b831b071e08ca074c88b01d20ff2081c15301f2017c106814f020605f40a18123048607dc150894f083a251a121c019029e0514071817d0286047408f80e11782315c02f802d09fa13ec16b81e3092e0d7c121817a85af0ae4146829919aa350215ec41b128d07ee0fd894885431a644c882d312fd053e0a980f908c2084407c815303be09fc02f820d1a6e0ff415088890b7a125c2ec85e7029d077e4a4843310b5054e07c820d02a60424027c1df057a0f2402742bd83be0ec463f415384220af415f817d0286048c0a942bd84fe0ef41df84e117c1057e30a849706ae17c40af41f783ee143c17482d31301053e2198879111a223c1cd814f10ca0cd444241bb911213b207cc05f005a0834108829b01f2054415681bb08be051462b8bc103c205fc4838489056a0a0c024823c83770a6c0a882ad02120b640dd81e9057a002c11e804903c20b5c0fd41e182fa07820ddc2b50c2a06ec24b42d7853607a415e839b05ce0b5a16cc41f07f20ae20fdc98d03f60b4c1ab8978826303cc1f285e702610b5e4c783ef13110af65858bf107d6072c6104151926610244a440f98032052c0a88145018a05f40718143023e048c68c83a10926121429c80f883ef0f0449a402f985e32642358c41005e0af42a3897282a308340a5827b00be08440fb810901aa0524156815083ef052c00c820d0422080414d85cd05ae0424156802f07e204e424b85bd03ee25d2017cb67185e2fc464c846b188200bc15e86550cee0bda16bc20d029609ec02f82dc84f734d4519827a8297276c0a58c830756325215fc42b0872218213dc2cb059214f441b426f821234dc16e426b884210e4449424f912e108c44940e99a6a03a2123c4df08f5091618e839283f72634173888a837717c42fa85bf034d045e28b8392811f023c1da81171a6a0e9c4c841b797c22c040e58c1483672bfc60981cb17b9019e0338354826317bc2fb833080bf0894188822b061e0c0401680190422073c02f8139038e0ac40da813109fa17642f785b902f616f40a981b3037613641aa41b3899a3494375809513b5054e215842112ad04c631181530375017e0e78225062208ac187802d04220ac402f85d9026216e42de824b040a0ab413f8d1903be06cc66a8d41037d06ce07f8019072600740748317026f050c08f819880cf0cdc1c9405f85620c041b7862302a607ac10280ff00be09fc0dd800b04d60d5202fc019026e019c0d981b702862f0408f819900be0cfc1c941b7847a091c18b41b3847a06cc16f8431036e33e44bc41eb8aba0934076810c8213042451941e1828a33e466c41b59246252448c88bd129620840da860f0d9d071e47380ce837706ec18a415383820dec0df84d309ae12346758153197d06ee24c823c836f0bcc18b41978aba07ec086413791de0bcc16f831719f2234a033c27f00ce0c52084cd3519a5019e0e0837b0156019a067c8c511862054457850d0ac503365728bfb03a62ee2050cae504ba2b62016c0a1005a042425a836b08ea06dc2eb8d9a816f0c042cc83f5033e11b2052c933129e0b6449440a1820e0424037806d016e01c4080802d00c2006414d80a10466033c052811b019a0ad409c838d026e065c27e84fb0c2e347c2e8828d0a0e0d9a0cbc13706de10bc0cb887f05ae05241c180d4832f20dc36c4137946607b466940cd860e042400c82b90c8a186c5be834906a60334319848f017e1b6415f8495024f05240a880d4814b24cc410894b10b60c3404380a4819f01c40508233060e041c084806f00da02dc080802d00320834108829b040a049c15a8283050e025c06784fd09f6347c0bc84630a1213240cb8137048a06ec42388d902e623aa0ddc97d04de21fc26f8b7704e62fea067c20d0466084410281bb089e093c0f680cf026e023a0ddc51700c211d430285e9038e088c09b808d04f60bcc0f0412780e208cc1838107021201bc03680b70032083415c8b7d07660d4c28840a1820e0424037806d016e01c4080802d00320834108829b06020c4411282b1039e0fd41c68d9306a60d241e582050272028427e84fb087e059c18f811b073e23f411d40a1816e0f2c1028019089e06ec69a8127023600a403b80a10c16005c1c088650aca0c8c40a88af03d62102191c60b0646137c28f86cd0dc2) (ReplayFast.packedGroup 6 0x1ce039810282770f0c1e28b9906da2c6a09bc4291359049e414880d05c62072091c5cf07a903ae1f7807c819f04e41238225019d03a615f81de81bb006409b814081af0dcc23340938272246c430895b0126209206accbf01920bf407240d39742074464c40cd88e2067c27f40bb911209ac0dd40b184be016c13d81d48143085c0bd8542813f058c0ad813e813b0e1c1aa407d90ba021c411405f82be2f82011c023024609740508bad03a62f3202dc12701aa052421d404d899e033a01dc099013900de26d815f04ba2f341298ad8805b212440c88f51166024c47b40258bce035a00ec233043e0f6415c400f803a00dc2d0802d02660d5425a8019042213ec2eb85cf0ab2003c268833b066e00ec0c9802512422b0c4b34037803a12d42af8049055613ec0168019006e0c04112826115c20d5201bc4b50abe0aac4a18531096a0ae41e680f10532087c119838f11f900c62eb8d1e804b0e7c68384011151008e09180cc803b027c016820d004a0c1c11282b9003a008c41a80310c360d1c24e85a50c6615d466582228063083441a8227044a01e2011c1e506a90076012809f044a0ae41138307042600740168019041a084414d84fd09f6174425582c103c6013410f82210a32008c6db8392805703ec08640238a12149c26e85cd0b0a08041c98465031210fc27b834706a205b42a183d7057633ec67580c9004600c402d80b100560fdc35186a70d4a197c34386d7006e06dc2a784790952079c5dd4037831e00dc0af402b8366063c2b38b0f0056309202dc05f00b601d4261827118f230542638c6a80eb066424f405b80b611bc261406794d20eac1e1806680bf017c03a84c304e206da03ac49f0756060c1b6815280bf06cc02dc49f03060db41388c8e8063016c01888b9108205cc462405b926603ac0bb8820806300c4261814f036d00c61938030804b009404f801d005a08341088201072211c41c6847304660c0402d84411b6e259c0f2849d06de232c1aa81cf065a07040cb82a7021a03a402f8075034e0ffc091813b06da076a02fc13900be0c7a02dc025072208cc0e78025072208cc180801d00b612b468084c90352188a02dc09f041a00740128473072208cc180838d08e20f2c0168019042208041aa832d09b2016c24e836f1196113c1538d35021a32fc074834101a602ec27983f3126201f436240bb80ea02ea069c329062e062c0d3407584fe01d427184c28177017c097405b89fa13ec2e88ae101a606c4198805b198e0d02033cc1f03962fba012c067003a006405d84ad0b460d1c2cd84e5004a03740f2820b088e0dbc522815d0bea27b41998d0b08a903760128067017613942cd83470b4612b400e801909f61744221821701ba05940ae85ff027e0ebc4d98dc50a85037600c8067017600742e880dd009904ee0db825d038501d61e1818304b230fc1b68b42804b019c05d84e50b3600742c2802d0032114422485cd0ba2085c293813b009a05740b5803b00ea009408689b30a86100c09e83c3031f18fc253895c827b2ab41b689fa8277006406ec1a1071e08fa05dc01d00ce00b400c83550c6636a41b18451093a27d40e78233071e277c05682a701f5019e04f801d05720c0418880671a0207942e880ba80cf00b4033809f057208ac00e8393061e0c041aa84d9070a0e1c1bf833501ba10d407f80fa81bb027c15c822b003a0e4c188830f060200b410682110402110c1ab813b047603e409e81b5040a03fc5e94067813e0ae4188822b061e0c0400e802d041a084422884490ba2004469a80f9029613ec1c9801904020d54033833515c20dfc10b80dd027a03d418b827f0016083c0c5c08707fd04f602f827f0016048c0ca84c28277006410684fd0ba2110c0bc83570712068c07c816d0a8503ee09e813b0051034e2e881790362146a04fc305003a006404f84ad01a607941468179056a1322058c8d911ca205c4ee88ea813f007410680b1044a089c04f8473071a11c4182802d00320d54078810d01f634fc0c5849d06de332c1a086ef03fe32fc090845283170c1427e84fb0ba236dc1468033197e25c207dc30505b207dc062821f0316063a04fc305072601e404f851905160a240bc845113ea05f401440b1860a00740168019041a07641598577046603ec1c8838f0162078425680d309ca07940d0826283c30d541af849d13ea00020ecc01d03b207841c881ee83ef0b44084c10907f107be17a823281f703ec13d83f883c327d415882af04650766182802d003213f427d85d10baa0a340198ae109920d520e1caf5180a072c5e141a9899605e20d3c8eb116223bc472837d19861b92074cd19080a0e74074418b831634fa0a9cb030396305a0a7c4a90aa206a203cc1170465017e0a984c308fa07bc02f814f034e31e46388c3b00f230b20d3c3ad18ee16242624153893e054c0ccc3c307560db46454153893e0db464483b7191d011e1c98339070e0dfc11c40318306127c01881a90ca2195c1b6865f0c6e054c0238a691609062e41a828b0586070c0c54195878603320c1c5670786057e1ba8b2e82a7054c1e18b3906da306a0a9cc19032a30020a7cc0518222b2c5ff414b81763402097c13910b6208448c8093129504ae0ef81508207040c2fb83db0715040e0cf8ae1071604bc192405f825612a42528c84803b)) (q (ReplayFast.packedGroup 6 0x160088005093a0dbc00f800f017a028425b830109fe0ac4009861f033e2bb41bb401f8422001424e8011003e08dc6ea8027803208dc0718ce3041a009c07e806d01ce08ca013cd450252082c0dc401f802200141b7801f046e0384071813902fa127400c820d005a0c0414082250bce179431181c712c2336407b81c1039201b401c802107260264013402d8022001411b80e302fa0064016803b8286047403684be805b08346ea80e101c605f411983070136188c0138046803f05f400c8ad3002a3364061855d01c604840ff803b0725005600a826504d2099c5bc401583e22f5c1398b708027060421640058022001400780bd014206041488a90800b08440088db702fa005410c830704fa13f427d85cd0032001400f823701c603846ea809b005e00b40098056805f05f40798cc500da039a016c09502da010a00fc019046e2564009c52101e2004c02880e6802b004413e823280230844106802f003e005425b801106de13fc522802d01420c440aa8153040a089409c80930536030409c812700ee033c1fd402d802a12dc00884ff09e229145d7862306de1274108802f044a007c6ea802d065e2b4c052834f021500b61a7813f1ab20722008c02f003e00443254015842208340178225003e003c02f836f00c6014c016807d002a34d42ae844d04f2370402788b1102e23ac17f884680fb3364569832e80a7018c02f862306de12740078211041a00bc112801f030e317c2f385e500a635e4378855d05963364569807c80c7017c1b7849d001e0844106802f044a0c0400f818718be179c2f280870222043c030816908a6018a043c1870602005416781631a3a03446bc86f080fb04e4049812701d201dc26f896a80c70814228809680bf003c325802e80a70e541aa4047897e011a017c211003e00bc02f806307262b4c0298621093a006410682330a2e0c1c28c807d144e086a03ecad30c42127405a84b708a202c2031c01f00a604e4311802f041a016c21783b51a6a0524226812b00fa021c15480f480a708cc02f801f005e0444036806f09fa13ec183820d00c62b4c1c985190a2e1abc029810f02f2055c67d8cd3196e329405d80c51625018e106802f0222018427e84fb00c62bb404bc20101d2025c1e380d2812f216c4a4894b05f62082031c307003217542e8811906ba01e202fcdd50466007c017805f041a018c04b827b0526097a031c05f01aa007c017801909f613f41468305019a14841f3848d009215046a0821f01860fe40bc80e500de2dfc06f405f81aa007c0178019041a017c1b784510212342c027825e80bf0c1427d84fd019a0a3429083e7091a01246a0821f018615040bc83f9009e03940378b7f088a017c03140d58466007c06a8057005e0dbc311855d15a604e4152805b085e0ed40f68d09010e03d6204885881ab173400f802f00ae083400c8cbf01aa157410b8ad31a4a0254685804281ab12340e28078812f188c22880970905033627d84fd0a52085a062c26904ca2fe45f08371165d017e134826500bd03061f880f4808f0064023835480872f446318c4d00863162052c24d024a092a03ec3190549007e00f836f093a062403e830119c60fd417a800f014212dc1a78d8b0b06033203ec01f0c4606241b7849d003202f403e85e7025e01bc6de80c5071a2bb41a4886501f217b40728d0b01aa030c060804f0db22b4c052412f82223754094c189071a016203ec0bd003e188c0c4836f093a0cac1c6807d00de031600c80c501f3043c0b4816b01e205d4068812900b50316072844f0186172402d407d8222375402cc5250225007e30b80c5031a338c1fa8059001e02841c6834f09fa003c6528007060217440a58211041a08941588ceb1b160d741e580f9059204e4097801f07fe0c541f6807c803f0c4c00f40c582b613ec30b838d1a3e10fc1b085d1017a13f400c820d042205745698dd5197e0314061823301ca0c1c08c806f0296086c098889a82b7056c27d8617071a347c21f83610ba204e405e8019041a08cc183814b054a05746ea80c505262084043885a818b03146e280e500de194a0aecd21022201bc0dc403f807e03220adcd1f0ba202f427e84fb0c2e006402b8233023303c41468367043e0a5a084c109199900466e1801081d7031c1244011817a0ac405e8225041a061c30c84fb01420c0400c800f096e03e400880f31b160d140b3401180220d3407540f9840a2bb40ad80f881d704e4049832f15da0c5407583fe8123024408c414f91060f8209bc43d026d02f6017820d001e12dc0a78a4509fe13c40c480bd0c36128c1198aed1baa0c1c6758d7b017e088a05ec02f001e12dc6af8ca5007a35a405e414f805e003c25b8d5f194a00f40c48d7b19d6053c0ff82b882b733ac67d402f801e00bc5d7834307262654119415382a6092a0aac4f1060632d42098153860a0a1c0cf402f805e08ca050cdd5001d00be18384fb041a084400c800f096e0e4c1a6834300f214642558153004a07a415c8865037a00bc050412b883610cc42f402f801e375410281451a6e080414d812b012a03a4017826e82a705e414582b8829f12dc00c84fb0c2a0d341d440bd83120432047c08f017a2b545d341499192210417688b8827f0d0c12d413d88fe055201cc1810071040e138825908d1034e14780d304d9) (q (ReplayFast.packedGroup 6 0x4600d8dd50002006c07080e301fe0e4414d818506aa003c0d580ad02fe00a407d811f01ba008419e801d056208a4008807b0085007600080ff02fe0ae411781fd0a0a0da400f86ee80371bb4000400580160d2a000c005034a0002002c0af030a00040b580051b5e044c258800e801b0a7c0894005815e00140c2800102d6044c1a1800e800b00046d78dd506a900060578001000a022a004c3d111321582002c00107220e3c002801b069a061408980f10a02331425f81110192002400682270456007427284e7034200c41b7804b08a20c2400a804f0895007602484f900ae0c241b281350892037a00dc38f072200042808185022603c466284bf02220104064805906aa0024115848b091a13541b28309026a112406f805707a222644e14005800214040c2803f02210006000834d015e00040c28005015a0102002c01b056e0e440028001030a362c0868ceb01da0c4402e825507c61414012819e80230044030401b815a00040028185008233ac00d839903e9006e0268aa508b900161158001030a00140b1804119d500160c28001035e02b40ff82b9005203bc11381bf01da1b14020820101460e441c78343003607ac32280eb126e029c0288451000a020c047825e803706bc14d801b0976291c2cf84bd194a00ec0048277026a02ec224823d11aa0fa456d840900a5006e00c8633091e0b341b1805a800302bc00782c500010046212847680030d541c78391001e0a6c0c2805f000203fc65f80ad019200a4004801105620adc1148311181a011c282839912aa0c6c1f180730b9a0d046768025082e006c1038203006e007200dc0610046006a008c1850192002407f8029006a32fc02f8355053614141cc836906360d0416c845b07b620dc1d28459080e00b40084061913a229444f88ab0b2622b2000c185001e0e3c1cc800080bf06ac0d68481000101762288255096e14542ea84f302990046008805e80a7236c468824111b900860cd805d004101462288410803704e4426890511f2240c44e84df003500e60888d17022a120402c402d805a00e2023c185056208a4188804701560eea026c4b7084d011e01480c700a500ee00c82cd04ae04f2003c003000e0adc11a4007800e000c11a4007800600cc00980070bae0fd4158803a8087081c1d1403b800612d4118803d06d200ea01ec4b5017100ee2078051022d00ce0018504803b239c09c4007860212cc33c400580c2010a001c003000a0c44007801d006619b425b82250602084465282ab000e00f42eb84fb024605141fa82ab0bae250c00c855f028e123429a826118c2053c01d80bb19d632da01dc23d009a002c05440338602166405b8133033e13041c9401d800a073c0094005800600ec00284b5055613ec2e785d304660c1c4a18019028e007401940058076000c2cc859f000900ee05e8002806313ec131402f89e608b44dd402782fa038c01d40038006009c0e7864b0555009e00184b5041a00bc1558031004e157a017c003096a006401784fb0ba6078c002402f8266000a013c5d304660c1c06d821f00f1001600c8133046613ec2e7816e800700140e780050032009c27d84fd0c2a000a013c027046600145be83d109ce26ec1a38486804f08cc00283d1041600641b782c1041a009c031811107be13a2013c3d10416139c1b7849d00323754017861b004e0c2c2278353097e011a017c451088e27d4017804680c70a742bb81091afa114422389f50522075a030c433026d014e03f825080a3067413a4047842a115a021c35b03ba093a00ac0150aba2b4a016c2ef058e0b6c4354017872626541184013800a14142e683690026005c0d583dd00ee37543258231020e0ac410983550aba20d40218d1f071a00b420b8d1912ce011c029805100c20ffc104808900ce130a030c8bd1082205445d88c10a3a01d40484051862a014445e4053913a206c0c5884c808f09fc0118036808701dc00285050c960ac400b810707ba18646ea8355106a08c41808369008e0e4c02185d1066a0dfc0594051832208240324037820600da021c307000a0da400b855d01fe04140d58013073214141aa8393066a146404e85170b0600a40bc807f055a07f409680ba802f004c002850507ba010c09c805100ee0c0430c8187056208c40298d1f071a00b42e88017096e2bb412a8cbd19d635ec05f8320802f259c6ba839906d2006400080611a2a01bc0368063023619141d281f3002e07f403e808102762b44575884c81030bac289407d9082227417088b680c7216c410894b117a05c449e400199d60d546c5800080a7014c25b8503197a13cc122405387ba35d41b48063020201bc036805280c704e41aa8d8b106a025418a8062808700146ba83690a0a081400a80770602061c1588231008608740684077800a08d2031c8411186227440a88bd0a3a10e430680d705e20234184405f920223fc48181f91099014e00c8349039901460ac810f030e08d2023c35507260e1419a850a8087093412580cb19f500e61638927083223fa016c617087e0de200fc0e101c6336400f8357013613d435040138026375400285051b6e00641ee8235046209f407f810706aa039c19c8392803f33642ae80f102fd004e04f829102fe00144ef811f03fa141424880811b6e08d4118827d05620912008c10305c9) (ReplayFast.packedGroup 4 0x80050006003a000c0010065000e00380050686002c0018001002d000e006839100120e440018ce3046900361c8800301160e44001823507ea0adc0068012801f00043258234801b175c01940078002001a005c4f304a900265768006800b000c000c0af000a148c0008009000a0694336800e801301c4002816b0dd2001400080090962003c0d24009800a0c141808a4b1b52015c53e8a7f0942001403489c10002028c0d2820109d612e450e4001800a05944ef8000800b00140c28071071e0024257800d0032002c0458227052a13940d0804a801300140388009058a022a005c00101fe0a42004c005068e0d341c880710002006405680090282003c013400980e208ac0008019044e00140c284170056058407680f301e20a4402a80e31a2e03fc00484e509ce0ee4106802f0109002602480571a0e00541498150800b02bc0028185071e006c00583d10cda01641aa8481091a1354004400b8036375400d80ff000a000405680fb001e126c282859900490016000801d072206140088cc5000a06bc6af8c65097e022c24082270456036402b81c900160112002c001003a0e3c1c8818500223314632806b00b2022c01c8c0d091a00f411581c91a16015c1498004803b004400081850545))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19049 : (runProg 6 (evenMask 217) (s19049,get4 s19049 0) p19049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h30 h38 h70 h76 h84 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4712 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z6106,Z1076,Z1076⟩,⟨Z2319,(R Z7302 u108 108),Z2319,Z2319⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z238 65),Z5146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z6492,Z1366,Z1366⟩,⟨(R u113 Z2525 113),Z7763,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3620⟩,⟨⟨(R u76 Z599 76),(R (R Z5333 u90 90) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6847,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R u118 Z2801 118) u120 120),Z4002⟩,⟨⟨(R u79 Z787 79),Z5704,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2006 104),Z7098,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u127 Z3063 127),(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4819 u90 90) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1165 88),Z6194,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u38 Z2353 38),(R Z7388 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R Z3316 u120 120)⟩,⟨⟨Z349,(R Z5197 u84 84),Z349,Z349⟩,⟨Z1398,Z6608,Z1398,Z1398⟩,(R u49 Z2543 49),Z3719⟩,⟨⟨(R u79 Z647 79),(R Z5510 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6907 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),Z4142⟩,⟨⟨Z878,(R Z5842 u106 106),Z878,Z878⟩,⟨(R Z2131 u106 106),(R Z7163 u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3112,Z4448⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5059 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1259,Z6256,Z1259,Z1259⟩,⟨Z2378,(R Z7623 u108 108),Z2378,Z2378⟩,Z3397⟩,⟨⟨(R u65 Z437 65),(R (R Z5230 u84 84) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1455 30),(R Z6688 u108 108),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2594,Z3771⟩,⟨⟨(R Z719 u70 70),(R Z5561 u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1817,(R (R Z6941 u70 70) u108 108),Z1817,Z1817⟩,(R u113 Z2958 113),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R Z965 u84 84),Z5982,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2149,Z7215,Z2149,Z2149⟩,(R u127 Z3162 127),Z4524⟩⟩,⟨⟨⟨Z141,(R Z5111 u90 90),Z141,Z141⟩,⟨Z1297,Z6404,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7679 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3521⟩,⟨⟨(R u76 Z486 76),(R Z5266 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u30 Z1508 30),Z6760,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2668 u36 36),Z3860⟩,⟨⟨(R u79 Z747 79),(R (R Z5584 u90 90) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z7011 u70 70) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3016 u90 90) u106 106),(R Z4288 u106 106)⟩,⟨⟨Z1037,(R Z6052 u70 70),Z1037,Z1037⟩,⟨(R Z2236 u108 108),Z7256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3241 63),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1093 30),Z6132,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2330,Z7329,Z2330,Z2330⟩,(R u63 Z3267 63)⟩,⟨⟨(R u38 Z263 38),(R Z5173 u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1375,Z6548,Z1375,Z1375⟩,⟨(R u113 Z2529 113),(R Z7803 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3639⟩,⟨⟨(R u76 Z608 76),(R Z5397 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1606,Z6873,Z1606,Z1606⟩,Z2806,Z4018⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5732 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2013 104),(R Z7113 u108 108),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3085,(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4825 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1216 88),Z6212,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u38 Z2357 38),(R Z7429 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3320⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5203 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1405,Z6616,Z1405,Z1405⟩,(R u49 Z2550 49),Z3733⟩,⟨⟨(R u79 Z658 79),(R (R Z5525 u90 90) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),(R (R Z6912 u70 70) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2917 49),Z4160⟩,⟨⟨Z889,(R Z5849 u106 106),Z889,Z889⟩,⟨Z2137,Z7171,Z2137,Z2137⟩,(R Z3120 u108 108),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5069 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1282 u90 90),Z6272,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z7644,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3420⟩,⟨⟨(R u65 Z447 65),(R (R Z5234 u84 84) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u94 94),(R Z6714 u70 70),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2621 113),Z3823⟩,⟨⟨(R u15 Z727 15),(R (R Z5568 u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6977 u70 70) u108 108),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2978,(R Z4210 u84 84)⟩,⟨⟨Z972,Z6008,Z972,Z972⟩,⟨Z2153,(R Z7222 u108 108),Z2153,Z2153⟩,(R u127 Z3166 127),Z4532⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5120 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u30 Z1301 30),Z6428,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2476 u40 40),(R Z7736 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3542⟩,⟨⟨(R u15 Z529 15),(R (R Z5294 u84 84) u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u30 Z1513 30),Z6766,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R (R Z2695 u84 84) u120 120),Z3875⟩,⟨⟨(R u79 Z751 79),(R Z5632 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R (R Z7030 u70 70) u108 108),Z1923,Z1923⟩,(R u63 Z3025 63),Z4322⟩,⟨⟨Z1046,(R Z6068 u70 70),Z1046,Z1046⟩,⟨Z2241,Z7271,Z2241,Z2241⟩,(R u127 Z3250 127),(R Z4660 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4761 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 (R u88 Z1115 88) 118),(R Z6152 u108 108),(R u118 (R u88 Z1115 88) 118),(R u118 (R u88 Z1115 88) 118)⟩,⟨Z2344,Z7356,Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z309 15),(R Z5177 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,Z6560,Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z7833 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3671⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5406,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u88 Z1650 88),Z6878,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u127 Z2846 127),Z4032⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7133,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3093,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z6232,(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R u38 Z2362 38),(R Z7573 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3335⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5215 u84 84) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u76 Z1426 76),(R Z6654 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2570 113),Z3758⟩,⟨⟨Z671,(R Z5531 u90 90),Z671,Z671⟩,⟨(R Z1788 u36 36),(R Z6920 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2940 113),Z4172⟩,⟨⟨(R Z915 u90 90),Z5930,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2141,Z7180,Z2141,Z2141⟩,Z3124,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5088 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1287,Z6282,Z1287,Z1287⟩,⟨(R (R Z2400 u102 102) u106 106),Z7651,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3488⟩,⟨⟨Z459,(R Z5247 u84 84),Z459,Z459⟩,⟨Z1499,(R Z6728 u70 70),Z1499,Z1499⟩,(R u113 Z2632 113),Z3830⟩,⟨⟨(R u15 Z732 15),(R Z5573 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1860 100),(R Z6992 u70 70),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2987,(R Z4238 u84 84)⟩,⟨⟨Z979,(R Z6030 u70 70),Z979,Z979⟩,⟨Z2189,(R Z7233 u108 108),Z2189,Z2189⟩,(R u118 Z3211 118),Z4540⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5135 u120 120),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u30 Z1306 30),Z6448,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u104 Z2494 104),Z7747,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3560⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5299 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1518 30),Z6776,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u118 (R u113 Z2731 113) 118),Z3885⟩,⟨⟨(R u15 Z760 15),(R Z5660 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1942 38),Z7041,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3045 127),(R Z4344 u106 106)⟩,⟨⟨Z1058,(R (R Z6082 u70 70) u108 108),Z1058,Z1058⟩,⟨Z2254,(R Z7283 u108 108),Z2254,Z2254⟩,(R u127 Z3254 127),(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4780 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),Z6172,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2349,(R Z7372 u108 108),Z2349,Z2349⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z341 79),(R Z5191 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z6580,Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z7845 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3686⟩,⟨⟨(R u15 Z622 15),(R (R Z5424 u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6896 u70 70) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2852 127),Z4126⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5821 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2107,Z7151,Z2107,Z2107⟩,Z3101,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4888 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,Z6244,Z1236,Z1236⟩,⟨(R u38 Z2366 38),(R Z7592 u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3359⟩,⟨⟨(R u1 Z421 1),(R (R Z5224 u84 84) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6672,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u118 (R u113 Z2574 113) 118),Z3762⟩,⟨⟨Z693,(R Z5540 u90 90),Z693,Z693⟩,⟨(R u100 Z1798 100),(R Z6931 u70 70),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u113 Z2952 113),(R Z4180 u120 120)⟩,⟨⟨Z940,Z5964,Z940,Z940⟩,⟨Z2145,Z7187,Z2145,Z2145⟩,(R u127 Z3151 127),Z4500⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5104 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1293 30),Z6312,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7673 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨(R Z482 u12 12),(R (R Z5261 u84 84) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u30 Z1504 30),Z6751,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u113 Z2636 113),Z3847⟩,⟨⟨(R u79 Z743 79),(R Z5579 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),(R Z6998 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2992,(R Z4246 u84 84)⟩,⟨⟨Z986,(R Z6040 u70 70),Z986,Z986⟩,⟨Z2214,Z7249,Z2214,Z2214⟩,(R Z3226 u94 94),Z4548⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5141 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z6464,Z1343,Z1343⟩,⟨(R u49 Z2510 49),Z7758,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3613⟩,⟨⟨(R u79 Z556 79),(R Z5313 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6824 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2745 113),(R Z3994 u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z5689 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),Z7052,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3056 127),Z4362⟩,⟨⟨Z1071,(R Z6092 u70 70),Z1071,Z1071⟩,⟨Z2295,Z7289,Z2295,Z2295⟩,(R u127 Z3258 127),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1081 30),Z6120,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2326,Z7304,Z2326,Z2326⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z239 65),Z5147,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z6536,Z1369,Z1369⟩,⟨(R u113 Z2526 113),Z7765,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3632⟩,⟨⟨(R u76 Z602 76),(R Z5336 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6857,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R u118 (R Z2802 u102 102) 118) u120 120),Z4004⟩,⟨⟨(R u79 Z788 79),(R Z5706 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2007 104),Z7101,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3068,(R Z4378 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4820 u90 90),Z35,Z35⟩,⟨Z1181,Z6196,Z1181,Z1181⟩,⟨Z2354,(R Z7389 u108 108),Z2354,Z2354⟩,Z3317⟩,⟨⟨Z353,(R Z5200 u84 84),Z353,Z353⟩,⟨Z1399,(R Z6610 u108 108),Z1399,Z1399⟩,(R u49 Z2544 49),Z3725⟩,⟨⟨(R u79 Z648 79),(R (R Z5514 u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6908 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2884 u24 24) u40 40),Z4146⟩,⟨⟨Z879,(R Z5843 u106 106),Z879,Z879⟩,⟨(R Z2133 u106 106),(R Z7166 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3115,Z4450⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5061 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1260,Z6260,Z1260,Z1260⟩,⟨Z2384,(R Z7626 u108 108),Z2384,Z2384⟩,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z5231 u84 84) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1456 30),Z6692,(R u30 Z1456 30),(R u30 Z1456 30)⟩,(R u49 Z2597 49),Z3773⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5564 u90 90),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6970 u70 70),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2961,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R Z966 u84 84),Z5990,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2150,Z7217,Z2150,Z2150⟩,(R u127 Z3163 127),(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5112 u90 90) u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1298,Z6410,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7681 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3536⟩,⟨⟨(R u76 Z496 76),(R Z5267 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u30 Z1510 30),Z6761,(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R Z2671 u36 36),Z3861⟩,⟨⟨(R u79 Z748 79),(R (R Z5585 u90 90) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R (R Z7022 u70 70) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3017 u90 90) u106 106),Z4292⟩,⟨⟨Z1038,(R Z6056 u70 70),Z1038,Z1038⟩,⟨(R Z2237 u108 108),(R Z7267 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3247 63),(R Z4649 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4751 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1103 88),Z6140,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2340,Z7331,Z2340,Z2340⟩,(R u63 Z3269 63)⟩,⟨⟨(R u38 Z267 38),(R Z5174 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1376,(R Z6552 u108 108),Z1376,Z1376⟩,⟨(R u113 Z2530 113),Z7807,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3641⟩,⟨⟨(R u76 Z612 76),(R Z5399 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u30 Z1622 30),(R Z6874 u108 108),(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R u63 Z2814 63),Z4020⟩,⟨⟨(R u79 Z792 79),(R Z5733 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z7117,Z2029,Z2029⟩,Z3086,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1222 88),(R Z6214 u108 108),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u38 Z2359 38),(R Z7448 u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3324⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5204 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1407,Z6620,Z1407,Z1407⟩,(R u49 Z2551 49),Z3735⟩,⟨⟨(R u79 Z659 79),(R Z5528 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6913 u70 70),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u49 Z2920 49),(R Z4162 u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5852 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2138,Z7173,Z2138,Z2138⟩,(R Z3121 u108 108),Z4470⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5072 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1283 u90 90),(R Z6274 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2397 u106 106),Z7646,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3452⟩,⟨⟨(R u65 Z449 65),(R Z5235 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u94 94),(R Z6715 u70 70),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2622 113),Z3826⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1854 100),(R Z6978 u70 70),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2981,(R Z4212 u84 84)⟩,⟨⟨Z973,(R Z6012 u108 108),Z973,Z973⟩,⟨Z2154,Z7223,Z2154,Z2154⟩,Z3175,Z4534⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5127,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1302,(R Z6430 u108 108),Z1302,Z1302⟩,⟨Z2477,Z7740,Z2477,Z2477⟩,Z3553⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5295 u84 84) u106 106) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1514 30),Z6767,(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2700,Z3880⟩,⟨⟨(R u79 Z752 79),Z5655,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1929 38),(R Z7031 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3031 63),Z4326⟩,⟨⟨Z1048,(R Z6072 u70 70),Z1048,Z1048⟩,⟨Z2243,(R Z7278 u108 108),Z2243,Z2243⟩,(R u127 Z3251 127),(R (R Z4662 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z6156,Z1129,Z1129⟩,⟨Z2345,(R Z7357 u108 108),Z2345,Z2345⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z320 15),Z5183,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6566,Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z7836 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3672⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5413,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1655 u94 94),(R Z6884 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z2847 127),Z4036⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5749,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z7134,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,Z3094,(R (R Z4412 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4883 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z6234,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u38 Z2363 38),Z7577,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3351⟩,⟨⟨Z406,(R Z5218 u84 84),Z406,Z406⟩,⟨Z1427,(R Z6656 u108 108),Z1427,Z1427⟩,(R u113 Z2571 113),Z3759⟩,⟨⟨(R u30 Z688 30),(R (R Z5535 u90 90) u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1789 u36 36),(R Z6922 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2943 113),Z4174⟩,⟨⟨Z917,(R Z5954 u70 70),Z917,Z917⟩,⟨Z2142,(R Z7183 u108 108),Z2142,Z2142⟩,(R u63 Z3127 63),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5095 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1289 30),Z6290,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2401,(R Z7655 u108 108),Z2401,Z2401⟩,Z3489⟩,⟨⟨Z478,(R (R Z5251 u84 84) u106 106),Z478,Z478⟩,⟨(R u30 Z1501 30),Z6731,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u113 Z2633 113),Z3831⟩,⟨⟨(R u15 Z735 15),(R (R Z5574 u90 90) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6993 u70 70),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z2989,(R Z4240 u84 84)⟩,⟨⟨Z980,(R Z6032 u70 70),Z980,Z980⟩,⟨Z2191,Z7234,Z2191,Z2191⟩,(R u118 Z3214 118),(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5136,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u30 Z1307 30),Z6454,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u104 Z2495 104),(R Z7754 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5301 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1519 30),Z6790,(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u118 (R u113 Z2732 113) 118),Z3978⟩,⟨⟨(R u15 Z761 15),Z5661,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u38 Z1946 38) u40 40),Z7043,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,(R u127 Z3049 127),Z4348⟩,⟨⟨Z1063,(R (R Z6084 u70 70) u108 108),Z1063,Z1063⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7284 u108 108),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u127 Z3255 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4785 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),Z6184,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2350 38),Z7376,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z343 79),Z5192,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z6584 u108 108),Z1394,Z1394⟩,⟨(R u113 Z2538 113),(R Z7847 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3697⟩,⟨⟨(R u15 Z634 15),(R Z5427 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6900 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2855 u120 120),Z4130⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,(R Z7158 u108 108),Z2108,Z2108⟩,Z3106,Z4422⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4890,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1238,Z6246,Z1238,Z1238⟩,⟨Z2367,Z7596,Z2367,Z2367⟩,Z3392⟩,⟨⟨(R u1 Z424 1),(R (R Z5227 u84 84) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z6674 u108 108),Z1447,Z1447⟩,(R u113 Z2575 113),Z3763⟩,⟨⟨Z704,(R Z5541 u90 90),Z704,Z704⟩,⟨(R u100 Z1799 100),(R Z6936 u70 70),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2953 113),Z4182⟩,⟨⟨Z960,Z5966,Z960,Z960⟩,⟨Z2146,Z7192,Z2146,Z2146⟩,(R u127 Z3152 127),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5108 u90 90) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1294 30),Z6316,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7674,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R Z483 u12 12),(R Z5262 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u30 Z1505 30),Z6752,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2645,Z3848⟩,⟨⟨(R u79 Z744 79),(R (R Z5581 u90 90) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1874 38),(R Z7000 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3002,(R Z4258 u90 90)⟩,⟨⟨Z990,(R Z6042 u70 70),Z990,Z990⟩,⟨Z2229,Z7251,Z2229,Z2229⟩,(R u63 Z3232 63),Z4552⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,Z6480,Z1362,Z1362⟩,⟨(R u49 Z2515 49),(R Z7759 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3617⟩,⟨⟨(R u79 Z557 79),(R Z5327 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6826,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 Z2788 118),(R Z3996 u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z5690 u106 106) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),Z7055,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3057 127),Z4366⟩,⟨⟨Z1072,(R Z6098 u70 70),Z1072,Z1072⟩,⟨Z2300,Z7291,Z2300,Z2300⟩,(R u127 Z3259 127),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4720,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z6124,Z1082,Z1082⟩,⟨Z2327,Z7322,Z2327,Z2327⟩,Z3264⟩,⟨⟨(R Z244 u70 70),(R Z5165 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1370,Z6540,Z1370,Z1370⟩,⟨(R u113 Z2527 113),Z7767,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3633⟩,⟨⟨(R u76 Z603 76),(R (R Z5337 u90 90) u120 120),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6858 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R u118 (R Z2803 u102 102) 118) u120 120),Z4006⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5707,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2009 104),Z7104,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3071,(R Z4380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4822 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1210 88),Z6200,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2355,(R Z7391 u108 108),Z2355,Z2355⟩,Z3318⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5201 u84 84) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,(R Z6612 u108 108),Z1401,Z1401⟩,(R u49 Z2545 49),Z3726⟩,⟨⟨(R u79 Z656 79),(R Z5519 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z6909 u70 70),Z1712,Z1712⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),Z4148⟩,⟨⟨Z887,(R Z5845 u106 106),Z887,Z887⟩,⟨(R Z2134 u106 106),Z7167,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3118 u108 108),Z4454⟩⟩,⟨⟨⟨Z88,(R Z5062 u84 84),Z88,Z88⟩,⟨Z1274,Z6264,Z1274,Z1274⟩,⟨Z2390,Z7629,Z2390,Z2390⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5232 u84 84) u90 90) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,Z6700,Z1490,Z1490⟩,(R u49 Z2598 49),Z3794⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5566 u90 90) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u100 Z1848 100),(R Z6972 u70 70),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2965,(R Z4204 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2151,Z7218,Z2151,Z2151⟩,(R u127 Z3164 127),(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5113 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1299 30),Z6412,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2454,Z7684,Z2454,Z2454⟩,Z3539⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5285 u84 84) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u30 Z1511 30),Z6763,(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u100 Z2681 100),Z3866⟩,⟨⟨(R u79 Z749 79),(R Z5586 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z7026 u70 70),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3018,(R Z4314 u90 90)⟩,⟨⟨Z1044,(R Z6062 u70 70),Z1044,Z1044⟩,⟨(R Z2238 u108 108),Z7268,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3248 127),(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4754 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 (R u88 Z1106 88) 118),Z6148,(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨Z2342,(R Z7338 u108 108),Z2342,Z2342⟩,(R u63 Z3270 63)⟩,⟨⟨Z300,(R (R Z5175 u106 106) u120 120),Z300,Z300⟩,⟨Z1381,Z6556,Z1381,Z1381⟩,⟨(R u113 Z2531 113),(R Z7808 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3642⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5401 u106 106),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1631 u24 24),(R Z6875 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2815 63),(R Z4024 u106 106)⟩,⟨⟨(R u79 Z794 79),(R Z5734 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z7131,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3088,(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4842 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z6216 u108 108),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2360,Z7452,Z2360,Z2360⟩,Z3325⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5206 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1409,Z6626,Z1409,Z1409⟩,(R u118 (R u113 Z2568 113) 118),Z3739⟩,⟨⟨(R u79 Z660 79),(R (R Z5529 u90 90) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z6914 u70 70),Z1765,Z1765⟩,(R u49 Z2921 49),(R Z4164 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5865,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2139,Z7175,Z2139,Z2139⟩,(R Z3122 u108 108),Z4472⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5074 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1285 u90 90),(R Z6276 u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2398 u102 102),(R Z7647 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3463⟩,⟨⟨(R u65 Z450 65),(R Z5236 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u94 94),(R Z6719 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2623 113),Z3828⟩,⟨⟨(R u15 Z729 15),(R (R Z5570 u90 90) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6979 u70 70),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2984,(R Z4232 u84 84)⟩,⟨⟨Z974,Z6016,Z974,Z974⟩,⟨Z2155,Z7224,Z2155,Z2155⟩,Z3177,Z4536⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5131 u106 106),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1304,(R Z6432 u108 108),Z1304,Z1304⟩,⟨(R Z2478 u40 40),Z7742,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3557⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5296 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1516 30),(R Z6774 u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u49 Z2719 49),Z3881⟩,⟨⟨(R u79 Z753 79),(R Z5656 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1931 38),Z7037,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3036 63),Z4328⟩,⟨⟨Z1051,(R Z6078 u70 70),Z1051,Z1051⟩,⟨Z2245,Z7279,Z2245,Z2245⟩,(R u127 Z3252 127),(R (R Z4664 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4770 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1151 u24 24),Z6168,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,Z7361,Z2347,Z2347⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z334 79),Z5186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,Z6568,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z7839,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3680⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z5418 u90 90),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6891 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2849 127),Z4042⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5751 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z7136,Z2083,Z2083⟩,Z3096,(R Z4414 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4885 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),Z6242,(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2364,Z7588,Z2364,Z2364⟩,Z3352⟩,⟨⟨(R u1 Z414 1),(R (R Z5222 u84 84) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1430 76),Z6660,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u118 (R u113 Z2572 113) 118),Z3760⟩,⟨⟨(R u30 Z690 30),(R Z5538 u90 90),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u100 Z1796 100),(R Z6928 u70 70),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2946 113),Z4176⟩,⟨⟨Z922,(R Z5956 u70 70),Z922,Z922⟩,⟨Z2143,Z7184,Z2143,Z2143⟩,(R u63 Z3128 63),Z4492⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5102 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1290,Z6292,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7662 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨(R Z480 u12 12),(R Z5254 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u30 Z1502 30),Z6748,(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R u113 Z2634 113),Z3832⟩,⟨⟨(R u15 Z741 15),(R Z5575 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6995 u70 70),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,Z2990,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨Z984,(R Z6034 u70 70),Z984,Z984⟩,⟨Z2197,Z7235,Z2197,Z2197⟩,(R u118 Z3217 118),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5137,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,Z6456,Z1308,Z1308⟩,⟨(R Z2503 u108 108),Z7755,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3577⟩,⟨⟨(R u79 Z551 79),(R (R Z5307 u84 84) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1520 30),Z6808,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u118 (R u113 Z2733 113) 118),Z3980⟩,⟨⟨(R u15 Z762 15),Z5662,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z7048 u108 108),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,(R u127 Z3050 127),Z4356⟩,⟨⟨Z1064,(R Z6086 u70 70),Z1064,Z1064⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7286 u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3256 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4814 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),Z6186,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2351,Z7384,Z2351,Z2351⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5194 u84 84) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z6588,Z1395,Z1395⟩,⟨(R u113 Z2540 113),Z7850,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3703⟩,⟨⟨(R u79 Z645 79),(R Z5429 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6901 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2880 u40 40) u54 54),(R Z4134 u90 90)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,Z7159,Z2125,Z2125⟩,Z3108,Z4426⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4892,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1248,Z6248,Z1248,Z1248⟩,⟨(R u38 Z2368 38),Z7606,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3393⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1452 30),(R Z6676 u108 108),(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R u113 Z2576 113),Z3764⟩,⟨⟨Z710,(R (R Z5559 u90 90) u106 106),Z710,Z710⟩,⟨(R u100 Z1800 100),(R Z6937 u70 70),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2955 113),Z4184⟩,⟨⟨Z961,Z5968,Z961,Z961⟩,⟨Z2147,(R Z7197 u108 108),Z2147,Z2147⟩,(R u127 Z3153 127),Z4506⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5109 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1295 30),(R Z6330 u108 108),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7677,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3505⟩,⟨⟨Z484,(R Z5263 u84 84),Z484,Z484⟩,⟨(R u30 Z1506 30),Z6756,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2647,Z3849⟩,⟨⟨(R u79 Z745 79),(R Z5582 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1879 38),(R Z7001 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R Z3014 u90 90) u106 106),Z4266⟩,⟨⟨Z1023,(R Z6044 u70 70),Z1023,Z1023⟩,⟨Z2230,(R Z7252 u108 108),Z2230,Z2230⟩,(R u63 Z3234 63),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5144,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1363,Z6482,Z1363,Z1363⟩,⟨(R u49 Z2518 49),(R Z7760 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3618⟩,⟨⟨(R u76 Z593 76),(R Z5328 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6842,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 Z2797 118),Z3998⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5691 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2002 u40 40),Z7058,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3061 127),(R Z4370 u90 90)⟩,⟨⟨Z1074,(R Z6100 u70 70),Z1074,Z1074⟩,⟨Z2317,Z7294,Z2317,Z2317⟩,(R u127 Z3260 127),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4724 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1084 30),Z6130,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2328,Z7324,Z2328,Z2328⟩,(R u63 Z3266 63)⟩,⟨⟨(R u38 Z262 38),(R Z5172 u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1371,Z6546,Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R Z7787 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3637⟩,⟨⟨(R u76 Z605 76),(R Z5338 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6870,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R u118 (R Z2805 u102 102) 118) u120 120),Z4008⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5731,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2010 104),Z7106,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3079,(R (R Z4394 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4824 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1211 88),Z6204,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u38 Z2356 38),Z7392,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3319⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5202 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1403,Z6614,Z1403,Z1403⟩,(R u49 Z2549 49),Z3729⟩,⟨⟨(R u79 Z657 79),(R Z5521 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1729 38),(R Z6911 u70 70),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2912,Z4158⟩,⟨⟨Z888,(R Z5848 u106 106),Z888,Z888⟩,⟨Z2135,Z7169,Z2135,Z2135⟩,Z3119,Z4456⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5066 u84 84) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1280,Z6270,Z1280,Z1280⟩,⟨(R (R Z2395 u102 102) u106 106),Z7631,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R (R Z5233 u84 84) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R Z6713 u70 70),Z1492,Z1492⟩,(R u49 Z2610 49),Z3799⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5567 u90 90) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6974 u70 70),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z2977,(R Z4206 u84 84)⟩,⟨⟨Z969,Z5996,Z969,Z969⟩,⟨Z2152,Z7221,Z2152,Z2152⟩,(R u127 Z3165 127),Z4530⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5114 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u30 Z1300 30),Z6416,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2475 u40 40),Z7733,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3540⟩,⟨⟨(R u15 Z524 15),(R (R Z5292 u84 84) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u30 Z1512 30),Z6764,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u100 Z2687 100),Z3868⟩,⟨⟨(R u79 Z750 79),Z5606,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R (R Z7027 u70 70) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3024 63),Z4318⟩,⟨⟨Z1045,(R Z6064 u70 70),Z1045,Z1045⟩,⟨(R Z2240 u108 108),Z7269,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3249 127),(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1109 118),(R Z6150 u108 108),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2343,Z7340,Z2343,Z2343⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z308 15),(R Z5176 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,Z6558,Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R Z7811 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3649⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5404,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u88 Z1649 88),(R Z6877 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u63 Z2826 63),Z4028⟩,⟨⟨Z811,(R Z5736 u106 106),Z811,Z811⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z7132 u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z3091,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4853,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z6220,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2361,(R Z7479 u108 108),Z2361,Z2361⟩,Z3326⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5208 u84 84) u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1412,Z6628,Z1412,Z1412⟩,(R u113 Z2569 113),Z3756⟩,⟨⟨Z669,(R Z5530 u90 90),Z669,Z669⟩,⟨(R Z1787 u36 36),(R Z6916 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2932 49),Z4168⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5886,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2140,Z7176,Z2140,Z2140⟩,(R Z3123 u108 108),Z4482⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5076,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1286 u90 90),Z6280,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7648,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),(R Z5245 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u94 94),(R Z6721 u70 70),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2624 113),Z3829⟩,⟨⟨(R u15 Z730 15),(R (R Z5571 u90 90) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6981 u70 70),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2986,(R Z4234 u84 84)⟩,⟨⟨Z978,Z6028,Z978,Z978⟩,⟨Z2156,Z7226,Z2156,Z2156⟩,(R u118 Z3208 118),Z4538⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5134,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u30 Z1305 30),Z6436,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2479 u40 40),(R Z7743 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3559⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5297 u84 84) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1517 30),Z6775,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u118 (R u113 Z2727 113) 118),Z3884⟩,⟨⟨(R u79 Z757 79),Z5659,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1933 38),Z7040,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3037 63),(R Z4342 u106 106)⟩,⟨⟨Z1057,(R Z6080 u70 70),Z1057,Z1057⟩,⟨Z2248,Z7282,Z2248,Z2248⟩,(R u127 Z3253 127),(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4777 u84 84) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),Z6170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z7371,Z2348,Z2348⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z340 79),Z5189,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6572,Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R Z7843 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3682⟩,⟨⟨Z618,(R Z5419 u90 90),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6895 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2850 127),(R Z4122 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5752,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,(R Z7147 u108 108),Z2084,Z2084⟩,Z3099,(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4887 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z6243,Z1235,Z1235⟩,⟨(R u38 Z2365 38),Z7591,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3357⟩,⟨⟨(R u1 Z415 1),(R (R Z5223 u84 84) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1439 76),Z6670,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u118 (R u113 Z2573 113) 118),Z3761⟩,⟨⟨(R u30 Z691 30),(R (R Z5539 u90 90) u120 120),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u100 Z1797 100),(R Z6929 u70 70),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2947 113),(R Z4178 u120 120)⟩,⟨⟨Z935,Z5960,Z935,Z935⟩,⟨Z2144,Z7185,Z2144,Z2144⟩,(R u63 Z3140 63),Z4498⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5103 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1292,Z6310,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7663,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨(R Z481 u12 12),(R Z5257 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u30 Z1503 30),Z6749,(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R u113 Z2635 113),Z3843⟩,⟨⟨(R u79 Z742 79),(R Z5577 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z6996 u70 70) u108 108),Z1871,Z1871⟩,Z2991,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨Z985,(R Z6036 u70 70),Z985,Z985⟩,⟨Z2212,Z7237,Z2212,Z2212⟩,(R u118 Z3220 118),Z4546⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5140,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z6460,Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z7756,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3602⟩,⟨⟨(R u79 Z555 79),(R Z5308 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1522 30),Z6817,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u113 Z2738 113),(R Z3982 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z5680 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z7050,Z1977,Z1977⟩,(R u127 Z3051 127),(R Z4358 u120 120)⟩,⟨⟨Z1070,(R Z6088 u70 70),Z1070,Z1070⟩,⟨(R (R Z2268 u12 12) u36 36),Z7287,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u127 Z3257 127),(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4815 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),Z6188,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2352,Z7387,Z2352,Z2352⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z346 79),(R Z5195 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1396,Z6600,Z1396,Z1396⟩,Z2541,Z3718⟩,⟨⟨(R u79 Z646 79),(R Z5509 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6905 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),Z4138⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),Z7162,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3110,Z4428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1257,Z6254,Z1257,Z1257⟩,⟨Z2377,Z7611,Z2377,Z2377⟩,Z3395⟩,⟨⟨(R u65 Z434 65),(R (R Z5229 u84 84) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1454 30),(R Z6686 u108 108),(R u30 Z1454 30),(R u30 Z1454 30)⟩,(R u113 Z2577 113),Z3765⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5560 u90 90),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1809,(R Z6940 u70 70),Z1809,Z1809⟩,(R u113 Z2956 113),(R Z4194 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5980,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2148,Z7199,Z2148,Z2148⟩,(R u127 Z3154 127),Z4522⟩⟩,⟨⟨⟨Z139,(R Z5110 u90 90),Z139,Z139⟩,⟨Z1296,Z6348,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7678 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517⟩,⟨⟨(R Z485 u12 12),(R Z5264 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u30 Z1507 30),(R Z6759 u108 108),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2665,Z3854⟩,⟨⟨(R u79 Z746 79),(R Z5583 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1887,(R Z7010 u70 70),Z1887,Z1887⟩,(R (R Z3015 u90 90) u106 106),Z4270⟩,⟨⟨Z1025,(R Z6050 u70 70),Z1025,Z1025⟩,⟨Z2235,Z7253,Z2235,Z2235⟩,(R u63 Z3238 63),Z4628⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5145 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z6490,Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R Z7762 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨(R u76 Z594 76),(R Z5329 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6843 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R u118 (R Z2800 u102 102) 118) u120 120),Z4000⟩,⟨⟨(R u79 Z786 79),(R Z5692 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),Z7064,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3062 127),(R Z4372 u90 90)⟩,⟨⟨Z1075,Z6104,Z1075,Z1075⟩,⟨Z2318,Z7297,Z2318,Z2318⟩,(R u127 Z3261 127),Z4704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19049 ok19049)
