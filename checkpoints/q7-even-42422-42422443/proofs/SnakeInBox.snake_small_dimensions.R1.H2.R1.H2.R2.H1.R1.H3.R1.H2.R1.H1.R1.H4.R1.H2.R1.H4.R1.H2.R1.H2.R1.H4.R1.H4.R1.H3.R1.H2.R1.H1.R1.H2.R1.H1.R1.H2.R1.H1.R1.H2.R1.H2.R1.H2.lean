import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s27177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 417827) (lf 100063074762796) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 1044925280483049480) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824868412175078228012) (lf 936857581929496646) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42332338626571) (lf 89619862257680) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538124898341) (lf 1116994970223247418) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771796639890) (lf 8707628891700623392780) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 136905775456441)) (node (node (lf 10268876947) (lf 954842291477528592) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 76972189384712) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 7453286336677250744356) (lf 139103053766869) (lf 139103053766869)) (lf 8658067569)) (node (node (lf 51129237020685) (lf 85767007600668) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 1062972120223285308) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927719) (lf 1044928579823796266) (lf 7449927719) (lf 7449927719)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 109958679560236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 12348489736) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 13959594064) (lf 7584194641) (lf 7584194641))) (node (node (lf 85771571798148) (lf 10939662380) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040419495) (lf 117653516173388) (lf 16040419495) (lf 16040419495)) (node (lf 12618104422856248573974) (lf 111060070252556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980598971)) (node (node (lf 5838659591) (lf 6715317487938654404632) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136297) (lf 909804096918732812) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 8707755005684329529380) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 103914386137229) (lf 954848888547278876) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 14966980688) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 103366441533496) (lf 66528037642341) (lf 66528037642341)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 3825541157) (lf 138546787237932) (lf 3825541157) (lf 3825541157)) (node (lf 53331750363153) (lf 14093533192) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 1062970466124005468) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817677) (lf 6715299469142098378768) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920815357025861650) (lf 123152819290188) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 6567806583544469602324) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672121417788)) (node (node (lf 10330428900450345598996) (lf 981868287690637336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116994424628641944) (lf 945837291984273428) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942181) (lf 828753598686363686) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 778263) (lf 92364077367336) (lf 778263) (lf 778263)) (node (lf 1035945575462789254) (lf 1826932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117020816129425576) (lf 127555697705016) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363))) (node (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468516) (lf 1135030259721961516) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 63228026183699) (lf 666609718449569804) (lf 63228026183699) (lf 63228026183699)) (lf 16712130775)) (node (node (lf 12013723795) (lf 981863889644126224) (lf 12013723795) (lf 12013723795)) (node (lf 12685090965) (lf 136347495825486) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605853) (lf 127553281785876) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 85232590957988797898440714) (lf 981868287690915864) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126003273486385306) (lf 1044925280483532836) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7315726437) (lf 8560136020396645777450) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 6509830173) (lf 1008898681950814248) (lf 6509830173) (lf 6509830173)) (node (lf 43435877294091) (lf 801722100888010760) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846250155) (lf 8560226102284798001212) (lf 16846250155) (lf 16846250155)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 102259682132012) (lf 1466531) (lf 1466531)) (node (lf 51132727140365) (lf 891806189405683720) (lf 51132727140365) (lf 51132727140365)) (node (lf 16913375466) (lf 114362765934666) (lf 16913375466) (lf 16913375466))) (node (node (lf 42334217707533) (lf 92361929850915) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964941) (lf 1008916274136842312) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 7305739392490930634764) (lf 64327672045651) (lf 64327672045651)) (lf 140754200477880)) (node (node (lf 10537345173) (lf 79172354031632) (lf 10537345173) (lf 10537345173)) (node (lf 100617327796375) (lf 115455096930312) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890928797) (lf 7674674287159932289060) (lf 123709890928797) (lf 123709890928797)) (lf 8658034785)) (node (node (lf 85837127663781805736280084) (lf 1008892084880769052) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 14966898758) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8117459203021131530290) (lf 15638257863) (lf 15638257863)) (lf 3227955))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 116553870311468) (lf 12282290311) (lf 12282290311)) (node (lf 62127843434569) (lf 12616957960) (lf 62127843434569) (lf 62127843434569)) (node (lf 1990771) (lf 1044949470544724048) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 136347495456812) (lf 5301723143) (lf 5301723143)) (node (lf 15973302414) (lf 136347495546956) (lf 15973302414) (lf 15973302414)) (node (lf 1108007568553853078) (lf 8707800028486463782924) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846250171)) (node (node (lf 12282175639) (lf 9297861658262689251352) (lf 12282175639) (lf 12282175639)) (node (lf 8120639513) (lf 738671709124853780) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695248) (lf 114360215797796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 1116978477548535836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 14966997074) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 108863999754296) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3228021) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 1135023662652096556) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553310987325458780586000) (lf 950280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 112434676557187077582389332)) (node (node (lf 936836693155233932) (lf 7822122127965194256400) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12550824083) (lf 138546787516492) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 7674647256766074994708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224653533)) (node (node (lf 101715631349909) (lf 1134990677302935576) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232299) (lf 990873288258060308) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 8707709970787567370278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 1319055) (lf 981877083783659560) (lf 1319055) (lf 1319055)) (node (lf 44535120453641) (lf 666609712007053320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020815994978472) (lf 8707908139066776682552) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391821))) (node (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 10994520700901422022666) (lf 837769593765707830) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410953392339) (lf 90169349013516) (lf 120410953392339) (lf 120410953392339)) (lf 16577781975)) (node (node (lf 14161436819) (lf 1134986279256424464) (lf 14161436819) (lf 14161436819)) (node (lf 103366442500244) (lf 1117009263874408532) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057741) (lf 8707854076080038838292) (lf 68725987057741) (lf 68725987057741)) (lf 2105595)) (node (node (lf 14698127515) (lf 9150539907251877609496) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 14966669354) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 8707755008982864412714) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 270353) (lf 981877085260431400) (lf 270353) (lf 270353)) (node (lf 99739700883462732043010058) (lf 909808493555515400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712109) (lf 120958896275516) (lf 62129722712109) (lf 62129722712109)) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 102262098051116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 990885382684229640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 127556905664586) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 100059182366755) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094009357) (lf 981894675969982536) (lf 4094009357) (lf 4094009357)) (node (lf 1531274456545771540) (lf 8707691942095406694412) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 2056315)) (node (node (lf 10537312389) (lf 8265105194513416765456) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685277846) (lf 120952655151112) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008927827197329564) (lf 828752499174735908) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1056865)) (node (node (lf 86322065875085) (lf 819740901605031964) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576581) (lf 945866978798223434) (lf 15369576581) (lf 15369576581)) (node (lf 16577781927) (lf 114361155321906) (lf 16577781927) (lf 16577781927)) (lf 3359031))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 7516815404) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 13288128520) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 129756465823826) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171595) (lf 123156241842254) (lf 1171595) (lf 1171595)) (node (lf 925741) (lf 1135023662652096588) (lf 925741) (lf 925741)) (node (lf 67626206978123) (lf 129751768203276) (lf 67626206978123) (lf 67626206978123)) (lf 68727732084797)) (node (node (lf 12282159239) (lf 9150341748868272947224) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 1004396185324437524) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 127554355527716) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 8265123215508996046876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1062972121699680338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 8707773031077955321912) (lf 136904835915977) (lf 136904835915977)) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 1117010363385823276) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329702032) (lf 6272559594774731063308) (lf 123159329702032) (lf 123159329702032)) (lf 13724936103172250566740)) (node (node (lf 1812111379) (lf 756683909751963664) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 1008923970718318670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 8707691946493453205524) (lf 53332555817037) (lf 53332555817037)) (lf 1153060609606910140)) (node (node (lf 101165808427158) (lf 9150404799263056248856) (lf 101165808427158) (lf 101165808427158)) (node (lf 11585104750433446215706) (lf 122605479559188) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876131) (lf 129753513033766) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 1826971) (lf 1134999473395957800) (lf 1826971) (lf 1826971)) (node (lf 14027399367) (lf 891789696731021320) (lf 14027399367) (lf 14027399367)) (node (lf 8255266891) (lf 7674737350748855124028) (lf 8255266891) (lf 8255266891)) (lf 3440975))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 100063074959414) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 6936723446222775697420) (lf 120410819158163) (lf 120410819158163)) (lf 2039929)) (node (node (lf 46730922074131) (lf 900799095412162576) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 1117010363386036310) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 8707610890496253411364) (lf 51132995575837) (lf 51132995575837)) (lf 2056439)) (node (node (lf 14698111115) (lf 1008889886931681304) (lf 14698111115) (lf 14698111115)) (node (lf 4094009373) (lf 122607492825138) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 114360618450986) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 10805813393) (lf 837769590141796396) (lf 10805813393) (lf 10805813393)) (node (lf 129207314768011) (lf 1062930883167813640) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 8560280145480326545468) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 15369314469) (lf 109956397858860) (lf 15369314469) (lf 15369314469)) (node (lf 100949364644900102929465358) (lf 945853783786012680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 115462680232016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 702640716170477700) (lf 123151745122339) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723173) (lf 1008916275210747976) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832803989) (lf 8560136003903971360780) (lf 14832803989) (lf 14832803989)) (lf 8255135803)) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 666609717040283660) (lf 3825655849) (lf 3825655849)) (node (lf 794719) (lf 8560136017098110894116) (lf 794719) (lf 794719)) (lf 141304157634784)) (node (node (lf 88521223348365) (lf 837755300114546716) (lf 88521223348365) (lf 88521223348365)) (node (lf 15302459524) (lf 1044946171204460618) (lf 15302459524) (lf 15302459524)) (node (lf 66528037642343) (lf 127555295051826) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 117653516173356) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192781) (lf 1062960569982205960) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 14764900444) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 123156241973344) (lf 44531361882121) (lf 44531361882121)) (node (lf 925713) (lf 1008926169741606988) (lf 925713) (lf 925713)) (node (lf 104576584825608357357895706) (lf 1062926485658894348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366077)) (node (node (lf 1253401) (lf 83567984345112) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 1004411578487455764) (lf 12416524441) (lf 12416524441)) (node (lf 1013431976714698912) (lf 1062939679798427684) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293453)) (node (node (lf 778273) (lf 1116978477548830748) (lf 778273) (lf 778273)) (node (lf 118210990497927) (lf 15571083368) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899561) (lf 8560226100085774745656) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 1117012562409111596) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329702032) (lf 7453151215494289850380) (lf 123159329702032) (lf 123159329702032)) (lf 7986798679)) (node (node (lf 10134659219) (lf 79169937834000) (lf 10134659219) (lf 10134659219)) (node (lf 12685041829) (lf 1008926169741606990) (lf 12685041829) (lf 12685041829)) (node (lf 68725718605909) (lf 114359142055956) (lf 68725718605909) (lf 68725718605909)) (lf 1153060608667254972)) (node (node (lf 1946378251) (lf 1008889885857775640) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 945846088077295652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 101166478721066) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 999887088542466190) (lf 92364211847208) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127557309112518) (lf 1044912086343319560) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726091) (lf 8707755018878469062716) (lf 15906726091) (lf 15906726091)) (lf 3178833))) (node (node (node (lf 13624369291) (lf 89619861700624) (lf 13624369291) (lf 13624369291)) (node (lf 3020251173) (lf 981884781841825846) (lf 3020251173) (lf 3020251173)) (node (lf 133605092909203) (lf 7305676342096147333132) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259515448)) (node (node (lf 10182981044251920580612) (lf 963849490866470928) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512781245968695318) (lf 1135026961187209306) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 105180088500219139439820828) (lf 93469494558756) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2023647)) (node (node (lf 15944730714125) (lf 756690502258327580) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1062972119954849848) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 127554758180906) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 15100813457) (lf 954863182198259756) (lf 15100813457) (lf 15100813457)) (node (lf 128657491845258) (lf 846766893925957640) (lf 128657491845258) (lf 128657491845258)) (node (lf 68726792233005) (lf 111063962566726) (lf 68726792233005) (lf 68726792233005)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 1116992771199516716) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 1062939679260966920) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817700) (lf 127556637229126) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143932939) (lf 89620398571544) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741897609229) (lf 109956397891656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970819895442) (lf 97865930522636) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 141303956185273)) (node (node (lf 10537312403) (lf 963849490866487312) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 122607492284424) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 97867541135396) (lf 121510733455517) (lf 121510733455517)) (lf 8658067553)) (node (node (lf 51131384569877) (lf 85767141818396) (lf 51131384569877) (lf 51131384569877)) (node (lf 499769) (lf 122608163913788) (lf 499769) (lf 499769)) (node (lf 6912794663) (lf 101167015591986) (lf 6912794663) (lf 6912794663)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 1117002666804314156) (lf 12282306727) (lf 12282306727)) (node (lf 62127843434573) (lf 1044936275599491080) (lf 62127843434573) (lf 62127843434573)) (node (lf 8657969257) (lf 8707854109065387671632) (lf 8657969257) (lf 8657969257))) (node (node (lf 1171471) (lf 7516741676) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 119852807864396) (lf 16040386703) (lf 16040386703)) (node (lf 1108007568553951430) (lf 8560199054298754662412) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846315739)) (node (node (lf 5838921751) (lf 8264843990133075312664) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 1004417075508805644) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 111061680865316) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 121506572181645) (lf 981870486714155036) (lf 121506572181645) (lf 121506572181645)) (node (lf 43435608825863) (lf 1004423677142073424) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500738633) (lf 8560136028093227171896) (lf 66527500738633) (lf 66527500738633)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 2751766537) (lf 1008922871206674476) (lf 2751766537) (lf 2751766537)) (node (lf 62127843385361) (lf 14764703752) (lf 62127843385361) (lf 62127843385361)) (lf 1126035163082014898)) (node (node (lf 87970662170764) (lf 684626315713904656) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550856883) (lf 1117015860944044108) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 93468420816916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792886373586534460)) (node (node (lf 10330428900450345598984) (lf 1008889885857513496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 7453331373773036159014) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 10551960966120767406094) (lf 92364211585064) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 126458200121478) (lf 1062972122370768988) (lf 126458200121478) (lf 126458200121478)) (node (lf 1049465172316979368) (lf 129754720993336) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260747))) (node (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 127555698237606) (lf 136347495825452) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438020456222141603906) (lf 6272631652368769122316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130743)) (node (node (lf 14161207443) (lf 1008885487811002384) (lf 14161207443) (lf 14161207443)) (node (lf 12416491669) (lf 138546787516494) (lf 12416491669) (lf 12416491669)) (node (lf 53332555767885) (lf 129752305074196) (lf 53332555767885) (lf 53332555767885)) (lf 1007727)) (node (node (lf 10537361555) (lf 1008889885857792024) (lf 10537361555) (lf 10537361555)) (node (lf 1126002723126591642) (lf 1062939679261450276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 8707709972986590625834) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 2214797329) (lf 92366493564968) (lf 2214797329) (lf 2214797329)) (node (lf 50032947060747) (lf 828743699054886920) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772246187) (lf 8707800054874742849596) (lf 15772246187) (lf 15772246187)) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 954865381221548076) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 909820588183601160) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554371817700) (lf 8560226109981379395658) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42334217805837) (lf 92369915838504) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009381) (lf 109958679593032) (lf 4094009381) (lf 4094009381)) (node (lf 51132995624981) (lf 7453313345080875483148) (lf 51132995624981) (lf 51132995624981)) (lf 136905708339384)) (node (node (lf 117108525703317) (lf 1116971880478785552) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 122609640030216) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 101166076067876) (lf 139103322218653) (lf 139103322218653)) (lf 1056889)) (node (node (lf 85837127663781805736280076) (lf 85769423519772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 1004423676470984774) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 111062620389426) (lf 15638257831) (lf 15638257831)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 117653516156972) (lf 15503646887) (lf 15503646887)) (node (lf 44535523123217) (lf 990895278289027080) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986913395) (lf 1062963869054238800) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 100066497790006) (lf 9731956875) (lf 9731956875)) (node (lf 15973269646) (lf 138546787237964) (lf 15973269646) (lf 15973269646)) (node (lf 9076798001593970114710) (lf 115458116829196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099)) (node (node (lf 14429659287) (lf 756688303235072024) (lf 14429659287) (lf 14429659287)) (node (lf 66524279021593) (lf 747678908379611156) (lf 66524279021593) (lf 66524279021593)) (node (lf 12986944728738600452128) (lf 8560226089090658467876) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3358983)) (node (node (lf 8117288054694580748428) (lf 1134992876326453276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883271) (lf 990907373118521426) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807456308923179341512744) (lf 8707755016679445807160) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506497))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 40133315338247) (lf 40133315338247)) (node (lf 3825541129) (lf 981902372551442476) (lf 3825541129) (lf 3825541129)) (node (lf 101553901350691461298454544) (lf 1062970465587003400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13724936103172250681428)) (node (node (lf 114359947894926) (lf 702640714223419408) (lf 114359947894926) (lf 114359947894926)) (node (lf 16308986035) (lf 963886874261880910) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956382669815962) (lf 97866467393556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653501)) (node (node (lf 828750302635278484) (lf 819738700165857304) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 32439015923739) (lf 1004423673115541524) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 8707773021182350671910) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 1826977) (lf 1008898681950535720) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 765688905285599240) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1044936276405190712) (lf 1925227) (lf 1925227)) (lf 3490125))) (node (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380184383522) (lf 900819988549009462) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 133605092925651) (lf 8560027917512914272268) (lf 133605092925651) (lf 133605092925651)) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 819734304535265296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 981902374027870294) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332555702301) (lf 6789149506826970382372) (lf 53332555702301) (lf 53332555702301)) (lf 2105591)) (node (node (lf 12550627475) (lf 963853890657894424) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1044928579018416170) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 7674755355251759988778) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 6509830161) (lf 1008898683024703528) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 9932275720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 127555966140476) (lf 68726792478797) (lf 68726792478797)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1116994970222805036) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285802504204) (lf 1044928579017981960) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1958123) (lf 129755928952906) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720907) (lf 100066497314860) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315365933) (lf 1008916274136858696) (lf 7315365933) (lf 7315365933)) (node (lf 14832804051) (lf 828739305035202572) (lf 14832804051) (lf 14832804051)) (lf 8389615723)) (node (node (lf 14295474325) (lf 963849492611383312) (lf 14295474325) (lf 14295474325)) (node (lf 1107986675685179542) (lf 127550328922120) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135030266232520860) (lf 7305757420083579682852) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050873)) (node (node (lf 121506572230805) (lf 9150404801462079504412) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674885) (lf 13556768842) (lf 15369674885) (lf 15369674885)) (node (lf 15503777959) (lf 115460666966066) (lf 15503777959) (lf 15503777959)) (lf 3408183))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 136347495530540) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1062958370958917640) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 14093811794) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171591) (lf 10939662414) (lf 1171591) (lf 1171591)) (node (lf 7583670289) (lf 981902372551442508) (lf 7583670289) (lf 7583670289)) (node (lf 51133398212635) (lf 9396191244) (lf 51133398212635) (lf 51133398212635)) (lf 68727732019261)) (node (node (lf 14429642887) (lf 819738698689380376) (lf 14429642887) (lf 14429642887)) (node (lf 101717107875993) (lf 1004400583371014164) (lf 101717107875993) (lf 101717107875993)) (node (lf 141302345474257) (lf 129753378816036) (lf 141302345474257) (lf 141302345474257)) (lf 3260681)) (node (node (lf 8117414157133615890572) (lf 1008892085954936860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 14764728412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 7748569360841078079544) (lf 136904835915945) (lf 136904835915945)) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 1135024762163740716) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027391120) (lf 6567707499954620760076) (lf 14027391120) (lf 14027391120)) (lf 2023543)) (node (node (lf 3422724115) (lf 819734300642869264) (lf 3422724115) (lf 3422724115)) (node (lf 12685090995) (lf 117655261069390) (lf 12685090995) (lf 12685090995)) (node (lf 68725987057755) (lf 103364025614356) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606779068)) (node (node (lf 101165808427156) (lf 837753101091291160) (lf 101165808427156) (lf 101165808427156)) (node (lf 103916399648939) (lf 765702102982148132) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 11141021734) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 1237135) (lf 819747498674798632) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 909804095508938760) (lf 15638012103) (lf 15638012103)) (node (lf 7181262891) (lf 7748524327043827548220) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 15772115115) (lf 9150539923744552026166) (lf 15772115115) (lf 15772115115)) (node (lf 133604958691475) (lf 8707610877302113878028) (lf 133604958691475) (lf 133604958691475)) (lf 66528440393833)) (node (node (lf 46731190542357) (lf 900799097828081680) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 1008926170815397978) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 6936741473815424745508) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 14698373275) (lf 1116976278525575192) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 12348809272) (lf 8389107757) (lf 8389107757)) (node (lf 1941733) (lf 8560226092389193351210) (lf 1941733) (lf 1941733)) (lf 3227943)) (node (node (lf 15100813469) (lf 900819985864507436) (lf 15100813469) (lf 15100813469)) (node (lf 15705260235) (lf 81371645247496) (lf 15705260235) (lf 15705260235)) (node (lf 68727060930605) (lf 8707854098070271393852) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)))) (node (node (node (node (lf 729663413244969092) (lf 3162467) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1026913085091496068) (lf 954873077803057196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929432590) (lf 11945787400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 120960238452816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79174300680324) (lf 123156241842220) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403915789) (lf 1117002666804641864) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574963860) (lf 8707709956493916209164) (lf 120960574963860) (lf 120960574963860)) (lf 16980599027)) (node (node (lf 1677910023) (lf 1116971880479064080) (lf 1677910023) (lf 1677910023)) (node (lf 3825655833) (lf 1004384090159480844) (lf 3825655833) (lf 3825655833)) (node (lf 778331) (lf 8707709969688055742500) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 121506840682645) (lf 9150422815860589019164) (lf 121506840682645) (lf 121506840682645)) (node (lf 125358554284164) (lf 1062960569982378058) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129454243913) (lf 129754318340146) (lf 62129454243913) (lf 62129454243913)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 7046766631) (lf 123151745400876) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395921) (lf 13959299080) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 136350381572208) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862324903952) (lf 119854284357708) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 121510733439179) (lf 6936714443421567451156) (lf 121510733439179) (lf 121510733439179)) (lf 68727329235005)) (node (node (lf 13745439023113) (lf 83568118562840) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 909808494965243924) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 6936804525309719674918) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178773)) (node (node (lf 221207) (lf 819747494782402600) (lf 221207) (lf 221207)) (node (lf 126458200129735) (lf 15838576735) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108474212521) (lf 8707800052675719594040) (lf 128108474212521) (lf 128108474212521)) (lf 3375433))) (node (node (node (lf 79791760605869320014209028) (lf 3539321) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101166412513444) (lf 1135026961187029036) (lf 101166412513444) (lf 101166412513444)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 10403094675) (lf 79170072051728) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 119854284357710) (lf 12685041813) (lf 12685041813)) (node (lf 51133398294557) (lf 8117504222524730900500) (lf 51133398294557) (lf 51133398294557)) (lf 1056887)) (node (node (lf 3959660571) (lf 83570400526360) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 11006631972) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 8707691958588081111082) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 1318945) (lf 1008898681950797864) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1062926485121237000) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8560199080687033729084) (lf 15906726059) (lf 15906726059)) (lf 3211601))) (node (node (node (lf 13624500363) (lf 79169333854224) (lf 13624500363) (lf 13624500363)) (node (lf 4094009387) (lf 1008906379606097974) (lf 4094009387) (lf 4094009387)) (node (lf 133605361344659) (lf 7674611223571009454092) (lf 133605361344659) (lf 133605361344659)) (lf 13872496543863466164280)) (node (node (lf 10182981046450943836164) (lf 981863889644388368) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512781245968597014) (lf 1117015860944175200) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 123709890978005) (lf 8560054952304818077732) (lf 123709890978005) (lf 123709890978005)) (lf 1958111)) (node (node (lf 18143888187405) (lf 756690506821730332) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 12617244732) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 129753781469226) (lf 7986815079) (lf 7986815079)) (lf 3244331)) (node (node (lf 303139) (lf 963870381587218476) (lf 303139) (lf 303139)) (node (lf 51132727140427) (lf 891802890870751240) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630988) (lf 8707773038774536716358) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 1135007169977434156) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 90167738400776) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371817700) (lf 129755660517446) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 24740957921293) (lf 89620399128600) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 954873077803089992) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970954113170) (lf 8707664920497642422284) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 140754200477928)) (node (node (lf 14295408787) (lf 981863889644404752) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 122608163454984) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 6936804524210208047140) (lf 139103053766813) (lf 139103053766813)) (lf 1056893)) (node (node (lf 51131384569869) (lf 954848888547016732) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441222253529727008) (lf 945864779774967878) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040927463) (lf 103366038880306) (lf 16040927463) (lf 16040927463)) (lf 3326257))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 1135017065582231596) (lf 11342766215) (lf 11342766215)) (node (lf 44535523155985) (lf 1062950674377408520) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 990906275016179792) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301739535) (lf 136347495268387) (lf 5301739535) (lf 5301739535)) (node (lf 11409866894) (lf 123151745400908) (lf 11409866894) (lf 11409866894)) (node (lf 999917328870719638) (lf 114358605185036) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846315707)) (node (node (lf 10268893331) (lf 702645112269930520) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 9396019212) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 8707773020082839044132) (lf 1827031) (lf 1827031)) (lf 3252619)) (node (node (lf 121508719730837) (lf 1008892084881031196) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687899719) (lf 1062972121565462608) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 8707709980683172020280) (lf 66528037642313) (lf 66528037642313)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3178869) (lf 11208417415) (lf 11208417415)) (node (lf 7046766629) (lf 116555749425196) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 15570108424) (lf 62128917192721) (lf 62128917192721)) (lf 68727597867123)) (node (node (lf 936836693155233932) (lf 9150269686876188377104) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388627) (lf 1135030259721961548) (lf 12282388627) (lf 12282388627)) (node (lf 8191345281055680184474) (lf 7305712375291212873748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180221)) (node (node (lf 10330428900450345582600) (lf 83570400264216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 9932890132) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 103365233573926) (lf 942183) (lf 942183)) (lf 3326229)) (node (node (lf 1319067) (lf 954855485616783400) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 122610311397468) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 12348981304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342667))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 127555698237604) (lf 138546787516460) (lf 127555698237604) (lf 127555698237604)) (node (lf 102158438002440724053245970) (lf 6789140486433576091660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279)) (node (node (lf 12013756563) (lf 79172353753104) (lf 12013756563) (lf 12013756563)) (node (lf 12684927125) (lf 8265123246295321624660) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057749) (lf 9933062164) (lf 68725987057749) (lf 68725987057749)) (lf 974943)) (node (node (lf 10537361547) (lf 83570400542744) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 14966636582) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 846770196219133994) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 270361) (lf 954855487496159272) (lf 270361) (lf 270361)) (node (lf 58829040082955) (lf 846758097832804360) (lf 58829040082955) (lf 58829040082955)) (node (lf 1941613) (lf 936852084371357756) (lf 1941613) (lf 1941613)) (lf 3195219)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 10773096719422698307588) (lf 981886979388424236) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59929625468941) (lf 936842186350477320) (lf 59929625468941) (lf 59929625468941)) (node (lf 16913375460) (lf 8707800062571324244042) (lf 16913375460) (lf 16913375460))) (node (node (lf 80999653353768227677749252) (lf 92363473387560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 1117002666804346952) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158293) (lf 7674674273965792755724) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315186360)) (node (node (lf 10268876933) (lf 1134986279256702992) (lf 10268876933) (lf 10268876933)) (node (lf 828762948696850582) (lf 778248) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103053717661) (lf 8560118002699601379364) (lf 139103053717661) (lf 139103053717661)) (lf 8657969249)) (node (node (lf 85837127663780156267462668) (lf 1116978477548273692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674953) (lf 1062972120894373958) (lf 15369674953) (lf 15369674953)) (node (lf 16040911047) (lf 8117477217419641045042) (lf 16040911047) (lf 16040911047)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 119852807847980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 1062952873400696840) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255348851) (lf 120960372670546) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 102265521045562) (lf 9731956871) (lf 9731956871)) (node (lf 368681) (lf 981901273039798348) (lf 368681) (lf 368681)) (node (lf 1794139) (lf 120955675049996) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 12282159251) (lf 6715371531134182948888) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 1004393986301149204) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695200) (lf 8707800041680603316260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 8265096193911231774748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768226848834) (lf 1004423677276291154) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 7674755362948341383224) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522881))) (node (node (node (lf 40133852209159) (lf 3309941) (lf 40133852209159) (lf 40133852209159)) (node (lf 7046897705) (lf 1008923970718318636) (lf 7046897705) (lf 7046897705)) (node (lf 123709085524113) (lf 1062977062656868360) (lf 123709085524113) (lf 123709085524113)) (lf 13724918087124272316500)) (node (node (lf 114359947894924) (lf 9150287701274697891856) (lf 114359947894924) (lf 114359947894924)) (node (lf 102816619585683) (lf 1008922871206674510) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 8560090972305744085012) (lf 1810525) (lf 1810525)) (lf 139104127525053)) (node (node (lf 87971199107220) (lf 7822239225953552613400) (lf 87971199107220) (lf 87971199107220)) (node (lf 67623924949035) (lf 1044916484390510612) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 114360350015526) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 1269911) (lf 92366493286440) (lf 1269911) (lf 1269911)) (node (lf 57729796874249) (lf 828739301008310280) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 1062950674914705464) (lf 7315742795) (lf 7315742795)) (lf 3359055))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 10994736873683535806474) (lf 100063074943030) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 118211795902611) (lf 8707601870102859120652) (lf 118211795902611) (lf 118211795902611)) (lf 16577650871)) (node (node (lf 1220629) (lf 9150404794865009737744) (lf 1220629) (lf 1220629)) (node (lf 103366039732372) (lf 1008923971792142422) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725987057693) (lf 6936723459416915230756) (lf 68725987057693) (lf 68725987057693)) (lf 2105583)) (node (node (lf 14698111123) (lf 8265123213309972791320) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 11946156082) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 8707773023381373927466) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 794657) (lf 1116985074618597416) (lf 794657) (lf 794657)) (node (lf 99740291233316286277107722) (lf 990873288056143880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478765) (lf 129754989428796) (lf 68726792478765) (lf 68726792478765)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1135009369000722476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523139655) (lf 1062942977795899400) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958119) (lf 13556940874) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720901) (lf 100060054863916) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234829) (lf 109958679609416) (lf 7315234829) (lf 7315234829)) (node (lf 121510330785941) (lf 7674692288364302270476) (lf 121510330785941) (lf 121510330785941)) (lf 8389615707)) (node (node (lf 14295408773) (lf 981863891120898064) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 129757338238984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135028616763703452) (lf 7674692301558441803812) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249050849)) (node (node (lf 103914386186381) (lf 837755297698627612) (lf 103914386186381) (lf 103914386186381)) (node (lf 15302557896) (lf 14966931530) (lf 15302557896) (lf 15302557896)) (node (lf 9076870068535266164902) (lf 8560235103986494619698) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 138546787221548) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418185) (lf 13556596744) (lf 62127843418185) (lf 62127843418185)) (node (lf 8255332403) (lf 127558113624156) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 117658683834454) (lf 1187857) (lf 1187857)) (node (lf 335889) (lf 1008923970718318668) (lf 335889) (lf 335889)) (node (lf 67626072629275) (lf 8707854071681992327180) (lf 67626072629275) (lf 67626072629275)) (lf 68727731888189)) (node (node (lf 14429905047) (lf 837753097467297816) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 828743701672427540) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890896033) (lf 11006804004) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 270363) (lf 9150593952646429409308) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 14967079004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 114361557975096) (lf 128108608430249) (lf 128108608430249)) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1008926169741606956) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097808) (lf 6936642381429482881036) (lf 15034097808) (lf 15034097808)) (lf 8121147479)) (node (node (lf 5570207763) (lf 837748699420786704) (lf 5570207763) (lf 5570207763)) (node (lf 12416606373) (lf 1117010363385823310) (lf 12416606373) (lf 12416606373)) (node (lf 53332555816989) (lf 111060607123476) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513899808129212)) (node (node (lf 1269787) (lf 900803495874592792) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 846766896274964516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 97867943788586) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 1826967) (lf 9150404808059149271080) (lf 1826967) (lf 1826967)) (node (lf 128107132035271) (lf 9395339272) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 108864268189756) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 129205167022219) (lf 963870383332311094) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 6789167508031340363788) (lf 133605361377491) (lf 133605361377491)) (lf 70926621122665)) (node (node (lf 46730922074117) (lf 79170072313872) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437233557518980268054) (lf 9150593986731289870426) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 68725718491165) (lf 7305676355290286866468) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 8043618171440365453450) (lf 1134990677303492632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 14966784056) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 8707800044979138199594) (lf 15906676901) (lf 15906676901)) (lf 3260711)) (node (node (lf 10805780625) (lf 100060658843692) (lf 10805780625) (lf 10805780625)) (node (lf 14631395466) (lf 765702099425329160) (lf 14631395466) (lf 14631395466)) (node (lf 62129722466349) (lf 8707908141265799938108) (lf 62129722466349) (lf 62129722466349)) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 981894675969933356) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 846777889042399240) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 127557308317776) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771571798154) (lf 123151745310764) (lf 85771571798154) (lf 85771571798154)) (node (lf 59927477723149) (lf 1135017065582559304) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 3691192343) (lf 1134986279256981520) (lf 3691192343) (lf 3691192343)) (node (lf 8120639543) (lf 738667311078342668) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 846766897684250660) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 103914654638221) (lf 9297996768450533867548) (lf 103914654638221) (lf 103914654638221)) (node (lf 15302557828) (lf 1062972121162809418) (lf 15302557828) (lf 15302557828)) (node (lf 66527500755017) (lf 11946328114) (lf 66527500755017) (lf 66527500755017)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 7516831788) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 1044949469739221000) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315731) (lf 15570206824) (lf 16846315731) (lf 16846315731))) (node (node (lf 5435957257) (lf 5756068777307456864272) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1117012562409111628) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 90169885884436) (lf 121510733439131) (lf 121510733439131)) (lf 68726792364093)) (node (node (lf 18143619751945) (lf 954846689523761176) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 1004413777510744084) (lf 16711622809) (lf 16711622809)) (node (lf 9445746397716005126304) (lf 101166210285606) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195157)) (node (node (lf 221199) (lf 837761893560320040) (lf 221199) (lf 221199)) (node (lf 117661167575174) (lf 15839518828) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835670185) (lf 115461069619256) (lf 136904835670185) (lf 136904835670185)) (lf 3162443))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 123152819290156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 50033618231379) (lf 81373255860236) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803)) (node (node (lf 12013707411) (lf 954842291477250064) (lf 12013707411) (lf 12013707411)) (node (lf 12013838485) (lf 123152819290190) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605901) (lf 115458653700116) (lf 68725718605901) (lf 68725718605901)) (lf 1056879)) (node (node (lf 6107144219) (lf 1116976278525280280) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486450858) (lf 14966620196) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1089999768121016482) (lf 7674692304856976687146) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3440927)) (node (node (lf 2214830105) (lf 92366493548584) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 738671705165299720) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 114361826410556) (lf 16040943819) (lf 16040943819)) (lf 3244369))) (node (node (node (lf 7453250302387237781643) (lf 89619861979152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 1116992771199991862) (lf 3020251149) (lf 3020251149)) (node (lf 1089990970954121427) (lf 93467883945996) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 13872528070710259417144)) (node (node (lf 10182981046451145187332) (lf 1008885487811264528) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437512780695877238806) (lf 1135030259722092640) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139103322218715) (lf 8707628904894762926116) (lf 139103322218715) (lf 139103322218715)) (lf 1153058960071049438)) (node (node (lf 51129505521677) (lf 819740897712635932) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021021) (lf 14966816828) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 11409457194) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 319523) (lf 981884780365135916) (lf 319523) (lf 319523)) (node (lf 59928820162635) (lf 909817289648668680) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824881924623630630956) (lf 114362497499206) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 900822184887795756) (lf 1400995) (lf 1400995)) (node (lf 59929625501773) (lf 1062940778772611080) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906717924) (lf 13288505414) (lf 15906717924) (lf 15906717924))) (node (node (lf 42333143965709) (lf 89620667007004) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723179) (lf 981894675969966152) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 6936804511016068513804) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 86321931657349) (lf 1008885487811280912) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 111057050353672) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218709) (lf 7305739405685070168100) (lf 139103322218709) (lf 139103322218709)) (lf 8658034801)) (node (node (lf 85837127537679366701088780) (lf 963856087935975452) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 13288333382) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 108863597101106) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 5235114028) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412361) (lf 909830483788398600) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991999184976) (lf 8707908152260916215888) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 136350381572140) (lf 5301723147) (lf 5301723147)) (node (lf 15973302438) (lf 7516831820) (lf 15973302438) (lf 15973302438)) (node (lf 1108007568553951382) (lf 8560226075896518934540) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846250203)) (node (node (lf 10268893319) (lf 9150287705672744402968) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 14966423564) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 909817292467552292) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 121508719730829) (lf 85769423781916) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 14093639762) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500509225) (lf 7674737348549831868472) (lf 66527500509225) (lf 66527500509225)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3195253) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 1117009263874179116) (lf 31338833158153) (lf 31338833158153)) (node (lf 101553901350691461298487368) (lf 15838576648) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 68727597867093)) (node (node (lf 114358941237388) (lf 702640709660016656) (lf 114358941237388) (lf 114358941237388)) (node (lf 16308953267) (lf 136347495825484) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675162) (lf 7453286327881157722132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 101715094462613) (lf 1116976278525018136) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624059232307) (lf 14966489108) (lf 67624059232307) (lf 67624059232307)) (node (lf 843811) (lf 8560136018197622521894) (lf 843811) (lf 843811)) (lf 3375385)) (node (node (lf 1319063) (lf 963862685005742120) (lf 1319063) (lf 1319063)) (node (lf 57729796874311) (lf 129757338304620) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129196200) (lf 8707854095871248138296) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375437))) (node (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 1135043453861691436) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 7674584201973245181964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247)) (node (node (lf 14161240211) (lf 1116971880478507024) (lf 14161240211) (lf 14161240211)) (node (lf 103366442500260) (lf 1008922872280514644) (lf 103366442500260) (lf 103366442500260)) (node (lf 53332555767837) (lf 8560280123490093989908) (lf 53332555767837) (lf 53332555767837)) (lf 14093889000144529899614)) (node (node (lf 12550643867) (lf 954846691403137048) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 11409285162) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 8560181056392919564330) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 6509830169) (lf 963862686750916648) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 891794094777597960) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 115461338054716) (lf 62129722712141) (lf 62129722712141)) (lf 3227987)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 10773348923201055662114) (lf 1008908577555300396) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12249124497688531386380) (lf 11408850952) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 120959835799626) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 92369916395560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 1135017065582264392) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045589) (lf 101164465455116) (lf 64327672045589) (lf 64327672045589)) (lf 140754200363192)) (node (node (lf 14295441557) (lf 954842293356625936) (lf 14295441557) (lf 14295441557)) (node (lf 1107986675685277862) (lf 1826824) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1135030266232520916) (lf 8707691955289546227748) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1056881)) (node (node (lf 85837127663781805736230924) (lf 1134992876326191132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295834757) (lf 1004417079669555274) (lf 14295834757) (lf 14295834757)) (node (lf 16040911015) (lf 7748569357542543196210) (lf 16040911015) (lf 16040911015)) (lf 3326259))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 123151745384492) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 909835981346619400) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 127557442535506) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187983) (lf 138546787221539) (lf 1187983) (lf 1187983)) (node (lf 368657) (lf 1008922871206674508) (lf 368657) (lf 368657)) (node (lf 51133398278219) (lf 127552744914956) (lf 51133398278219) (lf 51133398278219)) (lf 68727732084845)) (node (node (lf 14429642899) (lf 756688307798474776) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 765693306889125908) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095471648) (lf 120957285662756) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 9298113862040845713436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 1044950569250971730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 111063023042616) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766601) (lf 117655261069356) (lf 7046766601) (lf 7046766601)) (node (lf 15034097864) (lf 6051198665889813790732) (lf 15034097864) (lf 15034097864)) (lf 13724936101522781798484)) (node (node (lf 1204243) (lf 756683905188560912) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 116555749425230) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 101165002326036) (lf 53332555817045) (lf 53332555817045)) (lf 1153060609606910172)) (node (node (lf 101165338640532) (lf 819738702581776408) (lf 101165338640532) (lf 101165338640532)) (node (lf 11585104750433446281242) (lf 1062972117538930708) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990885) (lf 127554489745446) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 1269903) (lf 1116985074618040360) (lf 1269903) (lf 1269903)) (node (lf 12101532530700077023240) (lf 846753699786227720) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742763) (lf 7453376421863937851452) (lf 7315742763) (lf 7315742763)) (lf 3408207))) (node (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 1116992771199696950) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361361107) (lf 738667312487628812) (lf 133605361361107) (lf 133605361361107)) (lf 9150697582724241866934)) (node (node (lf 15944596496403) (lf 837748703044780048) (lf 15944596496403) (lf 15944596496403)) (node (lf 103366442385556) (lf 9298167937122211463254) (lf 103366442385556) (lf 103366442385556)) (node (lf 68725718556749) (lf 91270471270436) (lf 68725718556749) (lf 68725718556749)) (lf 2105567)) (node (node (lf 12550627467) (lf 981868289167409176) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 14966734898) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 909820591002435626) (lf 1908965) (lf 1908965)) (lf 3162407)) (node (node (lf 10805813401) (lf 1134999473396514856) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 1044916484389896200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722662989) (lf 12617416764) (lf 62129722662989) (lf 62129722662989)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 11342749829) (lf 109956263641132) (lf 11342749829) (lf 11342749829)) (node (lf 100949364644900102929465414) (lf 909824986230177800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211053) (lf 8707908148962381332554) (lf 7584211053) (lf 7584211053))) (node (node (lf 702640716170477700) (lf 10939383852) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124849165) (lf 8265123239698251857992) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 103363488743436) (lf 14295916693) (lf 14295916693)) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 1008885488885170192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 14966226952) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 103365099356196) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249018081)) (node (node (lf 121506572230797) (lf 7822257242551085383708) (lf 121506572230797) (lf 121506572230797)) (node (lf 14228717700) (lf 990902975072010314) (lf 14228717700) (lf 14228717700)) (node (lf 1908841) (lf 120958225186866) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 3825541159) (lf 116553870327852) (lf 3825541159) (lf 3825541159)) (node (lf 44535388905489) (lf 1044946171204288520) (lf 44535388905489) (lf 44535388905489)) (node (lf 7718199347) (lf 129757136912476) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 119857707090010) (lf 1140957193) (lf 1140957193)) (node (lf 925737) (lf 1135024762163740748) (lf 925737) (lf 925737)) (node (lf 104576584825608357357961242) (lf 8707908114877520871436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329366109)) (node (node (lf 7896026202252887867526) (lf 900803493190008856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 891794096455729172) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564942032) (lf 8707908128071660404772) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244301)) (node (node (lf 270359) (lf 9298167905236374257692) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 15570108511) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 8117504242315940200504) (lf 136904835899593) (lf 136904835899593)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 119854284357676) (lf 128105521160359) (lf 128105521160359)) (node (lf 123159329702032) (lf 7305577262904345001996) (lf 123159329702032) (lf 123159329702032)) (lf 8121147447)) (node (node (lf 5570453523) (lf 900799095143497744) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 1135024762163740750) (lf 12416606357) (lf 12416606357)) (node (lf 51133398294605) (lf 909808496374530068) (lf 51133398294605) (lf 51133398294605)) (lf 1139548160517701820)) (node (node (lf 1946378259) (lf 981868287690899480) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 909817291058266148) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 6936804527508742930474) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 1826959) (lf 900812291967615016) (lf 1826959) (lf 1826959)) (node (lf 15638077641) (lf 990868890009567240) (lf 15638077641) (lf 15638077641)) (node (lf 16846266603) (lf 8117459208518689669180) (lf 16846266603) (lf 16846266603)) (lf 3539279))) (node (node (node (lf 11476885643) (lf 79167790276624) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 8265123229802647207990) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 6936741460621285212172) (lf 120410953375891) (lf 120410953375891)) (lf 66528306077753)) (node (node (lf 10182981046451145187346) (lf 954842291477512208) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11437512781245968695334) (lf 1117012562409291866) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 105181121531399715726983244) (lf 7674611236765148987428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2023663)) (node (node (lf 1286173) (lf 9298275989428408090648) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1004423675531460664) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876133) (lf 936842188766707754) (lf 1876133) (lf 1876133)) (lf 3309863)) (node (node (lf 15100813465) (lf 100060793061420) (lf 15100813465) (lf 15100813465)) (node (lf 15705137290) (lf 828752495148040200) (lf 15705137290) (lf 15705137290)) (node (lf 59930162339885) (lf 1062952873937961020) (lf 59930162339885) (lf 59930162339885)) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 1008916274136809516) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523156041) (lf 936849882931986440) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657969261) (lf 129756331606096) (lf 8657969261) (lf 8657969261))) (node (node (lf 85771370446980) (lf 7516553251) (lf 85771370446980) (lf 85771370446980)) (node (lf 11476983951) (lf 116553870327884) (lf 11476983951) (lf 11476983951)) (node (lf 12618104422856248672278) (lf 8707754992490189996044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 5838675991) (lf 702645107706527768) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 765688908842614796) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 108862657576996) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 121506840682637) (lf 9298059818845317169180) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 13959422032) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 7674692312553558081592) (lf 66527500754985) (lf 66527500754985)) (lf 3522875))) (node (node (node (lf 79187223900077411688054791) (lf 3441009) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 136347495546924) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 1062963868517138440) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 15838642284) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 684626311150501904) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289920813158002606098) (lf 1135026961187029068) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 8707601874500905631764) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658288700)) (node (node (lf 31337759285257) (lf 963853888912719896) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614182553) (lf 1004417076045676564) (lf 136901614182553) (lf 136901614182553)) (node (lf 1153045214564843680) (lf 8707691956389057855526) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227925)) (node (node (lf 188431) (lf 900812289283031080) (lf 188431) (lf 188431)) (node (lf 126457260597382) (lf 950367) (lf 126457260597382) (lf 126457260597382)) (node (lf 1117020816129425608) (lf 120958627840056) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211))) (node (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580068) (lf 1117015860944044076) (lf 127554691580068) (lf 127554691580068)) (node (lf 50033618214931) (lf 8707529812508821061644) (lf 50033618214931) (lf 50033618214931)) (lf 16712130791)) (node (node (lf 14161191059) (lf 963849490866208784) (lf 14161191059) (lf 14161191059)) (node (lf 12685090981) (lf 1117015860944044110) (lf 12685090981) (lf 12685090981)) (node (lf 51133398229021) (lf 120956211920916) (lf 51133398229021) (lf 51133398229021)) (lf 1056863)) (node (node (lf 6107389979) (lf 1134990677303197720) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486450842) (lf 990882084351082532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 103365502009386) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 270365) (lf 1134999473396219944) (lf 270365) (lf 270365)) (node (lf 58829174317131) (lf 765693303332175880) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250187) (lf 8117504244514963456060) (lf 16846250187) (lf 16846250187)) (lf 3260753))) (node (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 7315234859) (lf 900822185156345914) (lf 7315234859) (lf 7315234859)) (node (lf 981902380739747986) (lf 8560054939110678544396) (lf 981902380739747986) (lf 981902380739747986)) (lf 13872528070710125199416)) (node (node (lf 86321931657363) (lf 79172354015248) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957927) (lf 1135043453861691504) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 7305712384087305895972) (lf 123709890977949) (lf 123709890977949)) (lf 8658067577)) (node (node (lf 33537050976269) (lf 900805692213264412) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 1004423675799896124) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 8707908131370195288106) (lf 7047274535) (lf 7047274535)) (lf 3178801)) (node (node (lf 352291) (lf 1008906378532012076) (lf 352291) (lf 352291)) (node (lf 44535388921869) (lf 11006148616) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 8707800060372300988486) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p27177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148c26244c98a46132229cc5210a7114de29085368a7b148429e4f1d8aea3bb277ec2071e393a1e2928e869d0b00bc72f4e6d840a39b23a9c0d3057e3bf407d40a38a3214b440788650ea6056c742818b014601fc0614f5982823d5e408874990ae1d222c7c22d0b1e0aa23fbc8170fed1e5642b87949eab01040ec4f5383ea032a7a8c74310993d3e2b9839c85471bf415181d89e9b01242c983c29e970824350869b05a13d2605980b100353d1e28c87110a593d16283853a9dcf10e47734f438e22139c0798f051dc63cfa7a0c12b076d3bce101858b1de6002c1164f3f83be0da40ad81889e7b1c242738f051e77078440c81890eb31ebc3ac4f3983ea052a298c5190a613cde094830c9e6b204442ac85710a93c1628c81e109ce14b2496c32706520c744964a1394263c140c1818517913c165f6817f17ad2b0e2c585c094272f945e78181185527562bb8f04936b1bac37886ce92632754498499b9426266c1b3898c876f149433483b7095126a656189b509c626a2561c4e709e22b0a799c5e30ab9284e1b8836914253cc60e281cd02953cbe0fb853a8efb1e843be49d5864a0c6c4ea4f2d80660e72498c951063224c2795c0df09053ca6168801b04e205bc1b04f278a46149423e45918b22163c37e42bf84020afa792c6a106bd3aae2e781ff050e3aaa2d6c57d007616b402b8f23905e1cd640587349e431a841b04f1f82ce06ba78ec5e300f609da63bcf1d18ee09fc64d4f1d852609ec6404e558522395278dc1ff00be09a278cc2a71e2f1854309855c9e2b323c09f8c5c9e2702ec05e8bcc9e231bc4374868c9e1f2aec56484d315813c3609584a69e1707140e6814c9e1307fc034826e9d0307140e681508fd30354014848d1d123a0407c474390161d0a109c56b03f61fa43f1883d10ba1da442282131e0f0cac32647458f421d12782c0330141396e2c98e5a9e071c141c24f018ad2173c0ff805f1d2e09b477fce670ec53bf60a9873a9df73b7438986fc9df314941e14ef783f2086a341c6810d061bf23c3c06904d9054e42e8786819b03342f985f51589033651785f114c1031e06681c9018d053e0a781c702a53bd607484849de715c40504ef180860f0a777c5711ddb00b40504eeb80e20fd2774c5250c1a006c0b181d89dcf111421688f49dcb146429781871dc7203c770c8650ea53b7e09581509dbb1a7434d855c9db71354516421b815e032a050c2030435027604e800d01413b6603883f69cb7081472d4ed780e20fe276ac6a308de131a769c56d1da317643034ecf8f56205640b88149d9b00ac731801a9d971a640af834e9d931484284853a836700c41cc41b1836207140d94eab8a923aac3004ec78aca084a762c583007a0eca761c1f502a13aa61088e9d80aa3a4e3b2872f90be1cba322c6450ade370241bc61d0bf91c960bb85148e3b113429f4645984215dc68582491d3a157c2b98dc3051e08443b38725106e1d8c38e881b1d2636bc2e681fb0b2e1a2c6e282650c3a273c2fe86470c8a2714754838d0b3a26fa760c177095a1ab428a4ebf83f61d8c109468f83fa15fc11f8039043d1a2e34786eb0d153af60d3809e9d3b008c74e4ebb83f6084a75cce9f0ecd3ade3f8886d0e8d3a4e749854d07ed3ad612482109d2730840388c8f003e01ec6ac8e9303fe017400b80131b8a157c2a585770ae6342c6e182490b9e08443b187670e3a1c9440d8737106e3ac46da8eb31b7e3ad46de838b0c5e15242be8da907a20efa75ac54f09263a42759c6b7081a1802758c01f081602e40474eaf8d9a1822756c24504f20842755c83310ba206a754c3890b9a1522753c6b7091e193a74bc1fb004e3a5a752c1fb05020852751c097032206640ec4ea186aa076274fc851106d3a762bb8d0a9d371ae43274e99848a0842393c7271096193a74bc29b04293a56336813506213a4e14482831b8615d46854e918976120a747c61d0bfd3a362a7839c9d17123406a80fa9d1315ac10a4e878cda04d42534e8583c2070c296875b10da2032741c0fb1d031da43a0c83d0e8139fe01783989cfb047c32a8e7b828619f473cc74b102e216273bc1c9038e0aac37b83129ceb047432b82fb1ce719f4738c79110da214a737c06f012d14fe290853e9cdb162c12b8305008a08b2734c5cd08021802415c5e300f60fda390c61d0ac20a4c35c82bb0f021e0c3908725106a20ac2fe85430b55398e06d80d903b11dbe3c3885d10891b66734876e8daf1b5c37486d88f6f202c3db47799cc61de23dec85d0f791ec638e87b09cd704a40ec4e6990ba209a733c85d0ef1399609581d89cc31c9c3f448298e4220a272fc56f1cc11e2e393878a98d7008c00f801d1cbe319c7308c6a9cc72174419477190be1dc2730c3d70731397e2bb856f18d51e2642e876e8ef71e24428877a9cbb07c404a81aa8c1b04bc099801a8c1318342a68608826304c4096801a824b049c092801a9cb701241164e59851e0a3413c8c809caf34cc14a8c689cab0a5413e8d629b9318943108dc89ca707240e781ae842307ec1084e5182ce0d7a727c6210c4a37d2725ce4b1c923934544844511e1393621f84291549392e7258ac111fe11045454e4b9c962a6421d88f29c9710cc21b841f120d392621a843908462a4a723c6ef008201140ec4e45805e0e72721c1ed0709) (q (ReplayFast.packedGroup 6 0x90c6864c23984609145fb500d8a62402c3cc88189d9b01bc1038ecca00b01bc04f40cda00a033452e4ee383c2057426a8ee31eb53fde1918ff6a0170c8c08e865705f5402614a828f18c9401e648828d1a1d40160668afd0bf22b02801c79505e905b60b6801a9caf395c147828d1961400609a84aa9fff1a547b64ffd83ce050a7fdc6550cf13fe608e811f13f53fde08e8fe881cf058c0d440e381ce038c0ec4ff58bea17c45334ff3929217c44a24fed9fda17d44ba4ff188d2128a7f7c5f11bd93fb62fc85f312b53fae27484eb09c626ba7f4c7091f1f079c7c74fe78016004c04f4fe583e6142429c4fe382ce07627e4c16706c12b7e0288fa49233246457d891b085e2b8248cc919088a10c456f4919923210b44854f2182463f22546c37d1e410d4634c815f0f360d422e4c5c9158e108457045c9887210fc54645c78b8e152c2e44fe1816608a41554fdf88d2129a7eec2a503a60c527edc5e104ed3f662bb8f5c9faf1a543604fd582861d2c3cb4f739ee6063a7e2cfc503113f4e152827102610b361668f489f9f13940f38fce9fa304d42544fcf9eb639d435f48238f32208a7b6c7031ed93f367a482aa9f97059c0d64fc98cb60be23a7c74f0fad3f1e37586ed1f7d3f163ab879c9f8700ac7374fc190521d827dec223054e0a9437b8fbc9f7f088c1558fbd83a60c4a7ddc21d0b2e098a7dcc02f1e9d3ede0e780ca9f6b07e438a853e9abb1fcc4084285850a35723fec7fd101d3ece3ab87aa9f63072429f4faf8fe23eb640685309ec71c547b14ee9812a3ba27c9c15b1f253eae0b1816500353ea610e82629f4f04ac2544f9386de3e4a7d2c11d02853c860b38f20828b14c47ab81448c7718ec37e4fa38f563e8640a85309f3f1aa41b04f9d83de05427cdc71b0ec608527ccc15b06d2062a419c36f10653e5e27687030a5d3e5637983609f271a5c1a84e658a4a39927c8c10701fe006a410c7d510413e3e2988f57028520d641488349f1b00bc1cb4f8b854a0aac30982769f1307d47bc8f8783a6052a7c2c69907ba12e2780c3851e02050a7c1c13106253e0607981409eff132c26484690a2d3df6076818e90e30e8432d8123094120ce34b815b09da1c0c0f0880d101e1e6c770883d06a2062c360887100be173c04385ff10663dee733826c9ef307d40614f7782520c427bac02b01313d9e2f8870109ea057434a83dd0d823d9c25c4f738eaa1d240a048698ff61d423acc75910d13dc60af869906a13dbe0e481d302993db6744852e9ed715cc1ca4f6982d213227b3c7a110cd3d9605782a89ec7142c7724ee39dc6062a7b0cecf0a5d3b1e3888ec69ebf01c404f471d83ee1c727a2c44d1e5307e429f4f018e961eaa772c1f30a750f3e1d083ce9d8f0c947214eb382ba1a54756c45d096d3a9e2b783949d4b1fcc24f4ea383a60542744c6c11ceb20f44074931899a14ea496c11f02811d6e004875a90eb070c41040979cde025c05882a48f3f1e7c40c487380fe031a438c6bf0ace1b02051c1e1014521be1048f2890db00ac751458f840a163a2d6c3cb0b5921ae0f08ee48a5b1c2429648658ace3a9a431c56b1d35217e2b38eb290bb0c8c73a48578a423d12428c92d12611fa60fd87e890970a6c78047878ba61e1a421c0291d11205e2b58ea4901707ec76347ff8e261b4a3d7c5651d5908360fd820c84d707fc135426f83fe09ba136c1ff04d90fbe1c483ee8a5f146429743ad870e0eb21d9c387076508860fe8220843f07f410f43eb87120faa107c1fb041d09a60ff8268842b07ec10a42c184020b02232c38b08c90ebe1c383ae87630e1c1d843b5870e0ed2231c38b08c512e628d84b88833147c20c474f8f5e1d3a3d6c7af0f591e7e3d7879e8f331ebc3cc474d8f5e1d320e1c81703851d5e40b87568f97205c3e547d5902e1f523d0c8170ffd1d2e40b874a8f0b1e843c2476d8f421db23c7c7a10f1d002640580088e73202c39c47eb90161faa420c84310811f4e42187d28fdf215c3f747f390ae1fca41ec86510c51ff643287fc8f9321943e4481d90da2072394c86d0e5100fe436803e8ff721b43fd47f190da1fc23e6c86d0f991e6e436879a8f2321b43c84825907a212a403c83d100d05864288160900b214440247dd90a21f723e0c8510f811e0e42887828e6f214439b47db90be1f6a3c0c85f0f011d7e42e875e8e37217438d47e390ba1f8a373c8710dcd208e43a86e6904321cc373481f90de1b9a40ec86b0dcd152641085489037207c2a44761903a15223afc81b0a911d7641285488eb7208c2a441c38ebe070a3a7c76103851cae3ae81c28e531d6c0e141618e9e058201fc72b007d002639480088e471c8c004471f8e3e002238dc71b00113d760188499073912de28d84b6893f147424f44a18a3a128220bc51f082d106e28f841a9c9b10d472643e987120fa21f6c38907d90f9e1c483e688cf0e2c2334f5b8a3214b2294c5190a5114ae28c852a9e8f07b47a34ef384aa3bca797c5211e5d3c362928f0c9e67081c7994f098ba63c2277ac6411de93a5e2b48e969d9307cc7644ec5870e3b12746c02f1d193b562918ed48987148c261422d840a08b213bc20704ed12ae29284aa8953149425444a78a4a129a168c20905a1128e29284a2894b1494252453b8a4214ea265c5230995131e29184c6898b) (ReplayFast.packedGroup 6 0x123471e82490abe0a6c108876b0e7211821f6d06107d91186246854d07ee385405b83ed80c21014047404b99c22fac2af8c5d009615341fb8cd48097012c67140918492418a025ccbd080a17340308249053608443b1876b0ece1ef439c8e9f07da3ac404780910c0212b426c80b502ee1ab4229851519b500262a7854d0abe152c00e800f001a002c1c5845b218e00242a4804b18be313c63081fb0c5e419c3b187691cce20944318c55051e0fdc62c85cd0ebe15f462b83c1093a1184629859b18a23c24743834305a1166e2a7800f06a63a1c168404b8096338a230c2490c5e035c8399062809715342af8cbd0b3e012c1fb8cd68097092414d82110ece3a7c3b587390ec61ef40fd838b00c21734202804b0b3611841f6459f84920a6c10887671d3e1d8c0fd838b0c5e0fdc66a859b8b9a10143af85ff0b362a121f5c0610b9a0faa2a4c54d0abe2fc45ee8bf317920a6c3178e970ec61dac3b487e30e722094327864d10c61ab435b867717ca2fb45f182d317c242e425683f90a2a2fa40bb8061080a0242004c54d0abe152c00e800d0016432c0048bff0c5e03541c581fb0ce62f6c2cf846508ce127425683c107f22f445e9857d0b9a12bc2a48bd7104a1d043278e8b0d5a1c922cfc1fb0fda39843f1876d108a202c421864f0c9a167c2f685488ce7311c2f5c62f01aa3a5c3b1876b0ed21f8c3a1882508ce3a2c3278865095a05dc35685151885002631780d50a9a157c1c590cd20be00240fd82491d761d8c3b587690fc61d0c39c882508ce3a2c32784ad02ee060435683f90a2a38dc707829b0095002631780d50a9a157c2a5838b1a6619cc10085eb0e861fac7458d1f079600ec5428083001119ce2a68673080a0fdc6804cff8afa0f2c01d83b08ce7152c54283cb077e33fa2f5c5eb0e761f8c86a45eb909a18bc32686730cee34cc32790d701aa0e2c74580f902f604ec8698e611a061e3410082bf21b6167c2d385490bd62a1286dc6ff0eee436c2bf8039043d436e17d90d98f221e8c1c250d79d3605fc42687431d15347e232849d0782347a82fc54b0abe417c31780d521b2211442687e30e86119474580f9093a05fc86b813f07820f2c68382d31a2543662a5855f20be18bc2a6864d0cee43543f687451d1605fc68b82d30c89435e542808b1435435631780d521a71194233849d095a0f041fc8d331a46347c20283cb1509417e31780d5071607ec1248ebb0ec61dac82f87e30e860a6c2328e8b093a022c1e08a8521a30f2c70250cd8c5e035463482491d761d8c3b587690fc61d0c41284671d16193c25681770d5a138486650cf85fe08b2866c5151959432e6598e3f189203542af801d071634d40fd829b049208443b1876b0e72432c025c061080a1c6c047804b1509432e50d83cb1c2a1e0c70343eb880a0faa82fc76b0e8603e482f804d1435417e82f8a28a1930b4c13250c799c238f406a855f003a18bc71d8d31195e31140fd829b218e210c233876b0ed212b43a188251d16193c43281770d5a145471a50c783f61fb43f187450eda211407c88431d76193c2fc80531509431637886eb0da1430e03c807b06c1400633690008f0715342a583bf00260fda3b9c21f05761e0c3b950c189763caa85ac70b070a42d433c50bf8ad618c475d82bf217b054c3b150bb8e521e8a85cc0d70c6e119a85bc007058142d63d6885aa167209441c50b185821e3c3ae50af86ea2852856c71b0e7542ae3568608a153173c2ff50a7802e003c04d50a58026026a851c00f002e0262850c017013d427e2b685be9d3712343178e9aa13b173c2fe509b8cee193284cc29b0421217e2e7885e9d73083c75c85fea12f015479185aaa12b1874849c57d0b5542460bb8098a11f15b4303508d81061c6a845c5cb0c0d422639a907aa10f152c842c5530c0d420e06e82d0a103047c7fd907f9cf2050283ec5d91db141ee01d8056a05300a409f8247205141e62f5875ea0ef00ec09f8056a0eb18742d55073a0ba1192838c763041d41be2e7875ea0db002c1ce495d92ba0c6c537506b801e0e72834c55307ed3e867d08796a0cf092440550659cc21ed2831c02310153a4e7498210869f0d3c78448c1863a2302830c0b508a5417e3b1876b0e361d0c04180faa0bb1fac3b5505b80121daa82cc41d07b1415e2b482151d7239a282ac7630ed61d9c3de87391d3e0fac04784310bfd414e2b78f5c875b15f41d6505189763b5a827c0611d6141363cb874b0281412e074864105a141262b78e44a08f3a7c2fe50458d5a180a783c13f0b590c8618d8a02863f18c4069831f057e1e340a98743108a3c1c07c431f863e0c8407c8f510c99410e19f8ec2a0831cdc3b3503f830203ea81ec3cb0afa00ec1d9503b842a193481cc8250ed140de34b881c8c7f081c10282a68c7718fc31d50358d2e1b02819c6eb095140c6376853ea05f176c301502d8256053236ec655023e1282220c0a50fea1fc43e9880d08361b74220502b8046091c2b5902980ae3a4c75d502782e61aac26350258e261a22811c7170d1102ae05580ad00354086284901f8e2e3b920acc08302b2062a80ec15b0d2e0d3a80dc7110881391e3768e47055511060f584410a61406632d812305f5405e276818aa02b047c32a849ea027346c1218c2ca0231db43ae500f857a0bb2611cc23049e))) (q (q (ReplayFast.packedGroup 6 0x228c2068bad08be2e2a43ac76d0aca07ec5d88b8d071615f43ae862f178d20de5dc8499157a1d9c74f876b0e720a3401385650a42148c1fa85110a1e0fcc02e81770d5a172c04680b50176115441b8ba481bf037c5a38bc9093221d437a86ef0da223e243ac5210a4621d255ec0270aca0a3474c4a878aee3cb24abc2e5170124b61b782c091f70b945c14875834a14421f5c7bd07d5202e17286d08ceb159475a45fb8bb609da0bec61d0bf5037e06f8b46821714942bf857d165a3d3459c40df976a2e5408580df0dde1be434284030a462ea42578abc82172ed45ca840301be2ee429285230e9e202c5e08675175212bc43a817d11f62acc085853091f7148c5518415084e2e2447d8a868217148c0be8317102220643a487ad021624b44ab410b8a4605f418b810b134606141c2417d82fa079c4d1810b12ad23ee03f81d70396148c1e88b0f1742031405c88fa90eb14842918ab890172f0437a8ba90912202a3a7cbc10cee2dd2259c74f0831117e22f83a90e3512c625984b110e92d962928b651e9a2e225f8c0311e9d2fb6061845497d3148429184db09ce2ae25f3c5231dd52f9642a881e88ff00f42c183b0802b11fc79380150aaa3be2228c0c308a12f8679a867c97bf1bd437785210a46143c28881a70da12f7623f8f270a9e41aa5e4c5731eb9037e24b80de90bf0a2442f4a7f8a4a148c1fa83f3002e155c242491185ca1b5247cc5210a46143a433c5230b3701ec2cd486186fe1b42425c52307ea0fcc006882d8a9a0e723f4c5250a463bd23d0cf510c9d1cc673f80c28ce714842928673122223e421089028ce71494339842f08762a82339c5210a4a2b442128ab48c6b1cdc398460b9d26016a2f5c3cb17120ef61de83bb0016152c1cc45c5904a20b206fc5250a46037c23f459f8a4612e62ec83f288c31aac0b98360874b18d434b82c0869f0814101825c846b146427286470a5a3cd433c41c386f63c920bdc333062505e612790748107167c0418c490c5e1184243801d03f615ac1d28bc90ce605ec15e81c3046a0a0c42187630ed61da473387e30e8620942338e8b0c9e19340bc81810dfe1a54360886710c21e843cd834f0971070e317838f090e00740068e970ec61f8c23384ad07f207ec0e18c34846b05ec00e83a5189215ac2308487179219cc041800d181e09dc1a98c2882f70e94624856b08c22f24041862f009600340bd829b050608d22c0c34304ed08d62438c1b181e09dc1a182c102a6211432786ad0c16311a0bdc01d0ad6121c0fd862f10861fa43b1876b0ed21e240a987e30e86209423384651d16193c326851b023e05ec34a86ff0caa306c15f83231cfa050c3a387910fe2207480c84a10b0208d41f6c03d043d0e9601883a4810700c404183a581aa2faa041c4611892212c317838f090e00cc018801d0016020c5ee8be903f615ac03083ed0ec60e921f6c5530b960e2c3f1875f0e36119424e83ab17c10e9674b821517e20a0c2ed8bde8107167c624856b08c2020c10085cb0c5e121c00e838b051a210c3f487630ed61da40a987e30ebe1d0c41282bf08ca3a2c327864d064617ac0bd86ff0afa39f2041c3ed0b3e15ac0198083074a212c2a985cb0c5e0e3c243804b003a0e2c3f6884f0eba119432686710bd615f41d58a7f10863aec141822f0b8a31342ed8c1294ff154c3b1871b00c230e484f8c368bd70e3c0058553093a0f0461843ed8b3e00cc04183a50eda17aa1d2c1fb03fe300c2ed8bf4810700cc04181fb17fd020e2b385cb0c5e0e2c1d280830ebd0e96019876317fe048614d884281072f9c00e856721ae212c2a9862f071e121c019800b07161f8c2338465093a0f0409080830e360eac5fd8c2f03870a6c202856710861dac5f2873907da30ea041c06117fa305c6138c0b185e2f8c1a983a5010629fa090c51b0f7a3b2c34c815f0f3a1e84090871b00c22ff425c818117c5048609083ab17f630bc5f183eb02f602a40e14be78b960a245f3828903fe1d8c421859e97cf017c7bd484b8b3e00c42f185d917ce03545f8884b17bd2f9e243856b001600741c7862f0bb2178c5f381fb0b960e2c3b1875f0fc6154c232849d07822fb44258c0e97db3054619805f07561c6a5f3ce97042a0a0c60a4be580c2173482a4673852e19ca5f1ce831d2d2f861e08be688c311845e44bd1a0ca118a405c45b099a202a5e4c03117d517fe366902e88c311842ff8c48950b05fc74545ff8bfe167a405c4c3095e100c55645ff891a18bc06a804b003a07ec2b585ff10163a2c39d87410e861f8c3b4884d08ce210c32782830d5a182c2ed85d9182212bc605480b8bfe060462147eb86f609da2ffc1fb003a17fc2f547258bb6181a2ffc56b091a18bc06a85fe8ce705fc74182148bdb17641fb4461803a003462484610b3f00cc5ff44618ad6123431780d508c2167c62585ed0bff1d8c3b587690fc61d0c41284671d163b0432745ed83f617ae14688428b3f07ec246862f01aa0604745873b0e821f8c3b48467108612b42578283187230542cdc5e307f111862b5848d0bd50e4e3b68e96809700bc0198031003a00342b98391072615bc004804b091a118462445498816186c2ff4461801a0074025848d08c232ca28ad0bd05811186006801d0096123469a800d003a012c230848d1c7d1186006801d0096) (ReplayFast.packedGroup 6 0x34e615b8d1d93a217c44e04d11847634cc2b88e3a93db1c1c4f64c1d8cae2f965f2867c93db195c41fc6270cfa215441f462b815e0a92311c8e906d62352126c8131082189a11dc62b0c46307413f82930c3a165c37986ed0dee1b44343823b1a3a34146798677049a37dc4f6423b8432165c37b86ed0d0e09fc149861d047609344f6831d065219dc4e9892f1aca04a41508312847709fc149861d1aae0a8469d823b1f09307630e86ed0b2e1bcc37b86d10d0e29945318c1d07063afc35c83751a22262c10c8fc9139a0a8411d8d40983b187460e89cd0432347433b8d04983b09341278c1c8c5718ac3118d391a360e0c6874df78542097269cc2191bee09ec37986ed0da20ac4796824d1a720a846ad4df78b2e1bdc37686871bee369433b824d04323ebe15889ec8c57188c69982190b2e1bdc37686870c560e0c6e14d398476093469f4d2793a20dac4de462b9bee369433b824d139d188e2cb86231a7218ac149827f1a4e33cc7ccc2a104bd349e10c862298df02bc0f880ca8c57187410c8f991462165c2a686f30dda1b445328d170d7218ac693840518de33c412f4f998de61bb43688ebf1a2d3dee7e081789ea301bc04d4d399a72188a7a7d0ad01f534e610c8d3299e31bcc01782a116c530160e281cf01852d8e1b08fc902de027a311c5770c461874444823b049e2d8c149827f19da0a846794b639a2e1bcc37686d114ca1ae460248898de61bb43688f888c4715dc37986ed1e9e188c31288891ea1188e37986ed0c46222636888888b5300e434785a900a922262bb8d1b05623cb2311c6f30dda1b44311462b8de6430c1fb46238aee346c7bd86f313a20dac4de835f1ea2188c69c82d71806274468d86bb0d623dec379836b137a0d843158c6d111202dc467488998da346c65f817f12f21f1e0f881a88c570a84678857f111a22244e08b630abe183c03f84130f8e207434789c3105618ac3b88d2507be1d827cbc2ad14613e264e68f8593ba17e44f74edf8de627441b589bd1dbe3dee4e8836b137a059c7604f5f8c8e0cec5314f5582a60b027a8c9cd1e9f093c6014f2d86e627ba793c63101a60b02783c2a10f0e33f277cc68f18593b7e16a835e9d9707c406142bf81a60afa760c9d106ea25e275fca6506d6284275cc6f305420d7222fc38b08bd3ad62b48eb897c7009c5f1414583ce05121dcc66507713ace2b1909a8c93159c32442358dfe08d274cc56721ad05e62b081789d1f134c7ff444188561102741c1e1202d39763818fce95bf078c56f4b3d89aa2cf2723c0272131390e0148eba824307ec0904a85804a2a1268fc0b31c8d34060af8f8499b7136c759452d8a3214b2619c70910b90a261448c328ceb008c33a4be989e22fa20bdc12902f5335e1b7901c98c307847cb4c5983ee3b7a62bc71510ad1e1e0ff8786908707ec4214c558e22390a627c02f1ebd312e6118241049a3002619c05f0b9e09b22adc4bb07f10ee62ad860d00360ee42544c2f899e3d1a336c66d1fa1305e2b78e7e97db140c5f64bfd8cae0be25fdc25b0ae2098a5f9c06f00d60aa25f6c46917b92f7e00b800f0182067c04c4bdd82d2131a5e3c58d077d2f1637b8525026612a45e1c04303b12ec61258c22975b2eb405e80bb17a92eb661d80b7194902b60f880ad03b1087e2bf821e97470b5c16981ac971b164411681271ea92de60e68b78971707940a048bd83be07a40f288bc970320143f34b7f8bc601ec28283f896f307c40d58e5d012604925bbc0a50862184420d4b5180de09da5a7c6ed0de61b3a5a5c7130d092d0e1af81cd06192cfe0f78f89012a024c092814a967b05740f0818a9673077c7cc4b3385620ae44714b318a4a148c5da849317b90c7e2b18677063e3c1a15fc631057d2cb638481e71f5e4052257c4af0806268a58dc52108a92be63f8885294ff1c2477149579f722f7a48cc1fb10863bfc3c349118846278247dccff0f6e1daa47cc02120ed00562928523002922be011856502f20a3c418876d0ce921d60d08f74909727ac21389e2903740e475d480b805203e2326c1fb21621d7c0018ebe8b8b087c2d4c7890e5913462b98e7e81bf037c5a3410b8c9a17142d440df82162f2408580df03461bd437785210a46202c28940df81be2c9a0bec1ff0ac241ba085c6f50dde212c08589110216212c0be84d1178e2f1435e88fa89a3134435b86bb12ad13465e186b905ca2dfa0bec10b10961bbc5dc86f905c61a1c0be861d178e2de433b82b114cd05f626885210a462be40be8afc89a32f0c5e28b770c3a19dc57f417d89a23c3a085c84b01be2ee437a86ef0a4a148c58d810b169e2d2c2b08b510d9e1adc7758b3d0712173420088af157e12bc5a18ef5166618c440d8e9f02f9212e5a382e50dea1bbc36986088a93044c04e445f81ae18dc85840df81be167c5a3845f16ba2ef42a480de906f15fc2be8b648c931adc32445499782212c03f8bb90a921be437786850dea12643678bb903ae14840e58bed03ae14840e580c912322e8c35b861d15fd1526171874e88bf037c2cf8bb9157a1d9441487671d3e0914146856501be219c290845f02162cc45a785cf0c3a15242d58b3f078a113a22fcbb9106e2af43b38e9f0ec60a34013856503f614942918a7f07ea0fcc02e80130b96154c77c88750c3a3a3c5278a57147a)) (q (ReplayFast.packedGroup 6 0x1bdc2bb839101822a743dd8b8d0252052c151802b21ad1eee05786fb0f752a76468841d215a1bb437b9099153a341c3438c6c9f5f1bb437b8faf21861a1c4284faf953a439c428439198020b342bb88d1015e0e42686c9e3220a27aa683c2ad065224ba67ac04504590b360ed86ed0dee3fd41664ced83ea42c25fbc92f0636274a166cc0119da2344057823b0df615dc16681f519ea1eee39181d9005e418a166c23b1802076c2bb8bf711a2439c676854d005e21443dd80c119ea0b325fbcced11a2152c8618bf71a1a440c1e683cb1a12341c0608bc48f77234405787bb0196440c73b4c6d855a3eba631cc6318d90b36391862b059a2d424b5c96b07422592884c03d043d441e772845491e70ac4479510180e2026a87cc2af12353e1649789ef1f0a27ac4f481e71d1d076e2b781da951f17cc2fa8a8e99db0ac488041db99da300487c81daa1ff108454550fb82e60d8a0edd0ff21f633b418b8c01047602bc0ed90ad0722107454ec365055a1bcc37689eb13ba315438881ed0f56205429784cd09d21b3c4f74391818e032c1c881f1013e01bc67d484b953a17e454541db98020ab411d90fb015e300467690ff220618ac391831706ca1bec37686f70d0a076c50a81d900de00bc83181310681076e0ed81f91095441621089dc9097212c778510399ea440615689d69097212c4eb50ff99da426286ec04521b943f6017809e93bf17cc2fa89dea1f715bc6768c0111a243e612f8d21854233ea468c2b111a133ee699827f19f133d62a582a121b22fd65fa8d2104fe33ec1e58cf498db33f413e8c6ca1ef026c830c0b120c11b662bf868f0db216aa5facc0304fe2fd2631c29504fe318a865c70b03ca432a87ac2af21e7242448b842111fd43c6696827f19ed43be1578909083e23fa84fc1e520d53f4e7ff8ae69a8f1bcc3768d468e47073c84f82a482c3058439142cd859a074c7e942cd8df61bdc0ec82cd062923ce15788f29de338344f548d1855e0ab446845a9804216a2750c6fb07863bc40098ea08b8b171402a50ed9c3a187470f50eb815e43a60f890b1889e032a675c1f9089d300611d85772162300467590758ade0992675c9cd06ca152c15a88e5015e42f4531832717ee308c11c85c719d641d44a281f5142a2e340948ec2a1cf1bb437b8686a1cb07942138e0ca1c71c24870c1e70a613006858857704760d9480b8c00a0ef13343675017862e0cec196833914c628044a2870b0cae07941c287a70f2a2154805821d04be165c33e4c01a162273415a88e5015e0c5c2bb823b06ca1bb460090e114c6171c83a894503ea1c7480b50758e1607941c287ab102a41dc20e844d20e941de77b80cb14ba07c47ad898b099a13b483b50e1939a0cf42db89451442014c5ff4c01847642c44e68a3d056a239405783170aee0d942a586fb0692298c6008945065e07d450a802f171a435c83181d8980330045108a3121be42b452e50df884241ca600c0530b4e30027fac6890b8d3c1e7fa8a329d8b02f446d842311b134967838d24971b1bcc37d86ed171a3b141164ea1808e3e2c75082a49d8b002c86b4bc5978e0eec00980b3178a3e2c1aa82a48f6f1ddc3db8ec4a1bb0c1411650db944a17c450b47bba1b618843dd50db9a6e189469650d980920efa86bc06d032a027a86ac2b7137d434e3ca9018a19b07dc29f4d219a6e34846014d2b8572235a3ddc61d1a550f3e1d083cf09421fc43dd50cba1b2402a863c31d1265430e687861d1a1942f637686f70d1142e615b909b9386426c4df50b18aee15bc84c50ad889a3bda780c1e51e01426684c8d30836f214c42d87910f5a0bec0db8384a13f0d5403b8f8aa1370e844e350998c3a34ca690c3cb1a4141de5a78a64a0eb2974839c1e51c193cc637986fb0dda052c7988b8d20c541be15b892aa0d719f442d87ad0709419e15b89baa0cb01741fb506383a60494830c06f0549417e0f881f9131141567ac8530a0730e84250501d857222fa80bca5d019607b420e8e0c9fff07b47064fd19cce1e1a7d1c2b911b93dce0e980c29e473d1c767cecf18a938363888fa318a9368e79180549ac302ec05e8bda9a8f141c3674d399db23832688c2b7139d341633b8e3e99e30ae44734ced85be08ea64cc1dd1ee52d0e0d3809c91130ae447443498dda1bdc342423b847634441a48cf1052609fc5a18d0519e60a841588bfb052609fc67982a119da08dc4444b4384fe0a4c14a86ed0a9a1bcc37b85710d0e368c64c8d6116a20a846a38237056208647d7831d13a60b0c5a14cf1847634441a48cf10ade34e25f0cbe10a613f3e09a8dcb84460c4a69ccd1706920e0c686417b844605ea678c6ed0de61bdc2b886d10d0e33c45328a631a720e0c35c8dca9a7315c46d1832704322732678ccf104323f22678c5f10432350250ac0af0185208e15c88d886931bcc37686d10aee3f3c1498fd10de61bb436885771f9e34e469a86b90ade0d2230fc6570cf90d2637986ed0da20a4c15c88e9015e1bcc12f82a119f60d240618c0503e20d844c7836914290d261498223140a0874520851f0c3e183c6788a3506760ce450a8ff512920d248058657104534e61498d391fa3299435c8d349a730a4c69c4fcf8aee345a7e4c2b713a13f062178a3c9bef17c46a04d6585720adc4674d41856e270269dc68514c5) (ReplayFast.packedGroup 6 0x193415e82c313a2335c4de4159885a272a0abd041042100fe0ed803f04f20a3c0c78c0102b207e401f81db04f20a3c145854d1bda0df476c89dd02ae1f2c226823113ad055e05786f30df6024c04a8d650f52055c0ca81a7034227bc0ec84c916f227a45fb84dd1b8d0df6158803e846308c431582a380de43f2118c54b043a0a8486c818d0ade06d66b483cb1afd056601f81db04f20a3c0ac818f8462090c0c6cc150542301a0acc1db007e0564158828f00fe278c4f5897b03da1c444ee84eb0842063a0bac6310a290566600803f015e076c13c828f051615342a586f30df607c404980951aca3b640ac87a902ae06540d381a103b213245bc8cf5056205d412082311a7d05d64f189dd13d610847c24159812a07c405780b50a9e153437986fb1ac60a845a88d491fc6059c118835f01c221bc01a80471bb243ac6168583078a008c2e2403f83b606d4120820b007e15bc6114157815e152c37d81f1012602540ca837d03b235946fb403f83b606d41218231048230042088cd105461ea40ba898b03be0d9451e88a300fe07ec2af8a651e061eac3d18757146213d40ac818d031600a40de81bb02ae08543b1871b007e42b41d18a20854719346008cd1036a02bc20881f903b608c4120807f0de61bec53282a31316077c1ba8f030f4e1eac3ca87571f2e13d459c818b142206ec0aa835f03b20af418082f514010a8e6688a65036a28f460080af082207e40ed82430462082c2a7854d0a961bec04980951f2e3b645d1850909fe065c5228a5703b20a8c1ee860d1a96350c527847d0d7211747194ba383f21bcc6138ebf02ce2e8c1af4c27a026309c2008c2a99a30adc0da417583f215342a5837b169e2d4427e862b054601b486b800f02e91f2e0fc90308823076c0da824108220adc52e81ed0e2228f43268365070a1eac40a87cb19a110460ed81b50462090460082b7082229723d4c54b0f51104651e871103da2994208898b06ea13b41c287ab102a3346297888d884228c2208ca3d015e1c440f68a650df607c404980951aca3e5c500842109d214bc40888190f2a1eb480c8c55149e3afc3068fe2836b01fc60089cd138606d42088d411ec619344bc87cb06f62d3c4de84fd1b7227243a887fb1a01104660089cd082206d40fc89c3015e153c2a6854b0de61bec4e8888d12f23b0475083811a823b642f88f67139205cc26584c903b2038c27d89c509023994099813520de08b483380f30c560c6c7668cd09d4327347f78d40911b27440fc86ed138602bc2a586fb012602546b28d4120ce17c42118ecf111a06540d381d90a7a33d4831860d089a41bc75090b9063636aa767c1f9015e152c1c18d271b763f8c226860d077642e46d5488d815e02540498d6520ce369418d906f02123cc20dac9c30e1e01fc4e581ed036a3b3c4bc87cb111a203c7708b39137a0dec3264ecf815e152c37d81f1012602546b2864d032a0df40ec8df799ea3e2a0dac9cb13a2270c21681ed0e1e01fc6a085f109d2063e297880f0f92104a0c6c18d036a063a6e6c43913811f2e37986ed20ed10464e689c30e1e0c5c03f8c010a9610441b287a912f2077c1c287ab0eae1f2c6a084231b7226f41bd89d10be213d42094db98de61bb41a18b3920ee0e02446c42d0a5e31842668b4f13a11ea605781f1012606541bc82a31f1510460ed855f041e1d8c3c489cd0e1e0c5c600854d0c9a3f2420889cb111a08743158b5100de36e44bc8ec103be0e143d488411bee187477c4db983f2270c28f80af0e1e0c5c37986fb0c1e02547f181671aca18341af9067138e0af45d1865b1e4213fc3ca89c90d2a207a446cc0103f21bb44e6864d1f921c3c18b807f03b6082c44689791d82077c1c287a9108236e46888dcd1bef37dc0fc86ed083a14fa6fbc70f0c1e37dc3134dcd8c3a18942d28de3089a43526dcc31703be1c3c1c287ab0eae1e9c3ca8331067a419c837811d05ea0af429d82ed099a3df2446cc0103f21bb44e6864d1f9202bc37d8093012a35042f88d65111a34441a081250e3a3f8c86a85c71a4e16946fa4d658df604c47f181d91f16058c114801a911b15bc1a44411939a19347e489c3180202bc38783170de61bec0f6842d0c6607c404980950822350410e84e91f1614bc7f18167102204c4306835f0f2a419c4e382bd1e41193637986ed0da118ce4bc8fc91d823b3c6304411939a300405781db0df607c404980951a82104408481251e160762208c9c3062e01fc37986fb0dda41bc208834121be04c47f186d11a4d10464e1842d03da1c3c18b888d0abe1bcc376860f06621b448338fc9023a17c4274852f1022203c40988190f2a1f2442087ad05f60bd420886271e0615ec31983df06d61932690c1bb03110a8e37986fb0dda1bdc86e82a2992716dc1a44c0191a235944e682b511c92fee1df80b305491eee0248bc6859b0d4c175423b863a274a0edc1db180208ec16687ba953b15c472b47bb8f762a725c6cc93052a373254eca9d11a228540fa81f9171a15c463182a11cee34845fd88509a4340246874bfb8b6e113a5c6c8d1142a07e40fa8a9d083a15dc63182a11cee3eba54ec0c711a21eee5fd82a10432318a166c1db18020b345fd87bb0ae234823ddc21904c90e466e48dbb0c3a36e2166c56f059a300446881db0476152c37986fb0dda)))) (q (q (ReplayFast.packedGroup 6 0x762a88065007e076c0638ef7003a16ae2d58429087e28ea2d5ca1f076b10b450c434d86ca1b421a5c58307690a260ed803f00ca00762b7801c84db1b4451241b5988e434471d401d8416097c05a822f04da03042a68ed90a96436410e855f0dda0a840da861d003a008c10887631cce35e43c38e10803b304c61b87871cce1d8c108801d00522fbc1cb844f093214ea0dac54d1db2157c0da8289187206320dac54d1db2157c623802304221d8c733834b0f0e06d21a5ce17079637ea144c02304221d8c3b58e670e6a015401d8d690f0e37ea136c0b50416097c117854d0abe08941508bc7184e389c61f8dff04d7008c33a83cb00763a720c7c73500a9019601f81db0696063c032820b0b763e6472c42699cf219e2032c1db007e0d2c13488e5147a01945cd826c80cb157c0ed803f045e0d2c134818f078a16ec472820b04be08741328317147a0a841118a0104d6019472380b70ec61d9473388290512304c84983d1181101960ed803f069609a42af820b031e16ec132825f043a088c11783c511ca0c5c51e82a1140209ac0328bcb18fe22bc2be83d118f109b62af81db007e0d2c134820b031e16ec132825f043a088c11783c511ca0c5c51e82a1140209ac5ec806518f509ae052860f0f9e08443b187651cce20a46b0826b016e31340c685ab00be150c136426b8a3e320465b87870b5616bc20c85430af61c2c3e887d304d61e54373834d05ed30ae805811d1fa9303609a831297b3391c05b8763181a399c144453d8eda0842259d00b13ed103e383885c84d3082c72b822f041615342af87af09660f142dd825f0542208c21182690c3a179c29e87630ed6399c39a840f1ae631fc60983d1004e02dc02a803b1acd14f61088e4700462f62207c2890f0e09b48328ca284d31ebc11784b30b76082c12f82a11046108c1118633043a099418b83c50a3e157c307840f0f9e08443b1876b1cce1cd4623805504d200ec29e83d11ad11f3e011802717b5103e3d788230846157c30780a5192633c43838657041e1d8c7338d7b0a3e1e1c20c87d10f9e1f4c3ca87c90dce0bdc207834d1e3509a6134805a896715bc2598d2b045e082c2af825f054230ac30e8453194e35cc7238eff051130ae105825f044a2f1c2298c3f1c4e0f2c6ff47af8572236a29ec25f054235d43128d7e89671ea450c843111ad0d2e259834b03b609e4147828b007e063c2dd820b0dda097c1508d63013a2d0c0ce91071aea14f487a44b385620d2e01f818f0b7608bc0ed820b0a9a1bb4132825f043a0d2c47282a1044628f43d780650966027422a8a311db207cc1c68a450a763d8c27f8a6514ae3d7c1ee8d6e896728f410585bb04ca15342af838d148a28c476c84251ae630346b58d770cea17347af90470ecd01962e78a3d014a082c2dd825f044628040f48265045e157c3078a31084a0ce44a2811d187a147c3c3826d00ca12ca3d7c8e5147a153437687af182a02f46ba809d08aa28c476c8d6d07ba3b9427f8a568f5f239451e80a5140207a418b83c50a9a157c30787af083a3b64615821100463342615c51f0ec61d9473388290f0e385c20c85ab0b5e1f443eb87d30a8615ec38587950f5a1b9c13582f7068e0e123d7ca3d0f5e2e6e2128a308697082c2dd825f045e0a846158b9b0c3a0d2c04e8455071a324c6c08fa31ec633c4323888886972e6c30e822f0b76082c12f82a11856088c10e82650a9a3b6419c841d0c660c5c1e2855f0c1e40741a58c59186d0d2e01182110ec61dac73387350f0e2e641a54b9b8b76082c12f82a11af608bc2dd820b04be0a846158223043a09942a68ed9067210743198317078a157c307901d19a2008c5cd82111c2e3f443b14cd18abe30e661c8c598f0e30f673390709737008c33a87630ed6399c39a878717360d2e15c82698f0e047446d805503ca001401b8269096610641a590030fa130ae6158c3d0f5e35d261ec6251d8a3132615c54d0abe1884613c61d187a35cc01182110ec6399c3c38ed91c151ebe2a68c3f1c4e008c3d787631cce1e1c69c418f83b600fc0c78c2b04f20a3c105845311e643bc6134c2b8562063a613cd75054215bc12f43ed8b060fb2611ccf116f3169470e418f807e076c105818f11ca28840f48a3d08562de4132825b0b2e16e410e822314c628043858657063a21745f0894514ba31645278e7320312de64728a2108a62de2603c7d508352de651e8b7917ef0ce44a24ba38da229925bcc42b00a230ea4f7c1c70a7d063e01f81db041641d401f81db067234ac105818f065a33c480e85a50e0e0c5c3198657023a19f442c885310b61d2c3c887ad05f20af40f28b8b070a03b41b282ec93af0af41c287cb86ca0d7a3d4c4430852236a319c2b911a5063e37686f70b721a1201fc03f03b6082c72b803f1802063c4e68a31015e1044063863304622512319c44d14ba1074319898b03e22852319c71103da13ac29788190f5a3b1c1b283750c9a29922e2c1df06ea3c0a0c7c2b7031d14560df84a08823030c1d1cceb018d063e600803f031e272c1bec1f91429063e293818f04620c5c37686f712560ca468886870b6e113c063418f9a82063c837823183ea28520c7ca1503da270c211870f038e07c44bc84eb0a5e203440c879b0f5a31541b28979031e1934319418f8dee0c5c18d90670622) (q (ReplayFast.packedGroup 6 0x2bc00e81bd0d32404c4a28a3d148a29748018a01111a30ba782c1e701e63d647824c2f823a1c4419281e7180214c47068f8f20aa20441b2823901da03cc3ca82f513160af40f882ed1dda030a3e5c11d03ce3cea34cc1bd202625145108a4514c62974385832903ce1a645008d6510223d1c2718a308d3325145318329003a30047c28f1714ba291430a80af0de61bdc81887cb0d320b1c7a683c3008e0c5234cc6fb0dee04d40ec81551d0e116c3208475062a295c61784cf101a3c8c3fd8365096e3ae434c8a108f9707140f8898b1e86139c5088f23059e1f2a818c94514ba298c194801d18023e1478b8a450c2a170437986f72062293c163864308b6416459650318c261bcc37686f7026a40043208475062a295c2678f2306ca3ae475f90178c0e1b42809c2b7037b273449589cb138a06f4809900320cd404e4e689c3085a0794387801d1116300405786130de61bb418d811d1c1a41541b280ed01e625e40f880c3012a181c05086d1201f0bb41658d26a0071bb437b83310d1127260e380ca837b27344e589c3085a271449581e517ee20343fd87cd102221543ca870f003a222c30786f71a220ca472e83651fea3ff44e3866d1d0e04d41cf845b0c8211d420d8315139206f475c84cf096e1a644de4ffd823e2cb47fd848d20a93fd64958e5d06ca0ca40f283411376047482a8bfd1fa303b47e4c2bd05d1057e37b81352002116c3208475062a272475c84cf137a1a640af84b69f830f144e7909b1f5f3e5c7014ea1938e3a847d0c6550fe2214c33e4f99a00211ac78b4f978b4a169c4e64a1d944a3d9c50e4dc79b8e385a7c2c207040a18aa7bec1e71ae620443f987490caa047c2508fe902820ea401080549ed311d42884f61893e3c8422d82bd0c853cee79d85308cff11ac786467b8cfe1b6c33d4f5f8c8e17c471f4f3b9f1e204411c90d29e6321e42ae488b91163c5a78dc6550cf93bfe23584a29df3184c767c01d0c0d312e2358e8697632ec46254e599cb243c2294c7030a51104e1498291082514a627485289d8b138c2728a349d830784295880f01163b8459e4eb788b6132a750c9c3139e304c4e34e59851e3a8267dce5919f51d663ac81889d4335d413c8d2c9cf30dcc7ff4e7386e60ca47814e6b86e63976194907297eb2fd472cc279051e35ea70bcbff048a3112705c6771c3937ee1ba89889bef1bb437b8685139d371e1218d3098c739646314db98e920d946d1c7a7070936060f382350c8e1b8472e4d7f8a0a3da26bbd07f0cf135ce38485309adf3d642954d6d880a311a6b5c123093d35a68308f8a9acf28046b08ff714c5359608e874910aa050c127861e8b5316a482a4d639e7614ba6a5c4451a9535867e088e49a9710b446d49ed98f220fc32a8a4c8f6f16944f643ed8f6e0fb26a1c11d0e0e3fdc7fe86250e96216430f4d3f855e230a69cc1c5098d33ae22e849e99af0ca418d8a7c99a30a2c1488c689947047c6098eb70285324e27683751e45320619682ee98ff1bb47a24c7b885a31e60f3811a98b30c7430f483f8e0e20fa12ec223065a09721dac43f076900762b9801c9827047c609423b8e2207b437d837109d614bc40788191dc21eb40c58c5502aa39ac11d4c4d8586070a435c1bb10d51c7e08e8bfc81df03bc02a872f0e3d30fe04a80931ac930f62d281ed023530e637986ed06ca0dc4369850b119530de15788ea98571c447b08c54984f29c453d8a6d0842302260ac709180d304e1d08655094130264a78a7b13220dc48394c0783ce40325fbc70d0a612f1e27e84c88f0f3e8480c440f8672250a0edc0ed201d06361ba8a0480cb27fc4fb842d1ffd00fe2d2840e803b15440ed801d051e082c01f80650b76097c13c82a11af501962a881db007e019400e828f04f21e1c05a822f0416157c2b7825f043a0894150818d178e35fc5fb80231ad200ec6d1909297ef152c60a8d7f079643646b44bef9cc604da457c35903b11e1e158801c8af7195c191867c82371c341268530803b154401f81db041600742dd826502362fdc00e8551007e076c10585bb04ca0cec00e855100ca00fc856811b14ba079c0ed820b0b76097c10e826514c60cb4500900b202e0e343cb8365148a2054326852d09ca299208dc55100ca00fc00e85bb0abe076c11780b5078a22bc2a881db041600fc00e85bb04ca0cec08d4145949213a4514411b83ca15440ed820b00ca00fc00e85bb04ca0c5c12f821d215a2fbc3c3811b14be088c61589fe8237082c2dd825f04ca07943878317043a0f14117855f0c1e05147c7832d1ffe14c401481bf023a047c08d836510220844501838d0c9a21543b189f9140a1ec42598647046a0ecc2bd867e97df15440ed802300ca02d401f822f003a0f142af82110ed61cd402a803b006e1c3c10585bb04be0874856860f17de297c1118a3b13fe402c42e87970c4a301a5f7c55103b6008c03280b5007e08bc00e83c50abe08443b5873500aa00ec01b81e50e1e082c2dd825f043a0994307832d09662f6621c842d144d12ce2988811101a1e543e6841b096628fa457c60b0f9f311430e8c468c17008c30547878c42189462647658cae047473d45af9cf2050a144c42d1fed007600e855100ca02d401f822f03b6157c15d87810eca083a00ec01d083a154403280af051210421d1c3a31429) (ReplayFast.packedGroup 6 0x1e543f9880d0e1a06f482a85190c6606fc60386570c3e2ff45968ffb1ffa128440e85a12212034c3178775104a1e2c1d2864e814f229c05380a90e1a057c30a801d13e60ed42df8a231f52301a054c60f02be08bc453849d037e02bc05381bd02721c343098615003a1bdc054841d0c4a10b40658a3f13ee0d240f88883023a260c10e8f0504c6272451b41bd86520c82054c1e717ee20443ca860f02be08bc453849d037e02bc053870d0c26185400e80a91406189c7ff811d06ca415407681bd0c5616a416582e8837b0d9410e8fc905e902a60f38bf7102221543ca880d0c1e057c11788a7093a06fc7c280af014e1c343098615003a0a244fb855d037a02a43154289980e3eec62c41bf99e218cc1918288814f2f64307815f045e229c24e8317051202d40f3870d17ee204442a80a7147e06fc4fb40a78c1e057c11788a7093a0c5c144801d0ba218ac0f38bf7101a02bc05a870d0a32184c30a86f3095622a44528a030c4e383408e836520aa3e3c01085a905960d7c0aa81670e52029c4c645a993362d4476544ab8c1e057c11788a7093a0c5c144801d0ba218ac0f38bf7102221544068f85015e02d438686130c2a157405481bf823a350c60380ef8b52187a054c1e71c1a0d943e680b50a321bcc4488895037e41547f4802109560b2c1af815502ce1ca44be80a78152029c07744ab93e22d441b480c303e225f20dfc60f0dee06fc08c841b08320e7c255847513fa0f744fa45d183ce2fdc4088795062e1c3410e82531c1a0d940de8a03023a0bd40ed9054837b079c7068365043a04e430986f30dda06f480585d113e20dac80b8a048ba30b2c75c428983ce1c3428c8cf10f5e18cc32b8289085a04745fb8c0720aa204440681fd07da00e401088550f9a20745bb841700aa187c33c862d0ba221ec39685a10b321d7a5d1c32d1819229e0af8223003a1bdc4538fbd061e081c4e3c2c71e2d229e196815e8d3318a47fe8698912f04d418a8e8711270824320855c89671c1c805885d0f2e165c30e874b04be349433a8142806f079c7fc8f8f20aa008402a8037007600e4259488b8dda1bdc2de868c91071c1c216893b10ba27da3f8cc071f76187a3b2c8830ab9189e453855c8693225c2ae4337913615720decf171126301c441415f8c2a007437686f7037a0f142e1815f1a7606f40af8a3d18020f143b2801d066e29743dd8a4f074218541dd85c31f5d0cde51e8615078a170c376860f0dee109c38881ed0692293c1d08531102220343f987cd10e2106c50081bf2072195419b8a62869307b43888a3d084e3e1478b89cd0c2a0f142e186f702560d245318f97064e2f8432b8a010c4e4004320832f1eed057e15b8615037a0f14600876502be1eec1dd801d0b86426c5d147bb83ea02bc30a86ed0dee39947d3853b077e030c00580130a2b065c04f415f856e06f41e2801d0c2a170c1a4815e866f0cdc343415f939607b438789c3037a0f142d587bb0eca007430a85c318023e143078d111f2e2fdc408880d0fe621543e687fb18b2419c094862702be3e6484d89c70836195428a415f939607b41e289c502be3f023ddc01d056e222a3b2c01d0c2a06f41e285c318021fc41a48945139a0c940f28053147a298c7cb870b1946293c3dd876514011eee1e28f850f763c5a3f8c2b7003a18540de83c50b860d243f84ba38c260074701861d0c0e38123f8c70f003a222c8378615037a0f142e18d111f2e0ca43f88ea108d6370474383408fe306f400e83c507291eee37b81350c4e12a20afc1350c4e40040af864106ca3a5418b8e0c8c4f184c30a86f70f760efc315831500260b3c13b41bd98021bb40de86270e3a43545104627980206f40fa8f85015e184c00e86ed0dee189c51e8a21139a297478b851f1ea6030c20e83b90c0e293c3f887cb14c5210640988108fe307b438886f30dda183c32a83271ffe14c41b28811101a215440e8ffb0d622e8a313cc01037a07d405786130c2a007437686f70186181c77686270f961fc2409c65b02461bcc37b87f30f2a3d823f8c5c10f9e090c84c4627837a1bb437b89cb0c4e1f2e19e86888c4f300405781bd03ea030c00e81ed0e1e3bb47a98d410c26181c20e8139016a185430785c11a222fdc3e790991026182c42085a10bde189a1dcc6f71e1a3994816847900da00ac1dc41bd98021bb40de87cb1e8a28823e5cc01037a1bb47a290d4837b06f46178945144229743f88a010dee3004057801d1f0a3c5c4e68a3d0a3e31ec53186ed0d0a27245278711064a22343e54c7b8e220c940f386f30dda183c32b8d650f4e204440f8ec71e8e0d9426686b50da629923f8c01d18023e1478b8c4b149e400c4a2811f0e22273419281e7003a30047c28f170de61bdc5318655058e190c22d90150ff21fc43a688530286093c33e4c2f803a41bc61790670636047415b8c7a9bef079c6b98d65102131ee37686f71396270c445870f085a3cec3388df70d12165c63d49c99dfe11ac1ea89c9094d31ee21681e50e1e1bcc376860f1c1a415463d836501da17943688edf201d3cee0f289cf1ae620443ca8ff4985f0adc83781bd090e300405a801d0c1e272c4e1888b0e1e10b43148c4b138e30bc80189ce985f07941948e5d0d3335cc4088855101a146432a8f7d1ff619f440e87330ac61ac439341bd9802))) (q (q (ReplayFast.packedGroup 6 0xcdc1e284bd149a047c0f286150c260cdc51d86f7081e27fc18d865b20721fe43cc87ad0e9a3c841c28b8b057a0d94076833b05d112f638786150dee0f5409989ff023a0c6c52181e5015e1bcc37686f721d2262407981410e921e9c1c2836506d20dd45078a6105960d7c3698643097a14422f3c3c5015e179c67689428bcf297c30a83c50b7e28ec28f85d10652079438786f30dda183c4ff85e70cae1edc429885b103a17943d6838506ca1acc3688a608b53088c34c406580ca057c37686f709670cec34443478dee103a032c347015e1c3401b83c50b56057c30a801d03da2fdc408885500ca12cc2f38ced128d12ce1e285bf015e1744676893280cb00dc1e285ab03da2fdc40888550f2a1fcc1a38f85015e1c343098615003a157425981bd00ca3ffc08e85e7147e16a48748871131a29447828a470bdf1bcc37b846b0c8516a605782bd05960bd42d4878a8bcf169462c44b3803a185401b83c50b7e17440af406583da2fdc40888550de61bb430781bd140601942d28c3d06ca19ec2f286b910f50d1e0af86ed0dee0d1c259901d0b430cfc34444b3806e0f142d586f70c2a057c22b801d0c2606fc1a3840f0c660c6c19d8db4881f088c19a869887ab088c19a8c0c868f00dc00e8615078a115c2d585bf184500de0af8037143e02a401b8b3302be02bc1a389431ea628bc00e86130c0e297c37b817b13fe0c7432b841d1ef20ae444d822f0c1e0e9c1ea8c211d86053c6e1860b00561874685906304aa37021eac03702be0d1c20743a78b4217bc41f4347806e28ec1ea801d02be00dc3878b33068e297c5268655023e0ca40f280af0c2a184c19b8629057228ec28f8899113a08bc3078607145e0e9c2cb861d0ba227fc2598ed901861ac42f344b38c3a370c2cb87cf0b32168470983df0ec21d743b8877d0eda1a3c25982531aa1179e5218dc3145e1bcc37681f120be13c40798e3719c6145c17086d0874f195408f89ed1cfa19f42f385ef10b21fdc3a584a102820e9c1d480210ec21cbc02a42cf84460c5431582cf16a11ac637986ed0c1e204c3d3881f070a0d943688a61019a1ac41ba86950d6a262452a85031c81174611185d0868f00dc51d834707ab108c51743b58cae047419481e510ba316410e885310b63e2c3c887ad13ae0be21a3c139006e2ccc057801d0c2a184c19b86f7068e032c06381c703e2417c253846b08f2290c0798cd90056045a1a3c0370dee007430a861302be287c19b811b13fe127452f83290e1e08bc30383471b86187442e8dc107da0f546d4434794be0d1c5218a2f0de61bb437b8f5f14c21b445a782d306fe3da432143478dee0f4477f41438cae047419481e51022203440c87490f2a215440e87ad0282050c17d82f918b20e140788039068e1b0c10f411b8446225a01bc15f006e046c1da80af111607d40658321089d222e05489369107088c19a8262895704ac82143b59a564074190c33f1115046e01b8321076a12ac08d462d821e053a255c0af083a10b47a9893a8237007430a8613076a12ac08d81ed17ee20443ca87f3101a02bc3868613003a1bcc37b862d128e29447bc865b0246127c22d8643057a0b2c17e8b510f17087431546c38eea1e2c160462d90aa146437986ed0c1e195c18e881d1ffe19e41b286b11026405c529411b803a185430983b5095607b45fb880f1dc2204442a880d076a02bc386851902be184c00e860f0c5a24cc50189fb1ef2195403f881d0c0e27d444183830236281437986ed0da22d3c1bd837f099a27c459c897c82372fdc407883d0e1a17c4274811b0cee1b0a441c6f30dda3ffc33c83650d6221ee3688a048c5b1bdc0bd8223128e24fc32a862d062e1a66163830e8c5b1bdc0bd8947044619f42cb85d1865a098a255cf850ab90ed60af86130c2a007437b8cf10f5e40740df817b0c6610b415c81ed063a237c4208bf6864300dc3098615003a0c840578f850aba0ed42d5842d069224ea1dac037064202bc0af801d076a33b449b43b58dee18543098f850aba02bc3868349128e07b45fb8811101a21541da8317063a3f3c49943b5815e18543098f850aba0d244a385190de61bb43078fff06ca0ed44998657103a19e4358901712910ed637b822317450d260fa83b91ef10c860af86130c2a007437b8cf1203a06fc0bd867f0c663e8c32b831d03da1ebc2168613003a1bcc3768fff046a0d9480b888884db1bb437b833b0d0d06fe15c8f30826711ac053c4a7094604cc1df403782be00dc0538321003a06fc5ec826c86430c5c4458289863627ca136cf8503ce1c3430986150de61bb430786f70512047482a80ed01523ffc2ae836506760ba434382cb0b2e281c63c836b0bca09b2144c0a913e506fe0af8d2b01530cec44540a782be007437b8223066a0c3c10489c6806f079c38688a7037a029c7fc8037083a189421687af147e27dc057861f0196216442d81f1102a1d2c3d689831e8e05040c18c54806f029c4538ff9037a079c386851902be08bc3098615003a183c5fb9055102220343ca80a914a2280c31382b91ffe196c7908629006e207406983471eaa1cb2054c0a703ce2fdc4088855114e3fe438681bd1f1e057c11786130c2a007430780a9016a3e1401b872d1ffe1e240df8c070d1e187a0dfc1e713ee27ec34c855c8153079c5fb881110aa) (ReplayFast.packedGroup 6 0x14437b80d10a2207a44a28321081d07a652e8711148a0f5452780af0dda1bdc08f844114020c6c0f44441866a1a221eaca45015e1bdc25583d5128a280408e831b0c4612ac4a28a5d0e2207a6782898b015243a2068c03702be08bc02880b505761dfc0a980af003a228478b86f714c6034452781e9128a05ec5008f53083a110407ac1ed01e907a65318a45149e07a4220c5a914b907a608f8a3d0a3e228478b86f30dda183c0f38709079e280419181e910263c14532881113163d6c1bf84cd0da50f3e45083a58cf63c5a068c051015e007401b88a11e2e03444a283491ea61eec22740d1806e29140af801d0c26185437986ed0dee034452e860b00a107a608e86570b5e2164429874b0f2220740a08bfd01e20e92068c0d114c5078e3478be081a31c240f3811b1402047419186571e0a08d44c58a6506fe405a028c037147a147c00e88a11e2e057c37686f711ca02940688051128a05ec50081e90cfe293c09181bf14c60c740f18a5d03ee14ec42b8ec909f629944c58a5706ea3c0c0ae90ba83c723940f48d6101e906fe37686f70b4103d6388831d108214c2028c8e511423c5c51e86150dda1bdc07a8a5d037e298c0b090230d0a293c19a85970b7a047c5008a210cb610ac02883ce837f03d452e88e503c628f4052851f11423c5c30986ed0c1e0ca40df8a4f023e1954764898b0c0e28c404e8d47084a021c53286ff0cf613d45008cad102613ec3e8872b103e295c25a8418837f28f428f86ed0c1e1bdc032846b094e280425181c70cae0e7c29d853f18ae13ec20e8a6514ae106c37f8695104103d647281e311423c5c51e86150dda183c37b8d6101ea0584527811f037e18cc51041bf814a0e84220841b09421f3436d8fac82c31bb437b8633026503d66b088e503c6228478b86f714c635cc40880f5149e04d45008323102503d651e8d6111ca029430781e314c635cc40687cd08360e7c4508f170dee3bfa068c03711ca29140df815f0c4600dc51e80a50a3e00744508f1702be184c37986ed0c1e1bdc53180d1128a05ec0fb8a010a7e0c740f4870b0cae10740b08a4f0246204c07a87a70e560e140aa83651d7e09a6165835e82c307dc29f841d0a3e3c347d38475073e295c20d87d70fa61eb437383850d2a0d9480b8a6481a300dc5318a3d014a00744508f1702be1bdc0f1832902c2293c08f80d082c300dc19481e3147a029400e88a11e2e057c11786150c1e1bdc24e8065140209a45cd816087db262c1ba8a6484d30194500811d03c628f4052851f078a09a456f80a714ca1d1c23a8f630e52295c0ae898a82c3047432b83ed0b5e29947b1898b01e605043a387910f9a05822d7c6ff0c8e19e21f6c85910a61f543c8816188360fb417d40d181a2299409a8a010e162e6c07ac6550a3e1bcc30788130fa21cac40f841902aa12d41ed8bc714ad034608f81e3003a00dc4508f1702be1bfc32380d11ff602f42d740d18c8e1bfc32a811f03c628f4052851f1146227c307867b14020c8c40990810fa21cac40f80d101e603d420d841900ce1a5434b83a902c119ee37b813484d31bfc323813514020c8c32b826915bd06fe01b801d02be06fc05483948c6716f434241bf91ca29740f58d61148a28f405288a11e2e183c37b8a630e1214c4408880d0f9a106c1cf81bf128a05ec7d38a01149e0c7440941bf947a358447280a50c1e298c0f587090a6220343e6841b1022215437b81bf149e3ff41918135140106fe53187091ac22394117849d00ca28046b38c0700a20fb201bc15f006e06fc311c6f70a2116ae4098da28a230cec81141bf8c2a007401b81bf215a16fc0fc8f850c261bb42d586070c4618cc28885a50cf61a4c49c467ba15a02bc313ce7f1ef1144630986070dda215c2888f168c47184c30386150dda28fc3138a331a8e3c1c7648a67131a0dd47b384f50c462962319c6ed0c2a42b42df81f91f0a18cc76485a50e0e184c30386ed0cf61a4e29d8e3b0a0e13ec2f883f314b629041ee8e108cf7184c30386150dee289c4c083291e2e351c22f8a3514560dd423584a31bd643645e246338c261bb430390ad1f0a3c5c6a385119d92285c51285f112fe0dd427a85110c4713ec76a8df302e60e02305d0ad0bcf00741ca45ab803a00dc0df85a9a15a0e522ccc11d171636e43684511943225fc50e8a16866f0cdc4a444bd82ce070a22fcfa1182506fe01b815f003a1bb40df901d074f3cbc19c8f5d029d0cde7b38940837f00dc0af86130c2a007437686f705721c3c0f281bf19e20ca428888df066e3e8c76488c70c0e04d431988131a8e1e9c444837507090cde19487af0a3e0ae443b801d0c2a184c0df870f006e057c30786f7026a18cc3038823097a108c46383370caa0e9c08f86470be219e441f885910a616643fb8791103a40dc80a8bfd0d26117a288ccf1003a185430981bf057200dc37685111f463b242f786071046351c16588890c460e047f745118dee057c00e86150c2606fc01b80650c661ebc15c86ed0c0e208c25e88c71ec63b9444484ff0be20fcc47083dd1c2512f608e832903ca1c3c37986ed01e62e2c3a487a7070a0d941ba86d111110cde444850b169d04d619685a880cb088c09a8e870c820c5201bc15f003a00dc1e285ab00ca2ccc20783371285103e0578cec866f179c38786150c26)) (q (ReplayFast.packedGroup 6 0x351c4b38143129e0c7408d8f631249046e385837103be13c404583850f561d5c0c58b3902aa1b6c4a940d1a15a25544428f170c2a1bdc1a389750b5204cc4ad896b077617e47024065803a046c06880511a8e179c0328c7f01a3019408d869901de00dc00e82ad13d62bec194870b03ca0b1c0688365070a1eac3ab805115820f3c5a789b3099a1404045818b02ba2bca163cf851e2e1bdc5738051058e04d453d42c78652144407981e31365019634c803721f2046c0778065059d087e00980b31f15019600e821f0dee00dc600801d0c4e3c5c19482af03ca1c2c487805111fe01944898135186e30e42d540658dee3d8c03288cb186e03cc278808b058d0b3e15789168237007408d82cf015e1bb47a28e7f08210b3e08d801d068e1a6401b86ed21f20ca4157891d03ca39cc3d2883d0f561d5c3d3885506e60b3c4878ec9013a232c47f84f50116062c2fc815d196a13ec48a42cf8e16191c25a85af11961b840f989310d7d046e34c80ef0c26185401b801d0dee2bec45c8afd0dfe3c5c1b982ad065207944f583850f4e215408d87950dee04d453d8657023a0be440982bd0bde2bb208dc6ff15ce191c2d78ffb0cae2bb408d8a7a858f1bcc3768323023a0d3464c421f80a2351a0dfc647095503be01b80ef037e0ac44b941bf81de007416380370d3225544b28427055a24bc0df894f063a3ffc73c837112ea0c8449241bf910a0e92077c01d058e00dc07785c90d3222ec54d8ae11e2e31b433d8cd721ca39e41b88aff064226e20a1c15f0ba103be1638037003a0b3c34c81bf045e087c0778143084e10cc5534143a1fe2a52077c3291f0a02bc30780ef0c523c5a077c0b501de149c0a140ef94d60c8c077421f837e0b3c00e867e8287050c8748c088287079c6b9881110aa1c2428c86571fee301c30f8679009a087c2d187751cd6050c39340ef81de29aa167c1e7003a0b1c0af8527006e1bdc72584571ae620443a488d111e618b45bc8135186e0c8c56f86b0858f184c01b801d0dee188c22080af0d320b1c4b98709055a24bc18a82cf0196031c4a781c503e201fc18e892506e23b8c791896f099a139c76a8966862b1bcc37686f7083a014409a894f063a3ffc73c83650da225d2163c699088202bc3118613006e007437986f7058e31b4388813514fa335c08e83150196031c0e281f100fe26e41b88f0518aa2ba43d58757167a2bdc2378ed909950c56388831500a220643d68c5506e60dc457f81e313710c560f3841d0a610b1e34c86230dee06fc09a8cd70dee188c0df8135045e1c2434c8441015e149c01b801d0de60b1c06580c7038a07c40288c27076a087415083150826432a1dad061013e0ed410b8632862b08741508253062a432a209c29304f6356a163c0b5078a149c20e80ef14e2309c53690df0d860d9c53440ef83ce35cc40888550e12047480680ef1fed06fe3848699088202bc3118037003a06fc68382c70682104c06580c7038a07c403f8eed176225ec1b8869314fe3c8c4f289e9099a3b52209c2c7068200dc34c8d07003a06fc0f38441015e149c20e841303e2030c77686b517623bc2209c1e71ae6203c3e48d070e12149c604811d1bee415477889dd12f6060c20942c7806e1a6400e81bf0882188c39482c6862b0a4c145827b19f90b1e163803708be0c5474a82ad13cd0c5600e8051058e00dc37986ed062a3bb43a583651cb91d2e3688e5d05260a2c7968c03049e34da18ac0af0dee030c0e383150542318c16f8e5518ed1ca6156910513c51b9e80490068d870de436146db8596070a349cf0503761a4a361c2cb1ca1117e37986f708be2cb2167c0af0196031c0e382ce8d6b00dc00e829305160144687469381e63cf2220c0370d3243e434c80371a7e1a4c34c86b50a4e00dc4688c37064643d422046b58d320c5c2938037003a0abc87a86b19ffe39e41b280d112391a6615880368d271bdc60081350c470074311862c8cff3e141d246338b2e097a316c037003a3c5c313c2b1055e2202311cf851e2d182e103820504123f722c2c5850b851816738861e8b43371c1278e168b3b04040a545998672042459f41e983ba07a41c2451183ca1c2c37986ed0b3112d607981e506ea13cc78181e98f4e1eac3a4875703d112ae08e86571aed12860e980ca88d7074c064444183ce35cc79a844088bf116c32144418e121fc220bc46b094d0f7e2df826487ab0ce431643cf8de61bb428686ce868f1754302432186fe0342187c20504120c3a068c6f30dda03420f4cd210281078e37986ed10c106fe2c285c082bf16142df40d18da201462ea8606806f007437b861502be08bc01b88a11e2e014405a82bb0efe1e043c480d103c605840df8a4f128a02a451081e90a2229720f4c1e5147a1c44213853110221fcc1a388711401078e05788a11e2e18a451e86130c2a183c37b8a6303c629748568a210c0e28c46a38a650dfe04cc52781e90c4e25120f4c3a1083e228c44f83291826117c3fa85a30b3a1f4c3b083df082d078e53180af11423c5c37b81e3128a05ec33f8a011ea6293c20e80f483c7298c4508f17147a079c0f18a4f079e28041918813102222346b941e383ce298c38480af11423c5c51e8c4b14020474191865703d228842138f8f03c6301a0f4c46b0dee3bfc25381c707a2032a068c15f006e) (ReplayFast.packedGroup 6 0xfa24a9c1a31ee9125624a8f2a929f146c28c894e88c7146c28e862f08c513de28d851d0c5e122427b8b8108c513de28d85190d6e122427b494f8d6e13da4a5c577073124c628f851b0b9a0f9a1d6c51f0a3a0eb21f4c06107d120063de8800925f147c28d8aa2924b198478649238a3614643f38805208a13da3eec44b0ecf1f743b34921803e015248dc763104e19d42fa90928a5f1c3429749198d72159c2fe491783da30aa48ac6630df9194e32986f705f60874155491180922442489c37f0dad00660088019013524462c983be921f11b47a4435786ae3f6a479c56b207523be0ad8fc51f2518e631e86390df923b62b98398919702c415448c589263daa461c58b0459230608181111e91197e5ba81d88cbb197c32e855c9177141c29b48a98cc21a120bdc66302f522962d888a4914f1bc45a548a58b6e3b7202dc7130d9d016633084a88003016c00080589147228c2e341658aee0e6a083c7170a7503fe08380ff1e9207640b28f909147096c44fc58b0b7d226644c82b9055e291244ec8f311ae0ae4510489b92360abc5314899921e0ac446e48978b4a19f2021c55500852256018839687e7177c1f948918dd21bc434240fd83ee03de38b853e800703f400180f6846707ec119803920b60832446c03b0c3a1584127857d0796425a445c5671d3519960128e988c531a8431444178cca105a09ac66702691c7e191871e910b199477f487b8ad2391a43bc7171e891b0e35286c290c31a7c6bf44b18a3612c23fac40b07fa322a156c2ad0fe9216e5138a2f085a28c236dc6db1301109e4308e4d10b6109c55348619c9a2b0442dce4d0866107c56e485989be13ac572415982b227323facd0d0fea10e448848579b82093c610484189262a1a126c70d049a14ba0f4c70f03d120fe2b283cb00761d72410c0f303d1207e4958329139d078e2598ef903c6207c72b8036903f1bcc37682df0da1204e08e80d183c203cc068415982b2270a3fac9db085a27623f8c40b07fa32823ebcdb518420f346e047d386423b0a3e8c1e71add1f360fa832102991f267ff89ca8d6b1ad454547bb930a0da450547a5824a3ce20f1c1e3096742f403241e39df212cc37986ed03c61b441bd80650662185405787a51ad11ebe3d783408f6f090c1da469985de1a6417347af85fe0bb23d2cfe704591df6119877c8f3f003c85047998c5e193a3bac2330ee91e2e036809e8f03308468582331a791afe35f8a888eff108454a477d80721d723bac0390ad21d723b8ccbd027e342a3aec0231d3a3aea074c64101d11d6601490568e9b318c01b474b89aa2ab2394c203042e006a393c1bd218e251a38ecc9107fe36c2314c37b06c1127e24f86288db70da41b88a088d2f1a5c4c583671331127e194849e8d83004400c809e8d7f392454c46b5885a2a0a358c31d0652252a17bc65705ed12ce37686f70966019234cc0dd022d1a5e1b8836914211a4e6f786771bd519fe0f681e503be248a33dc69702b618b225bc69502ba138425b462d8eb21b02314c9930636249a313c2d105d9188e630879f1f25187e3d68c5488df11bc28b45dd8bba0fca2f3c5010d9d174665984051c29172627f8ee48443323405b8c1e807b00f411045ab822606c22d4c5070da510962128adc8b4736d47058e208b3b07b429840e981d2120a2ccc4fd0d9d104e32b831d08250d2e01e834a8b1b163419488c08b1b231418d88ec8a2b3a4c02b45118022006404c44e38b9e1d6a1a4cc3b069236d225acd291ae2382466c89191c4112ae3128c328943173475a449f863a2482235c70f07090bd608e82f4878716341e1445f9bc618746f044418be23a3a209c70b20d5103e2be8178879f008c75443c7863a253a1dcc70b213d0ed60118e9d04190e9e1d383b5079a0f1c61843b5988a0f2470143a7987637f41e58e1c874b43b431286211c750d368658a7a869304fc66c415f8ade057a190c1c71ee508ee0e384a0814701b403581d880cb019405188d1006d03d601884970739010e02183be80cb00dc15882ad00ca07d4051801d0dda02bc7c28c6d1ea6030c78b841d00fe0c8438e83b913d6279c4ee80f50476274c61f897a864307d405780c3003a39fa099c06d0a29028e032801d0dda0e9c00e803700ca028c3138f170dee05ec37982af0562246c47582cf063a07b40998c550f560f5440a890f0a5a138c47f413386e20d9c46586c311dd028e3768065003a028c38e815f06720f5413282170735028e0328037003a1bdc158817b015e3e1420780a315f629ec78b870b063a0d2457685991366077c1b885aa814701940578f53003a00dc158840f083a184c7bc86071f0a1bdc0bd81f50de61c4419c83d5069a29f45638ae91e2e16644d4834913722bc41b881231d820c840518af7042e2a0404f827102650d360f68711015e3d4c20e853110221fcc01b801d0c263de430383390642085c76c807f1f0a1bdc0bd82b103ea1bcc37d8f170b320d2404f806d00de076408c834d063a0e0c4c88a751dc6195424f8eb714f10d362098ffe868f04942ce801a8643096c1508cfa862b064404f42f9838a3eda163c02b013e055600b81168287073c1b14133859643ea08dc1c708d503be19484b481a3139c6b74065806e007407780650d3222144b989711e2e0abc15688c3125e42b4068805112b6))))) (q (q (q (ReplayFast.packedGroup 6 0x24007839d0a9a005c442408188163642004c40b1b2219d444b800918362a1c1eb83d11b3200946818d930102361a004ca8701da179403f8ea7072a0e5c0048d92912f225c202840d1201240e2068d968ceb225c202840d1202364c2468d9c810307ec14d86750716035401d826b0ec6020438d49019b163a446cb48bba1121daa44bc5570a9e0e740068885880a0fde1fb8d8a903736441eb8d989007088c15547f18caa225a3bcc2870c021de4784479d86363e92135c24904d5056e24c815481933e4c0ad86230f3a10743ab80c900fe3a0a3f2c63b05a11f8666b89728cfb17341fe8600888310e4220423d847a08fc33e42698d4a09a23efc0af0c560aa40ec861519e91f762d985b90ab91e3e5f781d88c07180c3f88e09080a3292301ce1f19620ffc70945c18aa615342e045598ab2154430147678aa615342df46858cc60c42162c2c50619169e379835e89ef02dc047446786362512224c9a1156213b455744478066252a204c0b711190fc621c8a3a87cf15ac40d8798877710e429743b781aa12343178466848b198425141718b120eea0b6c71509fa14da08dc17102d9014e2d3805281eb05cc355835e809f013c224841d023614dc27d8f290a3e0edc027841d023614fc0e384490a6e13ec27e8f2901ea09145df851f07ce198402c868507a60e521f3c3e7081210f422343b7959e240421e8a9e82370edc20e8449009e03d4375811b0a3e0fc45678a9f087a42b448043f18a3e2efc02787170e2a10241f8844795c6191c57043f1876e013c38a8717177e147c21e90ad07cf2434323890a876f1074224804f01ea1bac223811b89f63f7c0e3853881eb013c28f851d023603d438b8ad481eb1074027851f0a3a3ca407a411b809e11245df851f0a3a107408d8647076e14dc27e8ad6876f2efc08d8647009e147c28e871515ad046e20e804f0892147c28e8acb09f614e40fc80f595a6240c21e8aa0809f1d9c22480f5048a147c28e8519083a2b4445883f109ee046c722804e82371d9c27b83d30a3e146412280f50892147456888b102360f1428d832b076e11d42ae85cb170e2c345c9803b075e1ecc3e083e712620ff45b385db1775132e018839c876f132c0e683b70949046e28f8519116214745688767089203d4122811b159a0fc61c7878f076f0f4c5db411b81ea2edc12284871c8a147c28c88b10a3a2b443b38449177e10743ee804f20da0fc2027c51d0a32147c56883b71e8216d408d896313c2241c0278b0c8fbb09143b383d3090e391428f85190a3a2b4420e84a50236241c58680b916490fc623b8475097615741f8801b00621f6e4bd8bb28fb30cf40a747cb8e261f2a3c7c469110a3fc425286f10cd20734306855d07e2132a3b3c51f0a322a4c3b38b8707922c323b3c78f01ea1d9a3c7c2450dcb1b941df47678b122eda372c00b07311a8e7d9838488971c5445d44498896112428f851b15b60ae4856890489ef03d45db444b8a3e146c2258a910a3e146c21a8aa28897147c28d8ada8893146428d851f15b1111e122839486571a8c353855c80a7014c195439b80620e6a195c32b0dca06e40e086df1cf50556006815488132aac3238aa881eb2efc20480f5088e2ecc20384f7174d111e07a87e10812186c1228bbf0a3e14643b38ba717263d745a2848d08c61f943f187db108a111c225888b081602d45bd8b25034e00bc038809881eb102412280f5080e102c5d987d9164903d607a824508922c943c78bb30fb3124c722478f977e1024017861b048a147c28c878f10061f6c22383c50731112607a8b0d177e102412283cd0fba11245ad87df0066201c3c78bb30f87124c1ce478f92f6253a07ac24501e9112628f8519089113e61f481810f86201c27c4449879a25aa204cbbb081211247dc8b2488932efc12284491eba124c2438563168a2e9c317846301aa1fb43f18b0d0e8a1e3c3b68845004202447598b5b16e60b7c16a8b7b16da3a2c496879889ff1c5c29b4449977e2ecc5928b0d0892125c4ba83fb20fa2e4a224c48709362e9c31784630fda1f8c3b68845089202445ad444985c63acc5b944098fc22efc28f851909fe2a1c243892317662c3420489910172125c2248ba712aa1f62491ca87090e2efc2498ba708c61f943ed896489ff2eec1228bbf09fe3d745f88487092e2ecc204892f0bda248c2318ba68bdb175c2ec84c289ff2efc4c884ff090e2c345d98b5b092602444b78ba689ff165c5dd8991048a0e7400684ff07fe17b45c944ff977e147c28e8aa10a3e146c28c8aa5153e2a8c5d984fd1556191c27f8aa893232efc28f84cd081225d454f897b891e2d124bac51f0a3a126c550851f0a3611a4551496fa0ba118a4b5c0b90891259e30385d91725259628f85190c4a02ec22549318a3e146c03485d307dd0916122856f0fc22eda454c7150a6d20064988801129d1f861e68b0c8fbb186c28f8519088e1f843dfc76d01211d9e28f851907fa24c422387db0f7d09165df824512c913fe38b88a8848b157c2a685770fba259c30d802f16b6091414787670a3e1464223844b080e0ff405a8bb3172601c476b90510132140c5d384ff03462b9c2468b4492cf15cc5dd47dd8fba15dc5ad47dd8fba2c924b2c56f176d1f7628f85190c4a2af405d87dc8ecf1d9c10749558fc6118a1f4c51f0a36) (q (ReplayFast.packedGroup 6 0x8cc0d584cd0dea1bbc1bf811317e21b521fdc3fb09ca133c55f43fb9562134c556423380aa1cb20d5c055099a072c0e8823303560fec396c9810562269a1fdc233168e060459342338466148c02a84cd0a421cb478783fb056228ba1fdc5210a46015426682330e5a3c3c291805505620fea396c6f50dde1b3a26bcabb056228b21fdca2d09a628d2119c4cd0dea1bbc30486d306fe0f9426685250a461e7c242849b00aa148c11983fb09ce1d2a1fdc9a3099e26821f2c5570a9e181a02ac05509ae2e5202ac4d70a420fec2018055089e20fc2688b2280ab01541eb887880ab135c5ca83fb00aa2e84290887f089d0156587839f115615cc5dc8055168e037c0d983d90a42115405a8b5d04d61c9443e405597720f2c01d88ab09ae2e5420183fb099a00840768389106e14845d08b27178211547dc8563016a126c3f4824f16de0154100863101a61cb4397876107ca1c6a455c4d7172a10045de44d78b3e135a447c5730c0d220601c803b16c921fe1e88b8890fb2da413c8b5c90f30fec5d048598016429241fc83f080e10045c7483f973a0fec5d244d78a463bac5de840d164d08ce2908523046626b44d284d7136108ce290852317d208cc557463383ca080c209821d0c6504d612e8223026a085c10c812d1e2e3f323f8c65b1ad51f662de868a8fab043c3ec474d89d2245a137c6310ace1ae42e7864f108a399c0a9826e8d7f09644ea467b85a20b4c230460f8cc21a222dbc1250299011e0238bc28b6316dc2d8855c8c17376c2008df08bcf3eac0d5459d812a1f1a2acc363053e076218ac5731da107ae015806c836f1c2c0f5831d0cae06da036c06d0629155638085f11fad144627d853b038e3f7a285c82b07ea177446544c98e0a26ca258c7051219111638387f0885b1a7c2f342c58e221672096c12d0589106e037835680bf0f4402f416580660592027c04f173d106600c8f48869b0ca41a643db86de19ea1dcc4270d7d0ad619483b882c315540b0423389e22162104c249107d080e18d90ca83d71c2c62c41dba1c60c8c0ed88108287008c11940a58256016200cc019014a3e1421688b3085e2202052c0a51f0a22041588878814b006415a814305720d0c459888f0a1602940f58203040a081c31f82a50dee183c37981cf03a6182c4558209062e096a104c71118aa245c3d584cd0faa106c20c839f07b612a426488b5116e196c09184b082870ae41048205040e18fc15286f3028622b200cc01911723e1415c887e856b3e1415b82b5110110b600c8445085a21fa222c019088a10c4458442d885a21f2285c8a106ce22b200cc207040a0a9431f81c90dda3e1410180190a2214ec28585070ab21d32285c0110aa20e7200cc6ed1dca080c103850b0ab200643a641db823a1d243ca814103b61c7a4e4c6f1114a2d2a36ecf1b15f21b723b9c27f0ee5117632d845c938f1bcc36949c38e063d6a33cc657063a19e24dcc6f10da526ce4868e751e8d208638583291041117622e8d6a9353078c1ca499983ce4152296cf570a59264e05788028ef70de47e546378c6e1dea4c8c33f029d09362168611049925ee190815092eb09e41468c7c846f090411b8cee8ef7035c160c34505821dec784497383f6009c0308f9a842b07ec2b485cd202208524b7d09101f525ae0f18f648b071bc43748688807b160c01e433382520ccc1118f371cee052c16e825a92cb143436b47fd89da07843818cdb0ffa3d6a064c36f0191258e1bc8f8a92ab0de413b463d8256129223ec63d08f9252e32a8329202a2be433c4885903e2212497c2cd05dd24b60578c00924718e4241491b83c213546b1490d86d640d207bc1f901ed17562ea85d70df9242e600890580ca0e52481cf170aba176c15448af861222ba161c2c3070124063748642914f198c812468d8e261a3244dc5d50bb63d9244bcd17051a325a442c9cb12f2324c4e8446d88da04bc253481b9a0a38ea3c1c89b056233c222fce4f08bd1d6e030808e8dcb18c4160467597e6026a2f1cbf3013d09be1a290b704dd157e2fd8073055512fe38988a70da10e5605782aa80970e5c0258394894f198425344098bb62d421fbc12919e90fce5e8903c82fb007c204407580ea0fd2040c4bf07e5002620680090102332c44a84991b2d02062058d91080a362c0048ccb081a365c1eb8f5d0932157c2a6854f0aee43046cc83c501020e1c202857d1b2636746818c1b07ee18bc124807b123605f46aa40818012101420680810bc6017c66284e31b11178e6c68cc709c7126444a405f8f060e64005800d20d20efa004c00900be0206482808080bf101402f800d00120e646c587831b0d002602f8009004a102c2028903092636742f18d03088e206c27184091831138e2be8567070e017406a862f1b1601ec60d8d55007607fc27145e39b3a00244818493070e017c0068487081607ec09087630ed21f8c41286e50eb6035431786750bc60eac232475b9b1e397c6ca46e5870e15f46c985e38ace18bc83c879880bf002420689010102364c60d88850b960094205840507160354372803b112e111c40d8d8b0ac215f42f18d9d1aaa18bc0ff805f0eb5225e0048487112d1b966c388850a9a154c1e886e4920b0f446c34897912e3672480c4931b2d225e681867581aa0e2c01281fb02422f8c84687628013) (ReplayFast.packedGroup 6 0x1fa413d829118e905ae2fd816b0fc919d63ef86751801219e1588d3e90a304fc671484b878e0acc2c6467581521f7c016826d0ce91f7e05487df04aa275241fcc87052a36923f4cc8704fa355a3efc7df01521fa43a08c97102f0a546f647e9815e006401687e913aa00b41368c6f0bc51f7e054829305221f7c2b882551de63bb4561874106620e0c64847df81520a4c3ef881705221d0465848378e261b4240bc0af003200b43f4c0c10fd2094c112826d17e63d9404f801b00da3eac0a180e105d11fa601680af1dda152c2a6801d17e63d9404f82770dfa01140fe47df818e02a463789d50fbe3d94136c26d00c91f9613986f48fbf02a43c7c02d20091bd600c82190de91d062ba877c8dfb08b47d5813102851bee158895a815302a43c744d980a20a9a20ac37306e2267a054c0a90fbd067e0cf8197028509fe04d8c6f013d09e61b98371135d02a613c8d170dfa02a400c827f07ca300412f856d0c0e176c78c427f815e226c20a40a98df609e405480b5015e00bc39986fd17f2346c13f8cf300de027c0f880cb00da3a141e884d91a32344c010888c8dfb09e437e47339136223a036c0c100d9000e399874100051f8612b8ac28f1f09e437e8d1689b309e465f8293197502a637d802f01362fcc03280a918010a2e15888fe80db00ac26c806d0ab109e6147828b04f237b21acc20311d509e63c780af04f2176c1ac84159d9e0aaa1acc78f06b2089c057801907ca16421acc2790df610243c780af0bb61f8430480c10c0e152c1ac81cd19ea1054792435980de07f40a1809f06b200ac17647e180de102405785db05f2032c0f886091e4a181c04f8fe70a9600ac86782ee8fbf134437d478f8df61d8413c477d9136181a3bcc77100a22fca3b8c02f01351d860178f508ebb08246ec427984f20a2c6af475b807215fc84b474f8ada1c923a5d0850b7d1cb6051809a8dfb0a4c69946fb99a2225a37ccedd0d9d1bbe469831d11cd1b5608d84c68d7b038409b43c799ae0f1c3f0428d8d7a1aec71541578ad6390a05dc28d0176009c0ab86d48943188414784a08dab009c3ad40a78cc2029a351c2cb0d07078c1c046738b9e1de232fce191b2235c46ee86371c1118ee0b5801a8a6f14e429b81c7206518e618d832914dd17ae0568fe68bd310fc16245d583923e1a2e9c1290285118623080e88b5b07c40fe459f84e205bc7ca82a88b2315cc4814559808a01040a1452586b2050a1f8c42307e101de03b81428a470cec34545218a42436c5104521951e212a26cc0c103b113563b88bfe802b00542ac4047802a011a25cc0150ba9114600a8922882b005445743c9802a1e3a189c0150fc90c4600a87de81ff005407f40a3802a028a15fc0150c71094600a8914815b00540564233802a18ea0fec0151fc5076600a8ecc81c7005407141d7802a21b20eac0150b21074600a86828397005477d4171802a398a0a5c0150df9050e00a81d881bf077c1b486a31e7d031632e8688811f0d4c15440558346027200ac1d70396031406580c51742052c587801516ba008c29180df00aa2c9c05c8143172a219c2cf83f518c62ef402e808f20823a5a0a1c0b901be23d45e084150ad61df45b24055818a2e84587801516ba01545da802f17ce255c3398b31172a12645e08ba9168e18bc06a856b0712008c0fd805502862ed206fc02303f601545da867316622f045d4856b071618bc06f8b27005e2f9c4ab8b9509322d1c06a814396863d445be8b690ba601a440b82810ec6050c3af871b07562d9206fc52308160ffc5de84b91729031658d80c5161e00545ae80b510fe0f5c1048bb8818b052c587801516ba05c45dc80df018906ae121875c818b14845d08e4b002a2d74587814b02e22ee40eb81cb182e03120b8c521110209242b2875d016a08ca0a5cb0f0a4a0f140a585eb1771052e1e2817101be0f245c4410b82ba246a06fc1d70a42072c7428450802b1b540e886f90daa1bbc34480150296075437c885106220b6426a40158df61b545dc874f01be1be436a86ef0d0e2ee4117814b002a121c02a8bb503aa042c09f8021128e06ac0fe8b8305b20c445b8895101a60bcc07c8b650e7a0f2c39788f883fb0dc41b989270a1a25da0d5c6d501be042c09f8021177208bc2b185ad1f522d92085cbb9106e08641178015090e2c5c2b181ab16ca0e1c0fe8b03040218c4759810b108a18743af908b162907f616c8383160906ae5dc8b170ac620dc06f86f90daa1bbc3438219045e052c00a848703aa08740fe83130e4e06ac26c838b0c5e3acc08588450ebe172c2f48607162906ae31882f3057e1dbc759414b8daa07540e58150802b1b540ea81cb0cbe1cb43a5814b168e06ac5e08b0f00421d845dc85630e9e09442d689691712123400a8ba88ec3075437c84d505b20c4442886fb8df6075c12a82aa8e97197c17284d48e5b1b5437786f90d11197e36a81d183ae07540e581d10cbd1bd6134855c8dab275412981d70df60aaa26cc5250a462c0c77a8b0a89af005c13b44d587062df20d5c1d703aa072c0e881aa87932c3c1e48ba0899f162c2e141718a4a05c21fdc02711e508ce7258457174106ae32f8b0f027e2d1a02ac0550a4206ac51782b1158106ae0d580550a46135426b41ab835608cc267811300aa148429183fb15722b1426c8aae899f))) (q (q (ReplayFast.packedGroup 6 0x162c150822d059a09441618684859b02b405485c1059a09da37ec291015e02b477780a90df70b346b446e58b16156437e4585803a1612259c0ab1ea50d8e38486ff15f90d361b186a506990a46148833905221f4c1488339052207d405486e505ca096c11280af03b212cc7b246e5829e0a42365c2e5029d0a4605682910d8b15b43be45f78ada1d2a148c291015a395c0578255072a10442de8064852302b414885bd182d135612a90610e510a460328395044602b412b8255052220fa147c4d5051e17da33ac2a104b50a5614a86748d0f0b341c04683969e072a0bac1050035055e3d0831f1c7e34cc6cd815701a605d218fc28f1a0634d469780d30c6221943b786e4852b0b9413fc31f04fe0a54671467781263ba2335c0a3013d04de00981368ccf32bc33b8cb284ff0c7c09f8295188d07560328719029504d606080bf028502b605681d5026a30047b286f70dda0194198868680830a9c154804104fd02b609a88d103aa04d400c80a9015e3d94315858f0de6007400580451e2e199c34180ad032a3b2a333c66702ce1e2a333c2cb06c50a8e04a86fc83ab04d460080af03aa3b2c03781d5054604d460080af12c602a2151c06f026a30040ea8095003207c405780a9032a050c0988cf50aa625520eac13513aa0a8c0ea8e568c8f198c198868c84a31c4c128455f86620c1438c81f90285075609a8609180202a41bd85fb00261b1436585db0032078c2af814b03aa08b42b9866684ff0754116426d9aba40520b0c2d306c504d60b0827f003202a4172826d05be04d47b282a7055208743f4434d8d521572000c0b700010c7e78a8bd4856300b47a8427f815209fc00c816105be04d410b82e50cd60ac40a780a906fe39bc16f868b109619d2158c0a902c20b7c131829f003209b410b82e505623de45f987a4856302a40b082df04c60a7c13f826d05620dfc323841085630ac424380a902c20b7c131821d04fe0dfc00c813504da085c16c82e50cd642b434585e3018e19d420e83d1078e127c1a685f5011632e464f8c8518be2f6c65b8021063d18e631c8f15179919d66478639852a370a1a6c6fb0c720d32323c2170bc50ac60b08219042e0e7213fc16104fe086410b839885170d540ca838084ff02a40b082df0d1602a40b0801904da09fc33a82af05be04d433582b107aa212c14542b18152058400c826d04fe19d43c182af05be04d4172866b1132191c0a7884b17190abe15782b1123919d616f8263053e0894113868b0ce90a2e14585f91b8519d610c82d905ca00648568c0506423b2c38c838104e609c42ae8729057e03aa13fc0a902c20b7c131822504da2fcc394821705ca3d445f98263053e09fc04f8a870182038c0d3849a8cd7058405482e50032085c13682df026a19d410e866b1eca0aa43f4c5d50d161dda335c1610aea1c92333c66b0cce15721accee706b11e86671828f19790d6621d90f282c31e8472b825f0fd21e840b0889d0ec220b20b0c0a90fd20d6404e81a7203e115412f835907b23d34017801904fe2fcc00e8f1702c20e721acc25f04ca1fa43c18223043a0d62167c2b1059d0d461a8880c907f370c1478d0a905b0f144888bf4869b02a41b282b11ffe0d3240bc54d16a11fa613687a11cae2fcc7b2825f044a0064017801b04ca02a417080af0fd203043cf80e306f2069c5a8849b10591fa6017827e869b25c41a68afa8f43099419d826504be088c10e87a086b30d6419c88668f8f157c153408f811e0baa09bc017026d09f64ba8c6904fa33e23d0c73306721dde3c1886706b302a41b282af05620d623a0c0a906ca0abc158863311d51b661588fd2895712ac60a46c38e823002347c725054d19760e48ea28a67184c78b86c304ed039e3d080fa815302a4073844685230ac41e3427b8a66052a0b5c65d0d0d039e054827b01ce05ac4688019015e0aac00e8f17014200347c58c0504d105ae07380a91dda09ec00e892d0555039e0b5827b0152085c34782910b7a01940734693820602aa073c01901ce040c7e6468f8152085c13d90f7052216f4436460b8d263682148c29104f6098a148c27b0676019414882a68b2b165476e42918676019405482e3042e05ac13d829101cd0d1e60287c681cf00641558fcd0392039a148c3951ea105ae13d80a9052209642da85bd0c16025c03282ab01660a9c03981c90152006410b83470e5205ac096884b0fd1182e13d82910b7a24121b0c3610d521bd22fbcc4710a2370a04bc02d012d0a4613d829104c50ace41b86f10d190a4e350883685230cec03280a905aa0b8c40b8217045e09ec1e2801910f20aac1538fcd039e074c73780eb052220fc415828b150e37b424982950bea17dc30586d9179d0a2e157828a85230a4c1488cb7197231cc5ed8c5f0ac61a3c01c80210db21ddc159818e90f30cec436c06504f60e5241fcc71052a35223c5c78b1809205e13d881704c519d61558fcd039e0a9c33a855f0592070a40bc27b01520cec16a806505560a9c0e7855f1e4a19d23efc3870712373a13dc0a90fbe09ec12a88d08ceb15d4817427b84f61f7c468427b8cea09ec41f88170cea09ec64b883f85260a44658427b844a088c11380a9042e086412986750fbe006430385570bb6240c13d81c901620d1c345884a82d705ac39447e9907e0a4c1488c9084f7) (ReplayFast.packedGroup 6 0x13542b785c70b86161c81145839a3a27322b8c4051b5913560ac84d5089a300226ac1591dee30021e1c3c30116022446443c39342021447b42a18ade0e72128cf4504971c5430442418b1e1a120acc24102b23a046008ec303ea04a4188424182b23004103865d029e3de4761802b024b01bc09241d7840e00ac037812503ad05660ac868b13aa00540ac82af10ae308431d89cb139a0ae46e08d0b04d636a41e88dcd1b6905660ac8c01048215c42e1858b0d0909060ac8c010b8e165c00a8241139624ac4e68651006e1a142c585c30b061914150838304a227444e085f118f21b8c26a415987ae0f1400a89d507a6090460080b502b230ec6948dfd00761552120c3c30482092c1e14651937e272c21f89cc84433c4c1104237846e1e02325c56f158517ce2f9895a8a8319442a0864a82eb04540ba45f38be6257a120c24117fd18ee4e789bf1f2e171c6e0459593be3e221aec35d06be09c431d4425887a109214ecb4f0b290a064e4814a84ff0a0413f829b053a345213cc27914920dd44c24685806e0e522adc37905d910862108a3c81cb006c070c0e101c9129e2ad85571d2110be217868488ef11dc253442f9dce23fc2178aa68c73109c31c46a5994a38242018e1a8b5714242d54319806e3d92150c31905411a1e4158f648d0b23f45528431158119e62438a8682c31bcc0f181608c8728c46a58a2e8c7f3364652817f1bb918e635a8a888bf715b42e18553211d16462fd8f64894300546a08a3087ff0ff425041ef8032164205dc3ff017506fe37f81be81ff07bc07f4555802a1eda26ec4dd0aa918ae38586788bfb1c2c4a545d58c7e3f322cfc0191e310aee00a82ba86c71c1c1b144bb8162167a1fcc4bb092615341fc80170a9e120a2e8c38912e506fe19181be86df0dbc4774037802a00da2d8cdb5191e0ffc6d742af855e207a2c2d0b30bf9157e2e88e3e861f0c3c7c14539982e111c13240e581ca050a299c019015514a601c857f0ee5144e6028f24841337ac68b8c290412375226ccc69080a348a26ac4e909a911262938feb0891114607184508893112427284e7135513563818e890a5113161b2863288df218452a445792862524649891e87eb0bac1bd82d080f301e41fa42439886090c697441b8126025400d4417828a290a077c417028a03ba20bcf2301dd0f0e61082431a150d5e51a832586ea3ffa18cc325063224ca193c98d06ea299a18fc369215d0c1e0ee8f8085a737ec53042cf8206044400d42cd92920dd448f42c3944a0dd44bf42bf821a040400d4133805e04ca157c327064a251a150c92b063626ea14bccd91a52387c70d87591c110a567ff8a1e842b0e2410a40ef94c2250c52f8a4301de26220a2cec502890a462b1823e8263105c1e1411b8236131203ec1cd00fa04c2147cfab07910a2e1b38371132908fe11f875a850332a469682971bc509fe6338299192909f66ba82811bc508b667b82871a2902b61b880ac83ab1fd438e40eb988e38ec69982091c0902ce0878894815b0d9c1b9899c815315dc73f409781563b2a00ec6b112b9005600a88d1012e02a4056801d0ada00543bc827c8153025c00e80ad04aa15b426c4097803a1d3c0564065823a4134805401d803a0054600401d803a395c0328097067e1b2c054401d8152019404b89910342007204bc065067602cc04b8e568167005443380a9015a019400a80970b720064147887517e61bb430980c4812f005404b81d510cd025e05480ad04aa019417285bd002a025c0d38867002a407c22b8e4b06910196075833900ca03ac05486cb1cad019605980eb03ee019400a80ad01522fcc43a814d03a60aac12b814e81d703ac00a88671cae075605482df052903ae054801500ca2fcc43a80b3015a03ac0ea8257055607240568e85002a02a45a1853883ab0054147886681d7095401680ea816702b405982591cae019405680b304ae0aac05881d3039202a400a8875029a02b400a80b304b21e0c433832d002a1d02075cf51054d02ce07580b31cad03ae0328015015203ac5f98875029d03ae059825b002a08741118776816702b405482e500ca095415585d5002a219c1168015059e1e0c05680a905ca019412a82ab0baa219c05882a706ae02cc0e9872300320d94016809709aa0b641bc837f025a03ac5a881d50e320abc42582bf0aa63604337890f113108b613f863882c305841c0401d813a005605686c5002a02b406383d7002a02bc14880ad0b0a0aac2c58a9d0b85005600e81f5045a02b414880a9067a01942e0890b1eca2d44736841b06aa0d4c00a41578476053200ec0ad0d8a02a40568291045a055c00e828b03c63d9420d81d0851701942e08f6517e61faa0abcf85015e0a8200ecfe71f0a02bc11680ad05223bbc054838105a60b8414583430d020cc446182ab0de6007478b85850c8621dc0ab428b815e019448583411eca0c1c20d828b0abe052a0abc15708de144a0abc1570f420c7c62382431a650ab635486a50b6108b60578291003202b4054822d054307c40498195012a1b94155862b003a14ca116c22d1136423c056422d815e0a440568eef055a03047f38cfb015a3bbc054841b00de076437d858b054208b416682510d0d0ab605682911dde3bdc16182ad1cb10b0e7f3823b015a0a4477780a9083601bc04f802b0dfa)) (q (ReplayFast.packedGroup 6 0x25fc21f898a882f0054050898b131a25f448f84ab13110f565108439143d0efe26b8f648093012463780c7076b00dc188c02f0bc508c61188433086a2972118ca2f087e28c20b0c23104be08940248c6f018e0064176879f005e0582024c7330091055e2048f64825f02847f680a10be50126118825f062202fc060832d02ae012417680e1005e0f441da839880930124102812e877b11341df412f805e0f4486b8161077a04bc09a43b5840a153c16882250976006a0b0d0d70836006c2f1806f02c1055e188823102ae0bb406080bf01c200dc118825f040a08945f983d482af1074118825f043a0ed4196833b062e0d94093822f02ad0ed6188823104be00dc102822517e6113406080bf076a038c1eac02f00350ed67c6802f1d7a126a188c37d0622113a169c0a113e6288c50f8937095628820c6c457064e0b4c60a818d12f90c46118831106760cb412f822f07a2028420e821d002a17ac1e283b5006e1a1a1dac015014202d421082090abe0b0c3908a0114c629746198944862308c412f821d083a08bc18b8365065a0cec50a81f90622049e00a812686230f441b2841d02af0f1405a80150586055a093cfff024d0b0e07587cf213218741da803b1c05058e0b1849a853b13ac1fb429180420a42118c2530d0907d636789b50539055e050894514ba397453140a184620284049809503ea042420b40f5897a03d2086c5330d69040605a852105860f5468d40a180320284063810d00560404259410d814207d40ab40a1821a02840a7802b006e178a0a6c25520c104a635081258e2a1b42086c7d3014307d4050810d028e00c433580c2821b028419c81f5029a3c2c00c812903ea3de4188802f024902860508f6f017e132c2a881f50219105e00c85b687ab30b43ae8df482a317d465a4145882e11240a28a2e824f27fc52f81b7143e29742d28a5e80f3130403c40a1898600bc093857707aa0282093c12702b2130c0fa812702a208ec7428264898707d44bd8127821e049a1e7c56b079d108671d8c471a6609ac70243f794aa137c517438fa04e3bf413b86a70985090620684031c25081e6bc8e3d04de3662093c127067207d40a687cd1cfe152c1fb8684824f0ce40fa814d024e3dbc78585d304820e3c0fa814d040e16dc037832087e3216c1f8842114b917b601b88028bd717b449c44ef91a6239c2f588be828b05142778a608bdb28cc4fa8c15145d17ae60a88e28bb327443a689ca8b531b3403e457f9ffe290a27ac03b07690f6e27a83da82930524015814702120262294cc29049e37aa230c461192d12166f5857f1a8911de6f78de7091a334a230cc8318fa32ac31b8ca086c300c434c423984720d82213c5eb10b10ee621383b8850f1c542d4426f850e09ba1b1c52706c50fd628183f4887704bc23b42a383e20a8a1b0c61d0a510d763f28360842f0b2c1ae41cf911229920d6c367132d061615587c7039e3c920b1c1ad02c605a4242407d80fa300419c83d517e2053a03ecc010c1201f410b87150032421c21d407d8c52027423082170c1219bc35e857300622fc424b86070e4a17b42ec801506b201f4393818505ae197a0c2cd9f191a36b46db81851b6501f604e8019065a01f46e5466f9792085a314c2170c4f044c5f8428b85161b6a2cfc823146114fe4c5853d8572231a26fc4df131112e604388dc88c3085c84386090032115438a843a842f300410b8461096b15d412980510d1d118630484b50e2a085c196908707ca006417685730c0e1c9429e8461073a189c31484b9038a073433786d30a7d12d610b83e50ae61c9425a82530b3d12d62b986070bb21c9422a8015083212d2321d0a7013a2a3416844d786e6052a153c037054d106620c864289ab238c15c8a5c842f135484380190c120bbc2ba8edd042e135c38a85a90739135e17785750e4a0f9426b845506b21b962d1878289af09542cf443b8ae63d7426b44198832352c21d88e48833238c21e8a5c861f106478b82a884533f8411486f7061d08de5d88ac3046d1b8e62e8cb3091a32aa313c00f0062189a369c3d1094918e625184a50dd627ba29ec7151dba16a2257ccdf1c7212347164185830a12ba21bc7152199107e21a841f086e2422212c0270a790436190814d020204342124043808624442a58bfa80af0ce408b40038006015a217c21d09550a3e088828e88470e5422943b9877218e421c877e828705240a38142808724442cf804305490d662178359084506a60e781c903511b2e20c82a8884b02ac7bc4423884a241c21190f286c70d8c381870d15fd1b1637689c68d7b1bac4dc46b58336064c0a144d79dba1b4a23ec69f08f91186230904a86e717841ad84d706250986130815885a70dcc16946b191c6021c4c4437386e60dc44db450f8bf2193a03bcedd0da101ce0398076882b0dc428742c3882a0b0a354c31b14e5194648f863b863625f22e1c5c31285143e1b9892881eb03d428745c3863627fa144c289126d076e0f381da8b1f096c0ac4085810a127a03ec1d300f9149617480e10e5111c635e852487eb11c45ee40a387ea0bba04cc0a30131161e173908305dd0abe2b7839a83ef15cc0d941598b0e1a2c00a858713aa2ec426a8159139e0abc740814f0cba07dc2e989bb063a19140d942af8b0e27545d8801509aa0abc31d458782b2) (ReplayFast.packedGroup 6 0x38bc2498f8d1d1a0f141e88c451c0600ec00380630e3601a41f08d7908fe0ebc6a7849d09022f7c14f80e280c731147018029041603c42d0907a800f03e42b48e03007640a46e08e2f0f6200a45db81fb1c220e24003871b019e034c24084831b32127433682d1076619ec1a9854510c637aa003c03b000e018c1f0806710160ebc1d8813d02761964752872a806b03e4708843f091a0f8c31780d5005207ec1c48843042a1d8c2bc87e30e36119401a849d0756380c1e883c0858338442008e3481f3384420080f91c6904fe0698631058103e670883fd1c3a311407c8499150e34c207cce1119c203e42bb8d3081f310146578d311cfe0f44701802f0f8639fc1e2839d090e38bc01d80210712035471e80f90f621f8c1db83e307ba1c6c2a383b081f30354010873b108a03e4445813f1bd60b7c6e040d981b60364851443f8ace18bc24683b70fda1f8c3b688450a1e210a097c12f01423fca0a5c4db02950cfe2de833e86e71ba41b941d78142075a219c715086510c6272843085471494177428f82120a3a102c205054508de1178236882b07c433b406d817e01b2032c32300c90cfe19f868a86e71bcc1b942cd882a0b320aec92b0142233a085c4ed0e1a057434a810b0c4218b2083c1f909f6041a219c69f0b3110c60f389c2884f15cc39244218c0a1c7a20bc0150b3d0fde387870515910b761eb83a6853b07440ac421f810e0da446a41d9824e0fdc14e8eda82af02740c8819902060b7417280190056230410f81d902ad087e2ac821f0b4e1752190cf6308dd04061a38c0506420402204c02f22010f5600d826483ab07546dd8571191904de09b8072877f11a427d9026874f095c16442478ad6008c1238eba831b159412483cb007606321adc7391d610c9e32e82aa861f0f5c22342f5802a189451042d38d6a1b5a03bc0190e2616cc2dc8076859315bc26742c78a3a146c55942c38d9e08c434e869b0fb9036606c813484633c443674217897228a2103c58705ce0b241ad886e839709940ac414b82ba3ab204dc25313a901462ba80191e3a00b430480510812176c03786a106f6052c4d4809a8297089411382170ab90146016857512d6429c02886ca824f049c48f80a10a7d049e4c5853d0396081c118814b027200dc1ca821d0446049a103c20712fe08c42de852284630b0c4c5420793160b0c1038317027200dc1188651131a0a063318fbe840f14fc0a5898902c2263c381898b087e438440c87ad10221e540f38037046211ac4c6839506ca0cec10e822312fa047417a8fd11331039e31880d301cd05860b0853e8397052c103416182962624140897f0842052c4c4898b0e1a43844088795056e25e4118898d0e26052c4c4898b0e1a00dc44380af072a088c113897d0c7604743298999077e072c07685b902c21a32140c14b131600dc10382b712f20a041ca821d0446105a140c98b056e25e409c85bd0502191c3284281829626240f3898b0e1a14c415b89790b7a1c4c4088795006e221c057888312fa04743298280829714fc4c5814b05870adc4bc414b8296261c08f8139006e42b41ca822312fe08744be86510cb640643cb87f72072260a0a5c2c3058e263416988c70e2e0f14330803702961a144888059204639b444842d38572262a163c231058725fc4c582b9215a231a118c98b0b4a262c383803705720adc4638979072a0874111885d12f908263ec8158840f26244c08439131507be0f3852d028107ae0f681e512b1078e05084671401070e01b82a8835f13ec23485110a761bc469c418d804614520b8ca8b11e210c4541410d9a4e0432098c3391801049e48f898912fa30544c6411588aa114c020c6090e2a421c1f280411d5e14ec0e481ee8083182438a888f0bb6175c77c807d06760cc4020410d8bb22702082c5950b0502ae1038e3a80370cec00d405b834a224402d40978dd62402024c0310891006e219801b018e012400c801b0156040c088809681df29142d28a46815703bc02482d70036028405581550c12078c60281c30b2102ae0778049210e0f940828019022a02ac0f740ef80920b8400d8c05064203bc080c1f1035e040c088810c81df0124171825f043a006c1708015180a107416b832d045e0c5c0508127089a040407781c3078a02d41e882c30d2e0822077c18d01dd0406170810105c60b8400a832d04be087418b813082af00dc3654131889a107405080b507a20634104412780920b8c12f821d00360b8400a841d065a0c5c44a80190142041408a80ab018607e4093818d0203126436b40cb802a0fc200dc4330035027e11883d5142d006e00d80490032027c0f880ca813f0124015809f0c12078c2f1409f820201240f5801b05c6006401580a10476032c21381f1058e027c3cf806f02ae0e341ec8f6502620c3a0abccfb04be08741968043074e0b4a080c049003600640fc80cb805608ec06586930cd5006e2198101009202fc060817105c60b5c19680190056028412f81eb00da156400d841b07920554227838d1eca17bc187410180920b5c22b81eb020218240f18f2502ad040602482e305ae115c21981eb089a02fc0608171003200ac05080b504be1564488806d0036106c67d8155090e315c08080eb04120fb419385a5040d115e1708048889315bc1cc4049809210ce12b86848843)))) (q (q (ReplayFast.packedGroup 6 0x3c405381eb03e202bc2508019002a28c449c8a2f0d0a27d4386821d044a0c6c50a83f1082a1e1c51540a7882e035407884a1015e02e400a90ad006e24e434289f5044a089c18d8ef703e20ef45138a170e2e40842e48da908a20e840538a2a81e31284073c2230d09035620b80b901aa42b47b183f701b3128400a8a31127228cc50b86850b4a0874111885d13e9035620b80b9094200dc4c980cf802a00dc518893913ea28bc519842f072902f6221842911e902e6050841681571c4c330801b0d11026e087816481330bb400482e8811b0fac3b14071802a1ccc46c40698786085c0934067805e0262016c02d06520c744a6402d8d5225a2000c0010c6a045a012c38b01aa3d3a004c6bf00e2026c04686b90ace009401680090c62019c034802101b20b7c16a857707322a1c078848701ce193c42281531e4e0db405586b90ace2a1c243864f108e20a41e2861d02f2150c067408d804a01c400480d90aee03c404683451af502365438487004a15dc0788009013618c4038806700d2008406980d91e4e1e340a98743108a03ec0bb8e3b0ac6193c1bb8d7b027e313c709402580ce002404d808d0ace2a1c2438069004201c435c80e70c62193c42281531e4e0db44248e9f108e20a4012857700660e641e28caf0c3a05e42a18918811b15dc0198399078a026c038806700d2008406c80b9108202f46588e3102fe2a1439f873d0e6e1cbc00a80b7049e02340028920817b036471d40b9950e121c04d807100ce01a4010800901b20b7c09e8e370d76039c2b18e3a8137019c0348021017200cc2bb8399078a275412982591aa638f404d85610c3a32cc05b823e813715dc0788d7d150e121c0198399078a02e403480670012034c10080d905be0b5471e81fb1c0e0f4409d80bd0472026c6a941fb8afa00ec1c3802102fa22340bc8cb3016a209c417871b0e8601744b740b981b238fa038c2df1bde036416f8ded0d7e15dc019839900e201a416f80b907a237ac0be8dd481730b7c6ee86bf00e201a406c82df081602e44ea801b08be23fa038c2df01b237b435f81fb150e121c038817701b20b7c16a8c970f1e02ac16f80691bba357c05e809b047235120fdc07102ee0b7c64b878f1abe15dc019839907a20f142b380090c62019c03480d905be0b540fd8865108e20a46f58dd50a5242520fdc5cf04ce15dc019839907a22a1c24383c504fa02ac2b38631040208547bd4071888e159c004806700d20084038867901cd01c603885cf04de1afc1ec85670d6e0024318806700d20084069820105be2a1c243875301f60bc439d81fb090a1d7c1c58de91082379a13ec38707161f7c6eb80351ba509be187807100ce01a4010800901a60b7c019857707322a1c1e8848701f61cec13783871ba909be2e785670c6208043af82159baa15f46f5407180ce01a4010800901a619e407d873b02a63c9c1a182df1abe085464b406981b2311c16f8c290012036403382df05c609f462480690d72159c5438841090e1b5c50981b104de00944d58bcb17ae10044158bd280d3312435c8567001218c413e8577150e2104078848704de193c00a8c1110923a7c7348c0b00e201a213ec00900ce3124620848d0cca222c1378bd5108a303c0a980f100de3c9c2a68580804b00940bf80e6842b205c07840098d7e0b5406c8d9b05aa306c2bb8033073208541e8827d0f860b541608d991b2615dc16a8d9d0d72159c033838b0c5e19946c38009190615f475580f11aa909f616a82df04fa3612160c2d505be361213ec21505aa366413e80330aee0e641e88c1b001315dc0198399078a0b546ce80d91b36361c004857d190603c46aa80150c3a05e42e78835123109f616a8d9705aa36742b182df01b21b5c03382e30d76060c4d581b1005a15dc1cc83d101e20f146cd8c1b1b0e35542be80150c3a42a441a8178842b0b546cc82d5042a365c16a8d9d05be036410a8d9b1b0a1ae46c882df01b21b5c30d84071591085616a80d91b360b546c882d51b3a159c03382df1b0a366435c80330aee2a1c3e1861b090e364c3cc86651092320c74f80f11aaa005484e41fb84a6396a0c0c0bd11c904f609e818302fe32d209ecc9b030237ca055c0ab1bd504ee7108d711b22387c1378ddc81f312bc247848b1c65019e171806719c6036625a86c280cf04f417180f919ca019c16a8c5302760364628413d85c62fac09e82e319ca019c09d8cc301b320ac06c413d827a036407c82e319ca019c00a82d5001207ec66480b9018e23620fdc6b90ace017c2238cc507ae0e1c666857d1d5620ac660413d85c6339416a86311995036607c82e319ca019c35c801501b218c409e85cd19ca159c0fd8a87090e193c06788491d3e18042028c5b0c3a0c3c65741fb8ace317433e883b0e72413c5f5413d85c6335209dc67904dd045e00f84f681f30b8c672806705aa15dc543848701e2332c1378cc281e30ac400d8eec81b30b8c16a8cca819f159c2c2864e80d31dc400d89d480cf0b8c16f8cd280c709f4696403587f2124c1ce800d001e129a003ce11080a32bc70883fd000e3872014c06f1d79001e160802f01f238f40038ce10932138c0d183c507a203646228e03022e00ec09c80a1205605246e0400781f20b0400a8e3d03f638441c4802910861d8c3b587690f621d0c39a8825006a) (q (ReplayFast.packedGroup 6 0xc5c068811d0036234a030c0f303ba00dc00a88e313fe0cec0308a5e8107238c050894281030ce400a801b117d01861ca821d00c9017e0ae89cb102626ea029c177062e00541968331110a05744e58685015a0da4079805305fe0d944de807f0a25014e386886b01a1013e653861d1951012e1e88e7e804f020413d400f804e2c94027802f1d0a003c243804a801f013c742802f001e012e1cb8a8707a2147c5db8b0d16b6012c5c3400f801e2efc041849300c22eec5d9805317262c34027805f170e15f40078bbb0a3e33fc1e587b1104e05e2041c04f1d0a2c345db804f177e146c28e8ba70c5e118c1f987ed170e1db41e8809101522d6a030c04f1d0a2eda029c4011001012e47d8090804f013c0138165022e01845df84470096014c0418b291692028c1c9880881072efc08b816502fe018422380270096014c0418bb302ca045c0078bbf0a3a146435b840d01462024403876d1072048442f8b530b3606ac219817a81072d5c5cb8b3b014604ec0904053892e2252025c4930119009e0bf8165022e01845df80271722118c3f687e70eda20140518b9709c6111c59d812116ad009e0bf8165022e01845df851d0a32017c04180270096014c09f8ab5081a2ecc28e85190a0206b209fc447174e129425181b3039a1bc426384e31689014e02f815300a5012e28e8ea700962ebc09f8b0882a73fc437581ae80a7003c21981170a3e14745508ad70bf228e2013c51b0a3a009c1638aeb0bea292a013c05f0a3e146c02980270c7a2582013cba7088e18bc23187ed0eda129425181c70dd619a429d84e303662ca459b8027042621ec0a98b35045e437459541b388c61fb43b6812116b5020e22387b90f6a1db4730880708c6028c0418bab0242138c5a04053a002111c28d8519152e29dc1228af50c7a25b40298b8703661ee43da876d1cc221ec2318b5883670c8c0dc81c10dbe14740a9885d201640f47ea41ad95de17c457641ab956211a455b417b82f62aba0bfc117080a01c20bdc51b0a3a146455a8469157105960308bbf090e059444a87da82cb121c08b8061177e05ec046c51f02ca138c01a8b5b168a2e4c046812082f7121c0258ba682a7147c28e834a827f40f45c2413d892e0e6a030c00f00c22eea08bc00f177501861e883d700c1028e206894e80c32e1c0308bb681072d5c5af803516b101860be8b0c801f013c2b9800f12ce0f5c1e883c5170e147c28e8061075a0ebc01d8b1280c315cc3d987c112621c945b3400f977e045c041831500c203b477c88ed088e003c09e8b61211e18243b383e50bae074445380a2827b04f400a8842827b1da441287630f7a3dac2438573111e182439286ad0a8219c43b38b9912622daa030c06103ee2c62030c5730a3e146c22381b3169a2cec594908f0bf601842b587250b9608bc59783ef050610943e2408383ee2d1408b83151ed6121c22385730a361464041813d02f604fc5ab815316bd05ee28d8519160e2c440a9c40309f104fe0488b930ec61ef41f48403176504f65908b1d160202443b187bd12621c9458f4083822e0c5422388ed118a2c942b98bbf0a36020c5d383b7027a1fb43df8b56827b146c1db87ed0fce1d143b687c1150a02444988b550bfe2d4a041c083161104ee3b6880882631c5c30741178e66182483e8015013a146c28c8320800b1b9c1eb8221078a0f4c0388117000a309460f840b1799045e6848c650816343a002c00509ea36aa002c0230ad206ac108800500761dac6d3835b1911043e03781c281cf02840984095812a005452282b71389035620a8eca812b006406a80c70032025405080e70cfe035408b801b021e08741118015006e291449e8a43027627e47b2846b0956109c3d58a47072220542de85e91435043e00d80af054a1e3c08740e79dee035605080e7027a045c04a801b027e02bc05080150d0a2914093893d03be0874111846b01aa27e43d3811d0f2a194c811413d822e10740a980a101cf039c09e413f883a0284856801b02a6039c09f41538db215fa09fc7d9005904f600a813b93f20c6c49e4095815e02840f8813b1d96006c04a8d690446089420a841b1f560f240708a8705d504ee0578167027608941bc84bb01c904ee1bc80af054a0e54309861502ce006c37a8674822f1a141b280af043a088c11281170276024c765413b83e20b3c00d82a281cb07c4167859d01ca026208bc365014209e408b86a102760dc452289f9127a25ac2138837024a291c2558a428277005409341178f760dc40d6410f815e0e5433a82a4810b1c9c042858c81f303e42578ce50912337207dc091004622ea06ac9f901aa06dc523404783220b3c0cc804681df386c7078e3707fe34ba06ac0ef143502b648b89ca815702b405540cf814205ec60040b983ca1e72055c31f024d029e78b8f6480e302e400a80cf01f600dc250810f0502005405c893913ea047408780370942029c20b8a3101aa049c05a80af072a0774038821d063611ac3d387ab0f2a205432990191456408c51785e9142e16f40558dc906ad043e00a80b9019f24e401b84a11466105c5188395043a088c4fa80cf007e42b450b40fb86761282078c71f01b30af404c40d581aa128400d841681ab0d9400a8417014e02d41458a31024e01c43878375146a1a8441b80cf215a0362053c4170172) (ReplayFast.packedGroup 6 0x19141ec815904c6164c17c8033069e1adc35c8dbf1b420b6401481a7069a0e0200fcc8f1b82308400f80b50e660f446e1888d1b5101ce03982ee81df03bc742837d07ae114a077c3d7089d029e19d805880230f5c2b7839900220f9421380a708a503ae1b1853081cb1ccc02084548183006c02c404184a20104060868b04a2182438a8093015b14ec21380ac818315b412587250182092c7a2809301a316f402c40c18a7602b60e481c2812716a4304402f805e000c2b7815f0b7e024c224858b00620aac00a81a9024e2eb431f88d70f522392049c56f0b7e162c0af8422805f000c2b780c707ae171c2df858b061e024a001c56f1c8a034400189d5029a43f2001c0030e6600bc0688e85047619ac0fc90fd00de3f9c3608c4f0ade03047ae84970236032c72c81d90159030600180d11fce03940ac80c111860cc432540e58006034487e806f0d8215bc00d82ef05d63d9435180a681a33a1463780028183024c02c40ad848603ba001c0592092152460b9049018202b42de807d015a3a147108099182e121c2da822f07a60f14017856f1bba37f470f8c3b19b200ec35c802100063204694829907ce38643e188930c82412c14b85df1e662d8a001cc3b19b200841178009069202740bb8002818315bc7228e8506b23f9404e40ad80b21d8404e81a70ade0de40ce81a1054e095412b82eb1c8a00bc24d872d0612412a047c6b71bbd020600a8621030101ce047838080db0dec149405998021a1418c829f014200dc0ac805906823f84115830500da07e40398a15040a0c42036cc010142056402c80090d0a0d0418280d1062e0c6414f8733002a16844e683a5083a01b408685ad110901b600a8c01014203440ac80590012168418b8733139a0e9420e87c906ca00dc1a08fe106321a1405a8019008a049c029809506d21ebc4de827102e901660688c0102b20c5c3428319053e1ccc00c801500b2285476580c703f2049c20e808113aa01c4275806d01821c4c4e486d106ca168405640c198020164063806d07a227540688733016a168408280ea80db01641d18c0080b330040ac8685063200dc0728b510aa615342ab90dd01fe04d4060802f009604cc03683111c8a435c02c816281ff300401b80fe81cb300401b80e501ff31bc18840e5980202840ac80370d0a00245f98319053e0064060802f00da0c440b381fd0ab20c1430684710ab5034660083190d0a006401b80d1053a17840728b51055a0b22072cc0102b21a1416e80c681a330043258684815702ac0b782690aba09d47cf40bf9c461ae471240b99282117449f40a9823e33aa051c4271ec9024e00d825a81233a14345403991ce234c01c88e280c30c0c185825a801f003c60e405f801e2f9202dc3d704c9014638982c2808b0114030837f12261b1402d821900a2394c049405b80b60184022837f0d8a1af47df891300be006417782e71182040c0888f4b05560aa43ff8227044a081c2a7807d07bd01167b1805f08aa00dc048806106fe016c00c80a305de01140d181090e261b247e3801500e21c9c0ea404585de0b9c46081110d6a08cc15582a9008a088c10340a38a1a2a1a049c72505510246282850a80b70dfc048809300b606c40d480710146070c5bf860281473d8c02f84548127024402d81b10a1a024c02f807d1ed5024602d837f01320184196805f014602444b240a3805e3d44746864280b7189c0308019014602a425f801900c2189c051805b015301dc2dc85b30d02069434140a38c4e0dfc36b81930336018400c82e320a6097c2ac80a3028e03fa051c62706fe1b5c829806105c6097c10e805f1ec6005420c84cd01da0c5c00c825d118213bc1698119057229743e8894481270cec0304091884e0f9432140619802017e02f837f0e661b5a02fcc6f00be069c0498019017e067c0cb80e5008a1a1202fc06100be0694080408d86760aca02fc05f1d9501861bf834680bf0dfc7294039917e195c191811d0e12079c03088e9011a017c3a4879510aa024405c81410e3e0bec315857b047a049c01c80210c62123c2b181830c9e397442683cd031d017e408805f05890246191811d0e921e540a080ed06fe03c2046c323023a3c8c7a381ef06ca2044076808c80c3195c19181e7046a324c46e81270226018447084d31e463d1c1b28811011b1e5407840618646324c09381e70cae08d446e81690a0602342638bed00c2116c46f826d1e8d023600786570646047438481e70d221aac46a836b1cba31547808413216a080c3d387a3079a1d2440e81410c320a42030cc93024e140c0b484c717da116c46f85fd202a1aec30f87f880bf149c20c405380be014c1968c0080a7018407981dd0272017c0bb8317002a0cb4198808101a2139c29581bb101e3b840c48053110a0adc1f6405380c20c5c02f832d010203440dd81dd09ce03cc24381390a56203c770818906ca1a1417f8319084e05dc36b809902aa014a040c015011a272a029c4cd00be0cb4030813906620c6400480f303ba05dc18b80d10a5606ec4078ee1030e01fc6028c4d0d2e09dc02985c10b41018602f801500c2028400a8945006e0adc4c9815c80c30cbc45f405f862e0054030805f0102300400a80a1056e2512040c015062e018402f8081011b0adc52e4081802a034408e82b7140101860408061002a))) (q (q (ReplayFast.packedGroup 6 0x18e031822d05320a1203fc0370062175406e818480ef0024008407382e202f4553842b11fd003600c800d17e6179a028c01f00b2014419d878280a3007c028805906720cb4004805300de131400f80150832076a037c0150102234a029c015203a2512028c01509a9007e02c801b006e01644c9805100b2007c2de801b0d15007e02c80370146264c00f805300de005402280a1051201cc14a836500ed01be00f81f9008a00dc048405380b2006c1e280af00a6305c208405181420054028405380b200dc4c980a1002a1a2c028c7270021007e02c801b006e016400f801500a2264c0de801080a3007c00a80a11292014c03f8051128e195c4a280371eca099c02c8395044a08740578993016a0064393806f082a31bc49f841d20321e5c3c8881510a6111449b90ad128607b4075406f9292049c16681df0b8a1e9c3d587a30f2a1d5c3cd901905f63e4c49f81bb126a062c74184f309c2020c49e83bf1281014e057803700b2264c050801501863b2c063872703f2049c20e83251285007e01b8f65014200540298949003e250c044806f04e224d40578ecb012902260508059002a014c00f89431292022449a833b011a025601b8f6504ce005409380730c45022602c8089003e005405080531292006c04a808d811a31ba04ac059003200dc1ca82271eca09cc00d80510142005404a893f0cb6048c4a181ed128a089410e812700e613b429788110f2a05d417e892f057a095410c872902d61d942398096812b0054050894300b200dc7b28267072a0894057801908da035409380730c460c9449a831702ea1ca449740898142016400a8053003e250c0f689451292014401b8395044a08747b280af0146006404a84e500e204bc1dd880f107a12c449a82710112028400a894900e204bc4a184e5128a07b41dd880f107a12c449a843901aa0b3428b84411eda37cc4a0869106aa20ac7bf4089814200544a48071025e250c272894503da0eec407883d096224d440887950fe624fc05c81230cb61fc40b986ab05fa116c15e838f06be0de428b401f802a0164029801f014242b449b8037072a089c11280a300e204bc07b83bd1d4e06d200fc0a12042041c09382cd003d014e01b8053011240840fc809186222852044c05900360164044821b011b0234345408981121a2c02c808d8b7a113a044c05303e201cc02c8037072a089400c80c717e605d41a44073806e107418880c680a70164029833b00e62a1c13240738b7a0aba029c09500a2047402c80371326028c050801500a601cc09380f3011242b414480d8811300540a2812701e6016428b8ce90a4203342de871119ce3c1430e81e280e701640578c6f1d96006c0484053812a02241e280af21d200541e2809f016a049c0298a87006e01ca044c1f9078a3e3450a405180b200dc4c98015011a028402885c303f2285418b90ad0a71014601b8059132600540448a03011a0e0c0508933062e3d9413380a30032027409380a70e2601dc1bd805113e213347a189f9085a3d1c1a889fc814f005404e8127006e01644c98089140602341c180a112660c5c50081e51eca099c1ca82250032281427680a701da042c1b789fd13e205cc1388273019205d413280950b721f7421880c50596025c408845b0fde1242053c015006e01644c98a05013a023418b80af014e071403980c9802a00dc02c8993140a02740938089140602341c1831714023d941338395044e0894051801904aa03244f883811c9e188a064c21904e209cc1ae87290aba05ac1a9809708f211ec23989fb13fa1ff404a40a7802a0274093803700b2264c04683171eca099c0578a15019227c43c7892e813b149c01b8059132600540468383014224cc18b81e514020e5411382251eca02bc00c804503e203547658a05026e0a3c20d807101c2038c22085f109d20bac4fe84c904320e3c19583f513e2069c07a408d802a00dc02c899314020224501870f014224cc7b2826701460064053808d008a058438981e500ee0d941bd8051070a27c426687a301be1e6c0798f7113f210b44fe408d802a00dc02c8993140a02bc0448a03014224cc0f28a01011a16e42de89f3013a3c0c3d588150bd227fc0fc8730811b005401b80591326022450180a70d15022600a803700b2264c05089330652022203bc0770119036619d8cce813b0e0c044c05900360042043c0370556016400c80451182012c37f825f0b2e0364210408185722802025c015039d00ce38085f107b500962c485be8043021c0448126803f02844a28939066e24ea008cc21003e3704001801f1b8200446e180ef0041004600f8dc100e23b4c00885b0804336d40638080803f007c2cb84470395007e2cb801f03960f440128dc30b2e36a40be8021191d007e2cb801f1b6a00940408dc280532a1c0e540258b2e00943eb8db5002a0bd400f80410831009601280e5088d00962cb81ca804337042b085e50c8a39fc0258e45003e36a4243815705620e1c01d8ccf1ab200840ff84090ee202746d7805d02ee00947a78dbd01a6124c6c18dbf1226371416c84010d6e368433983671469007e61083c5016a37040ac822f00521ccc00f8dc30c3a19140258da9081e20c43c282ba8053056413280290e66370a014cdb5002a00a47da83f0805337146e08db50c4a00545328873191e) (ReplayFast.packedGroup 6 0xdcc0ad809880bb12b4285405b8bba13f4052403990ba01ba000c01500021c9a00fc05700e1001e05980830082180c1eb83d1000e30d46b68bd4800f001c0418139003e32746588ca1080232b424c8a870072136200fc0070482007c71b8e0509322a1c01c8d32803f10147078df909322a1c26c829b0319006e000805b012205dc060805706ca0dd41b480c3017a01b4350801b024a007a02dc2b9008d015e023812701e613c418b81e880a71c4c36780cd0111013e19a82808057015c01540138002014a005c013001501161b280aa807b022c06f40398492025a002c5ed00b1000602c83390002016400282650136053a000c059006e0c9c11282270cba0aa401e8005045e005409c83c50082053c740826502120b9407080dd06ba017403d80451336025401c804700fe00043e7404580b208bc00a8c971852182c0408000800b197402c8037055609540028059006e0aac113804f014d001602c81c3029e075c2f6805b0146010402c85bb002a00145d680d4808701cc075803a8083010401540398cce323a015c609008a00e40158063062a03941da807101261a9201cc059005602443ec402b8c12011401583b9011e17dc1da8071002a00ec652804716f20202015c0910d1601142f285970772023c1da8071002a010c652812701ae00840f084eb049a02e2006c3b500721bb40ca81a70056067468f800d019d00e61da81a71dca014200fc01f0071018e00f80628033006405040eb803e107a037c01f00dd020600f80808097007c0254093803e024a055c0190155021600f808481cf00640fa4069803e01a2071c01f1179019e00f806680e7007c03940e1803e055a06fc01f043d037600c82be81b7006437c4055803e015206cc01902e9035e00f86b081ab007c37740cf803e1dc2066c0191149032600f8782818f007c44c40c5803e2372061c01f11d1030600f88be817f007c47340bd803e235205cc01f11b502d600f88e0815f007c46f40a9803e114a052c01f08a9027e00f88d8813b30a46f582491a2d023e00f8458811b0d84177407d89264122031c41d0c120d6402bc04108963daa027c33d007b053c018868b0faa0a8201dc01f1139006e1968058800f001c71d4017807600f4046807d00b2005c00d83d4802f00ec01e807d011a377400b90c50d1a1b9200dcfd90dad005e02c86d7093200c400d8057002e254c0274057808a015a027c2e300c6011c06e80db1e4a040c093804f043e01c2046c09f00fb1ccc048820900f9021e043803b21560274046808f1bc902760468de2810f021c5e48e1e810f00ec01e80651792021c052809d07a6374435c8e00813b02746f040a59c4e0f4c6ff409d8d7238a2043c39f20a60f6201ec059009200f4223825e80c70244031808704fd023614680be807b016401e809104ae005404e403d8062029422380590152099201dc08d007a00ec1708e21112a121c24c84971c36386431780af016a134470f8649109e1db41728e211c3e159c6948015041d02d67108e190c5e329400a82e507f634a2057c671015d00ee170808d00760b940e5403b85ca34a400a8c3b07a637f401d83c51c420f3c001c003175902be2d180a98ade227a053c56f0b7d0296224868a81430cac36a403d811a0b9401e82e104c100f62cb856f05ca0b8416d80031a9a004461d8e211b2234a41238c6b05e61d8c85f878901ae00f470c8dfd07a604f204fd0530dad003e357800e813b0e940234005914608dc0024097879603ea014c0ef0051009627f80250a6d024602885730182045439281c30c121c547d840258ade0f4c012408780563f0a016c02d0142226203fc00700cb187400a80478086298c0328059065a011c04b8944808f0ccc02c404380ca010c0238a5c80cb0164048833b008629740438f63024e027c0ef871501220c5c500805914c602743508339128a04741438a4501e60c1c0328747043a1b443c8807f01e102760218a5d010e3d8c34b809c813f0d9404ec0911402016419d83390012298c3198944810f0244500805906760ce40048a63128a131400f804314ba027c0f9805901220ce44a2833b14c6002405283171402029c04e8203043a021a053cf1f00561dea052c09101ce25140f28a650086297404f8509148a0c5c5008059067600245318657037e16bc31980ed10a60d943c880f0813f280404880e7128a01641f6833b001218cc53140919402010c52e8091128a007c008831d14c603f405184528123280418d80108087016405380a9006e228404f80a10146033c4728a211402406c408880d0fe61fec057812b014a19844928043064e1f2c22d822514ca02440938833096e284452b827104e610ec23a87290fba0992057ca21149e21c451e409f813e016405380a9006e251418d82811401029e05380a9862e027a053ca6300b2027c194831d128a280432e85ec81470cfc02c409f8a4e0144008409d8d2e2844022836b14c9025e194801080d7052c37080a8808f198c19890228057068c0cc802b0a761bb402381910ab200645f982ce8057030422a802a808f00ac060815700b23a1412f402b82260064015806b008e025a035c06b021d00ae0158396812f000c1ec409590360042029c01f00a5024619c8f9c8017002c114408d845e0162044c7130461020e050814881030084473808b1199)) (q (ReplayFast.packedGroup 5 0x5c00d800d0131006e0018091004238ec00f85650122008400a8339045e005c0128023004e02dc135801b1b36381470980d30176174470f804d07a200ea011c015045e008c10687630fc6024401a8e3f1c6201741db4027812232c200fc091004200541178023041a1dac3a18017004a009c6cd8e3f1c6e034c00f40278122008465840258122338c010c0150416000c12f821d065a0cec023870f00ca004c01c80c8803f123c81f401780b2005c01b8bf3019d005e001820b04ca0cec00b825f05fe087418b8015057a0324028806f05ee195c003879100961e8c42985af018e16ac2e28126802f000c10590c880070094065801f01a2005c2b787e1003e0f5c00b800900820f1470f8c3b1a5235340018774802f0094065801f07ae008400f83d7010e005c0254025803e016400985bd01920ca403b801f07ae01642de80c9002a011c003804b0e020f4c0098041078a165c15c80b90c22009c0578639004a01f401a8603013d009e0f283290dba195473e83a9056a017c2aa86b31a65007e02c801f088e004c19d832d019200bc262806e803f111c2c780ef003d00861a48012803f010c02483a7029e0d24001801a803b011c03780c9007e004a00dc0150181001e010871500ae0074014801f000e0b84368869d004e13f401582d7005a3d8c0aa8055002a01c40938277003600f4230401b9ec6015c00e8029003e001c17084fd099a00b40388055002a01b464b400780520ce400e8029003e006c27e8053000e00547b1800905c200b414589c101de0272029c07500f2050a013c021004d00b6010837b025100ae24a869b0da1007e038802901223d8c38a801b00ae007429a84fd005a007c04c812901d2193401584770dc6005401e812680571e7c03383010625007e1b28015003e004a014c01b00ae00a2013c01d0036016c8628026803b007401586d6805b015c063401d803a00ae38a80ac803b00ac00e80570e2a0b8400d83d10a76071c4da86cf095211f407c80c6803b007402b801b150e03bc130401d80ae1c547b1806300563cbc0298011076a00b424f83c7003a1c9c04284f102a1018e111805880af141c38a8021003600ac07783d1071a039c06d822700b100ae054801a8043006c02080a8803700ac21b8f63076a22a428384cd02da018c092836506f601640388015024e006c6528069004202d406080bd00ae03cc4108f3f017e1d543a881310fe61fec03580ae8037011c21a843d00760314060801b10421f6405f406d824e01a401080b50172030405e8d0101e621a479f406380b222a436386a10d3a10dc7b185070e2a2a1c046832d00c63ec40e1406384ee) (ReplayFast.packedGroup 3 0x2c8015008e000418b809106760024196870f0192014403780070096000c2cb800d0032185c00740038002002404880150006011a000c013002200dc0008017000a04b47df800b03a602c4186872900c1004e0088037009e01bc18d80128007000c84c4019800634d2006cd3300070164001800c802f088c000400d84160994105800304be003401882e101da087400a832d06720cec18b80470026032400e806f00a2089c112900b0cae00ec00387930f22012c41e88530b5e031c24b8113093203641c6801901c6049c03884bb008a00cc26e8a0c801b00340488c47001a01940018c44801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27177 : (runProg 6 (evenMask 217) (s27177,get4 s27177 0) p27177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h68 h86 h87 h88 h90 h96 h98 h102 h103 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5349 u86 86) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R Z6761 u68 68),Z1932,Z1932⟩,⟨Z2778,(R Z7781 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z251,(R Z4038 u120 120),Z251,Z251⟩,⟨Z1081,(R Z5705 u120 120),Z1081,Z1081⟩,⟨(R Z2133 u97 97),Z6944,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3106⟩,⟨⟨(R u90 Z488 90),(R Z4876 u103 103),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1370,(R Z5955 u68 68),Z1370,Z1370⟩,⟨Z2380,Z7219,Z2380,Z2380⟩,(R u63 Z3266 63)⟩,⟨⟨Z689,(R (R Z5079 u86 86) u102 102),Z689,Z689⟩,⟨(R (R Z1550 u86 86) u96 96),Z6528,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2607 49),(R Z7487 u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R (R Z5379 u86 86) u120 120),Z941,Z941⟩,⟨Z2032,(R (R (R Z6824 u44 44) u68 68) u108 108),Z2032,Z2032⟩,⟨(R u24 Z2875 24),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4302 u86 86) u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u87 Z1168 87),(R (R Z5790 u102 102) u103 103),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R Z2214 u44 44),(R (R Z7011 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z530 15),Z4908,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1403,Z6071,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7263,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨Z714,(R Z5158 u102 102),Z714,Z714⟩,⟨Z1770,(R (R Z6636 u44 44) u108 108),Z1770,Z1770⟩,⟨Z2658,(R (R Z7638 u44 44) u108 108),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z981 24),(R (R Z5396 u86 86) u103 103),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2048,(R (R (R Z6869 u44 44) u68 68) u108 108),Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R Z7851 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z394,Z4738,Z394,Z394⟩,⟨(R Z1260 u26 26),(R (R Z5811 u102 102) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,Z7069,Z2330,Z2330⟩,Z3201⟩,⟨⟨(R Z588 u44 44),(R Z4947 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1445 u96 96),Z6147,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2511 49),(R Z7342 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨(R u15 Z737 15),(R (R Z5199 u86 86) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1815 u97 97),(R (R (R Z6688 u44 44) u108 108) u122 122),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2695 u120 120),(R (R Z7679 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1020 u68 68),(R Z5414 u86 86),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2102,(R Z6900 u122 122),Z2102,Z2102⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z446 65),(R Z4794 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),(R (R Z5835 u103 103) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2358,(R (R Z7164 u44 44) u108 108),Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨Z643,(R Z5031 u103 103),Z643,Z643⟩,⟨(R Z1497 u95 95),Z6223,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2542 49),Z7441,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨(R u15 Z762 15),(R Z5288 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1875,(R Z6735 u68 68),Z1875,Z1875⟩,⟨(R u113 Z2744 113),Z7715,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5354 u86 86) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1939,(R Z6784 u68 68),Z1939,Z1939⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7798 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z263,(R Z4189 u86 86),Z263,Z263⟩,⟨Z1086,(R Z5757 u102 102),Z1086,Z1086⟩,⟨Z2142,Z6973,Z2142,Z2142⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u90 Z497 90),(R (R Z4880 u103 103) u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1381,(R Z6007 u68 68),Z1381,Z1381⟩,⟨Z2387,Z7231,Z2387,Z2387⟩,(R u63 Z3270 63)⟩,⟨⟨Z694,(R Z5084 u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6584 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z7601,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z960 87),(R (R Z5383 u86 86) u102 102),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2036,(R (R (R Z6834 u44 44) u68 68) u108 108),Z2036,Z2036⟩,⟨Z2912,(R Z7831 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),(R Z4307 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5794 u102 102) u103 103),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2240 u108 108),Z7020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1413 32),Z6103,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2475 u44 44),(R (R Z7273 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3325⟩,⟨⟨Z718,(R Z5163 u102 102),Z718,Z718⟩,⟨Z1783,(R (R Z6656 u44 44) u108 108),Z1783,Z1783⟩,⟨Z2669,(R (R Z7655 u44 44) u108 108),Z2669,Z2669⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R Z5402 u86 86),Z986,Z986⟩,⟨Z2052,(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),Z2052,Z2052⟩,Z2986⟩,⟨⟨(R Z403 u88 88),Z4761,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z5815 u102 102) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2345,Z7100,Z2345,Z2345⟩,Z3217⟩,⟨⟨Z603,(R Z4951 u86 86),Z603,Z603⟩,⟨Z1456,Z6155,Z1456,Z1456⟩,⟨(R u49 Z2524 49),Z7351,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u79 Z744 79),(R Z5203 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1825,(R Z6713 u68 68),Z1825,Z1825⟩,⟨(R Z2699 u120 120),Z7685,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1044 u23 23),(R Z5595 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2110,(R (R Z6912 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z452 65),(R Z4798 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5850 u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2362,Z7168,Z2362,Z2362⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z648 79),Z5040,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),(R (R Z6332 u44 44) u108 108),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2548 49),Z7459,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3493⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5304 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1893,(R Z6740 u68 68),Z1893,Z1893⟩,⟨Z2757,(R (R Z7723 u44 44) u108 108),Z2757,Z2757⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R Z5360 u86 86) u120 120),Z887,Z887⟩,⟨Z1948,(R Z6789 u68 68),Z1948,Z1948⟩,⟨(R u63 Z2814 63),(R (R Z7809 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,(R Z4261 u86 86),Z272,Z272⟩,⟨(R u24 Z1090 24),(R Z5763 u103 103),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2158 u34 34) u44 44),Z6980,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,Z3124⟩,⟨⟨(R u90 Z502 90),Z4890,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1390 u95 95),(R Z6015 u68 68),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2396 u102 102),(R Z7237 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z702,(R Z5124 u120 120),Z702,Z702⟩,⟨(R u98 Z1754 98),Z6607,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2635 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3800,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z971 24),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2040,(R (R (R Z6851 u44 44) u68 68) u108 108),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R Z7835 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4634 u103 103),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5801 u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2303,(R (R Z7029 u44 44) u108 108),Z2303,Z2303⟩,Z3184⟩,⟨⟨(R u79 Z555 79),Z4935,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z6112,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2479 u44 44),(R (R Z7284 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3353⟩,⟨⟨Z722,Z5183,Z722,Z722⟩,⟨Z1788,Z6668,Z1788,Z1788⟩,⟨Z2681,Z7665,Z2681,Z2681⟩,Z3642⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z990,(R Z5406 u86 86),Z990,Z990⟩,⟨(R (R Z2078 u102 102) u103 103),Z6886,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R Z2991 u26 26)⟩,⟨⟨(R u1 Z411 1),(R Z4781 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,(R Z5824 u103 103),Z1287,Z1287⟩,⟨Z2350,Z7116,Z2350,Z2350⟩,(R Z3225 u122 122)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4989,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1471 u31 31),(R Z6168 u122 122),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2529 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨(R u79 Z750 79),(R Z5207 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u98 Z1845 98),(R Z6722 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2717 49),Z7698,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1063 87),(R (R Z5629 u103 103) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2116,Z6921,Z2116,Z2116⟩,Z3071⟩,⟨⟨Z463,(R Z4859 u102 102),Z463,Z463⟩,⟨Z1341,(R Z5860 u120 120),Z1341,Z1341⟩,⟨Z2366,Z7186,Z2366,Z2366⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z659 79),(R Z5051 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1514 32),(R Z6448 u122 122),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2571 113),(R (R Z7469 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3500⟩,⟨⟨(R u79 Z786 79),(R Z5340 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1917,(R Z6746 u68 68),Z1917,Z1917⟩,⟨Z2767,Z7727,Z2767,Z2767⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z905 90),(R (R Z5374 u86 86) u103 103),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2001,(R Z6812 u68 68),Z2001,Z2001⟩,⟨Z2865,(R (R Z7818 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R Z295 u102 102),(R Z4297 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1094,(R Z5783 u120 120),Z1094,Z1094⟩,⟨(R u98 Z2180 98),Z6989,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u63 Z3140 63)⟩,⟨⟨Z512,Z4899,Z512,Z512⟩,⟨(R u32 Z1399 32),Z6031,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7245,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z708,(R Z5135 u120 120),Z708,Z708⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6619,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2652,(R (R Z7624 u44 44) u108 108),Z2652,Z2652⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z976 24),(R (R Z5391 u86 86) u103 103),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2044,(R Z6861 u68 68),Z2044,Z2044⟩,⟨(R u113 Z2952 113),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,(R Z4710 u120 120),Z366,Z366⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5807 u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2319,(R Z7036 u122 122),Z2319,Z2319⟩,Z3195⟩,⟨⟨Z565,(R (R Z4943 u86 86) u102 102),Z565,Z565⟩,⟨(R u90 Z1434 90),Z6136,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2502 u108 108),(R Z7292 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3378⟩,⟨⟨(R u15 Z730 15),(R Z5190 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1800,(R (R Z6680 u44 44) u108 108),Z1800,Z1800⟩,⟨Z2688,Z7670,Z2688,Z2688⟩,Z3651⟩⟩,⟨⟨⟨Z166,Z3863,Z166,Z166⟩,⟨Z1011,(R Z5410 u86 86),Z1011,Z1011⟩,⟨(R (R Z2082 u102 102) u120 120),Z6893,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R u63 Z3035 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4790 u86 86) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),(R Z5828 u103 103),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2354,(R (R Z7153 u44 44) u108 108),Z2354,Z2354⟩,(R Z3229 u122 122)⟩,⟨⟨(R u15 Z620 15),(R Z5025 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,Z6211,Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3458⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5277 u102 102) u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6728 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2732 113),Z7703,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3986 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),(R Z5644 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2125,Z6937,Z2125,Z2125⟩,(R Z3094 u44 44)⟩,⟨⟨(R Z483 u26 26),(R Z4870 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1364 u31 31),(R Z5867 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2370,(R (R Z7197 u44 44) u108 108),Z2370,Z2370⟩,(R u127 Z3258 127)⟩,⟨⟨Z676,(R Z5057 u86 86),Z676,Z676⟩,⟨(R u90 Z1532 90),Z6488,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2594,(R (R Z7480 u44 44) u108 108),Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u79 Z793 79),(R Z5345 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6753 u68 68),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2773,(R (R Z7771 u44 44) u108 108),Z2773,Z2773⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,(R Z6762 u68 68),Z1933,Z1933⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7788 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z256,(R Z4058 u86 86),Z256,Z256⟩,⟨Z1082,(R (R Z5753 u102 102) u103 103),Z1082,Z1082⟩,⟨(R Z2134 u97 97),(R (R Z6966 u44 44) u108 108),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3115⟩,⟨⟨(R u90 Z491 90),(R Z4877 u103 103),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1371,(R Z5980 u68 68),Z1371,Z1371⟩,⟨Z2381,(R (R Z7222 u44 44) u108 108),Z2381,Z2381⟩,(R u63 Z3267 63)⟩,⟨⟨Z690,(R (R Z5080 u86 86) u103 103),Z690,Z690⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6532 u122 122),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2610 49),(R (R Z7573 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z948 87),(R Z5380 u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2033,(R Z6826 u68 68),Z2033,Z2033⟩,⟨(R u24 Z2877 24),Z7828,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z300,(R (R Z4303 u86 86) u120 120),Z300,Z300⟩,⟨(R u87 Z1174 87),(R (R Z5791 u102 102) u103 103),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2236 u108 108),Z7013,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z531 15),Z4917,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z6076,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7267 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨Z715,(R Z5160 u102 102),Z715,Z715⟩,⟨Z1772,Z6640,Z1772,Z1772⟩,⟨Z2661,Z7640,Z2661,Z2661⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z982 24),(R Z5399 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2049,(R (R (R Z6874 u44 44) u68 68) u108 108),Z2049,Z2049⟩,(R Z2961 u122 122)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4748 u120 120),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1262 90),(R Z5812 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2342,(R (R Z7077 u44 44) u108 108),Z2342,Z2342⟩,Z3203⟩,⟨⟨(R Z590 u44 44),(R Z4948 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z7345,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5200 u86 86) u103 103),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6696,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2696 u120 120),(R (R Z7680 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5415 u86 86) u120 120),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2104,Z6902,Z2104,Z2104⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z447 65),(R Z4795 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1328 90),(R (R Z5836 u103 103) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2359,(R (R Z7165 u44 44) u108 108),Z2359,Z2359⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z645 79),(R Z5032 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1499 u95 95),Z6227,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),Z7442,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R u15 Z763 15),(R (R Z5289 u103 103) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1880,(R Z6736 u68 68),Z1880,Z1880⟩,⟨(R u113 Z2745 113),Z7716,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5356 u86 86),Z864,Z864⟩,⟨Z1940,(R Z6785 u68 68),Z1940,Z1940⟩,⟨(R (R Z2804 u86 86) u102 102),Z7800,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z267,(R Z4190 u86 86),Z267,Z267⟩,⟨(R u24 Z1087 24),(R (R Z5758 u102 102) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2143,Z6974,Z2143,Z2143⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z498,(R Z4881 u103 103),Z498,Z498⟩,⟨Z1382,(R Z6008 u68 68),Z1382,Z1382⟩,⟨Z2390,(R (R Z7233 u44 44) u108 108),Z2390,Z2390⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z695,(R (R Z5085 u86 86) u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z961 87),(R (R Z5384 u86 86) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2037,(R Z6835 u68 68),Z2037,Z2037⟩,⟨(R u49 Z2914 49),(R Z7832 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4458 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z5795 u102 102) u103 103),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2241,(R (R Z7022 u44 44) u108 108),Z2241,Z2241⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z545 79),(R Z4921 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1414,Z6107,Z1414,Z1414⟩,⟨(R Z2476 u44 44),Z7275,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3340⟩,⟨⟨Z719,(R Z5164 u102 102),Z719,Z719⟩,⟨Z1785,Z6659,Z1785,Z1785⟩,⟨Z2670,Z7658,Z2670,Z2670⟩,Z3618⟩⟩,⟨⟨⟨Z148,Z3847,Z148,Z148⟩,⟨(R u24 Z987 24),(R Z5403 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2055,(R Z6879 u68 68),Z2055,Z2055⟩,(R Z2988 u26 26)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4765 u120 120),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),(R Z5817 u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2347,(R (R Z7102 u44 44) u108 108),Z2347,Z2347⟩,Z3218⟩,⟨⟨(R Z612 u68 68),(R Z4982 u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1464,Z6156,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z7375,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u79 Z746 79),(R Z5204 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,(R Z6716 u68 68),Z1828,Z1828⟩,⟨Z2700,(R Z7686 u122 122),Z2700,Z2700⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1045 u23 23),(R Z5614 u120 120),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2112,Z6914,Z2112,Z2112⟩,(R u127 Z3062 127)⟩,⟨⟨Z455,(R Z4835 u120 120),Z455,Z455⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5854 u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2363,Z7176,Z2363,Z2363⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z656 79),(R Z5044 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z6339,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2550 49),Z7461,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3495⟩,⟨⟨(R u15 Z767 15),(R Z5307 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,(R (R (R Z6743 u44 44) u68 68) u108 108),Z1894,Z1894⟩,⟨Z2761,(R (R Z7724 u44 44) u108 108),Z2761,Z2761⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R Z5361 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1950 u34 34),(R Z6790 u68 68),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7810 u44 44) u108 108),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z275,(R Z4262 u86 86),Z275,Z275⟩,⟨(R u24 Z1091 24),(R Z5764 u103 103),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u98 Z2167 98),(R Z6981 u122 122),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u90 Z504 90),(R Z4891 u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1392 u95 95),(R Z6019 u68 68),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2398 u102 102),Z7239,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z704,Z5125,Z704,Z704⟩,⟨(R u98 Z1758 98),(R (R Z6611 u44 44) u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2636 113),(R (R Z7618 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3810,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z973,(R (R Z5388 u86 86) u102 102),Z973,Z973⟩,⟨Z2041,(R Z6854 u68 68),Z2041,Z2041⟩,⟨(R u49 Z2927 49),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4638 u103 103) u120 120),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1198 24),(R Z5802 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2304,(R (R (R Z7030 u44 44) u108 108) u122 122),Z2304,Z2304⟩,Z3186⟩,⟨⟨(R u79 Z556 79),(R Z4939 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1428,Z6120,Z1428,Z1428⟩,⟨Z2494,(R (R Z7285 u44 44) u108 108),Z2494,Z2494⟩,Z3355⟩,⟨⟨Z723,(R Z5187 u120 120),Z723,Z723⟩,⟨Z1789,(R (R Z6675 u44 44) u108 108),Z1789,Z1789⟩,⟨Z2682,Z7667,Z2682,Z2682⟩,Z3645⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z998,(R Z5407 u86 86),Z998,Z998⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6888,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z3018⟩,⟨⟨(R u1 Z414 1),(R Z4786 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1315 90),(R (R Z5825 u103 103) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2351,(R (R Z7123 u44 44) u108 108),Z2351,Z2351⟩,(R Z3226 u122 122)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4999 u120 120),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1478,Z6175,Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R (R Z7391 u44 44) u108 108) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R Z5244 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u98 Z1847 98),(R Z6723 u68 68),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2719 49),Z7699,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1064 87),Z5636,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2119,Z6930,Z2119,Z2119⟩,Z3073⟩,⟨⟨Z472,(R Z4865 u120 120),Z472,Z472⟩,⟨Z1343,(R Z5863 u120 120),Z1343,Z1343⟩,⟨Z2367,Z7191,Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z660 79),(R Z5054 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1515 32),(R (R Z6475 u44 44) u108 108),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z7471,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3501⟩,⟨⟨(R u79 Z788 79),(R Z5342 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u103 103),(R (R Z6747 u68 68) u122 122),(R (R (R Z1918 u97 97) u102 102) u103 103),(R (R (R Z1918 u97 97) u102 102) u103 103)⟩,⟨Z2768,Z7728,Z2768,Z2768⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3765,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z913 u86 86),(R Z5375 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2002,(R (R (R Z6813 u44 44) u68 68) u108 108),Z2002,Z2002⟩,⟨Z2871,(R (R Z7823 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4298 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1095,(R Z5786 u120 120),Z1095,Z1095⟩,⟨(R (R Z2185 u108 108) u122 122),Z6990,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z517 15),(R Z4901 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1400 32),Z6032,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨Z710,Z5136,Z710,Z710⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6623,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2653,(R (R Z7625 u44 44) u108 108),Z2653,Z2653⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z977 24),(R (R Z5393 u86 86) u103 103),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2045,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2045,Z2045⟩,⟨(R u113 Z2953 113),(R (R Z7846 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4722 u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R Z5808 u102 102) u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2326,Z7042,Z2326,Z2326⟩,Z3196⟩,⟨⟨Z567,(R (R Z4944 u86 86) u103 103),Z567,Z567⟩,⟨(R u90 Z1435 90),Z6139,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2503 u108 108),Z7332,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R Z5195 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6683 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2689,Z7671,Z2689,Z2689⟩,Z3652⟩⟩,⟨⟨⟨Z167,Z3864,Z167,Z167⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5411 u86 86),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z4791 u86 86) u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),(R (R Z5829 u103 103) u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2355,Z7154,Z2355,Z2355⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5026 u102 102) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z6215 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z7432,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨Z758,(R Z5281 u102 102),Z758,Z758⟩,⟨Z1871,(R Z6729 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z7709,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3987 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),(R Z5647 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2128,Z6939,Z2128,Z2128⟩,(R Z3095 u44 44)⟩,⟨⟨(R Z484 u26 26),(R Z4871 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1366 u31 31),(R Z5869 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2375,Z7199,Z2375,Z2375⟩,(R u127 Z3260 127)⟩,⟨⟨Z682,(R Z5070 u120 120),Z682,Z682⟩,⟨(R u90 Z1533 90),(R (R Z6515 u44 44) u108 108),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2596 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1926,(R Z6755 u68 68),Z1926,Z1926⟩,⟨Z2774,Z7774,Z2774,Z2774⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R (R Z6763 u68 68) u122 122),Z1934,Z1934⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7789 u44 44) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z261,(R Z4110 u120 120),Z261,Z261⟩,⟨Z1083,(R Z5754 u102 102),Z1083,Z1083⟩,⟨(R Z2135 u97 97),Z6969,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u90 Z495 90),(R Z4878 u103 103),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1375,(R Z5988 u68 68),Z1375,Z1375⟩,⟨Z2384,Z7227,Z2384,Z2384⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z691,(R Z5081 u86 86),Z691,Z691⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6579,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2621 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z949 87),(R Z5381 u86 86),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2034,(R Z6827 u68 68),Z2034,Z2034⟩,⟨(R u24 Z2878 24),(R Z7829 u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4305 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5792 u102 102) u103 103),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2237 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z539 79),(R Z4918 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 Z1411 32),(R (R Z6083 u44 44) u108 108),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7270,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3322⟩,⟨⟨Z716,(R Z5161 u102 102),Z716,Z716⟩,⟨Z1773,Z6648,Z1773,Z1773⟩,⟨Z2664,Z7641,Z2664,Z2664⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z983 24),(R (R Z5400 u86 86) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2050,(R (R (R Z6875 u44 44) u68 68) u108 108),Z2050,Z2050⟩,Z2966⟩,⟨⟨(R Z401 u68 68),Z4749,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u90 Z1264 90),(R Z5813 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2343,Z7098,Z2343,Z2343⟩,Z3212⟩,⟨⟨(R Z591 u44 44),(R (R Z4949 u86 86) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,(R (R Z6151 u44 44) u108 108),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z7348 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),(R Z5201 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z6700 u122 122),Z1818,Z1818⟩,⟨Z2697,(R (R (R Z7681 u44 44) u108 108) u122 122),Z2697,Z2697⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5416 u86 86) u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2107,Z6905,Z2107,Z2107⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4796 u86 86) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1331 90),Z5843,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2360,(R (R (R Z7166 u44 44) u108 108) u122 122),Z2360,Z2360⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z5033 u103 103) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R (R Z6276 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u49 Z2545 49),(R Z7443 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3489⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5295 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1881,(R Z6737 u68 68),Z1881,Z1881⟩,⟨Z2753,(R Z7717 u122 122),Z2753,Z2753⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),(R Z5358 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1944,(R Z6786 u68 68),Z1944,Z1944⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7801,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z268,(R Z4191 u86 86),Z268,Z268⟩,⟨(R u24 Z1088 24),(R Z5759 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2146,Z6975,Z2146,Z2146⟩,(R Z3122 u108 108)⟩,⟨⟨(R u90 Z499 90),(R Z4882 u103 103),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1388 u95 95),(R (R (R Z6011 u44 44) u68 68) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2393,Z7235,Z2393,Z2393⟩,(R u63 Z3272 63)⟩,⟨⟨Z696,(R Z5086 u86 86),Z696,Z696⟩,⟨(R u98 Z1752 98),Z6596,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2632 113),Z7608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z967,(R (R Z5385 u86 86) u102 102),Z967,Z967⟩,⟨Z2038,(R Z6837 u68 68),Z2038,Z2038⟩,⟨(R u49 Z2917 49),(R (R Z7833 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4502 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5797 u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2295,(R (R Z7027 u44 44) u108 108),Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u79 Z550 79),Z4924,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1422 90),Z6108,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2477 u44 44),Z7276,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3351⟩,⟨⟨Z720,Z5174,Z720,Z720⟩,⟨Z1786,Z6660,Z1786,Z1786⟩,⟨Z2671,Z7660,Z2671,Z2671⟩,Z3619⟩⟩,⟨⟨⟨Z150,Z3848,Z150,Z150⟩,⟨(R u24 Z988 24),(R Z5404 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2074,(R Z6881 u68 68),Z2074,Z2074⟩,(R Z2989 u26 26)⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4766,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1273,(R Z5819 u103 103),Z1273,Z1273⟩,⟨Z2348,Z7104,Z2348,Z2348⟩,Z3223⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4984,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1465,Z6159,Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩,⟨⟨(R u79 Z747 79),(R (R Z5205 u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1837,(R Z6719 u68 68),Z1837,Z1837⟩,⟨(R u49 Z2706 49),(R Z7687 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u23 23),(R (R Z5622 u102 102) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2113,Z6915,Z2113,Z2113⟩,(R u127 Z3063 127)⟩,⟨⟨Z459,Z4836,Z459,Z459⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5857 u120 120),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2364,Z7177,Z2364,Z2364⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z657 79),Z5047,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,(R (R Z6431 u44 44) u108 108),Z1508,Z1508⟩,⟨(R u113 Z2568 113),Z7466,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3496⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5310 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1896,(R Z6744 u68 68),Z1896,Z1896⟩,⟨Z2762,(R (R Z7725 u44 44) u108 108),Z2762,Z2762⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),(R Z5362 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1978,(R Z6791 u68 68),Z1978,Z1978⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R (R Z7811 u44 44) u108 108) u122 122),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z284,(R Z4263 u86 86),Z284,Z284⟩,⟨(R u24 Z1092 24),(R (R Z5765 u103 103) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2169,Z6985,Z2169,Z2169⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 Z505 90),(R Z4895 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1393 u95 95),(R Z6024 u68 68),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2399 u102 102),Z7241,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3293 127)⟩,⟨⟨Z705,(R Z5129 u102 102),Z705,Z705⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6612 u44 44) u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2645,Z7620,Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z974,(R (R Z5389 u86 86) u102 102),Z974,Z974⟩,⟨Z2042,(R (R (R Z6858 u44 44) u68 68) u108 108),Z2042,Z2042⟩,⟨(R u49 Z2930 49),(R (R Z7843 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,(R Z4682 u120 120),Z353,Z353⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5803 u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2315,Z7032,Z2315,Z2315⟩,Z3187⟩,⟨⟨(R u79 Z557 79),(R Z4940 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,Z6123,Z1429,Z1429⟩,⟨Z2495,(R (R (R Z7286 u44 44) u108 108) u122 122),Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u15 Z726 15),Z5188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,(R (R Z6676 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2683,(R (R Z7668 u44 44) u108 108),Z2683,Z2683⟩,Z3647⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1000,(R Z5408 u86 86),Z1000,Z1000⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6890,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u1 Z415 1),(R Z4787 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1316 90),(R Z5826 u103 103),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2352,(R (R Z7147 u44 44) u108 108),Z2352,Z2352⟩,Z3227⟩,⟨⟨Z618,(R Z5018 u120 120),Z618,Z618⟩,⟨Z1481,Z6191,Z1481,Z1481⟩,⟨(R u113 Z2531 113),(R (R Z7418 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3454⟩,⟨⟨(R u79 Z753 79),Z5245,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1850,(R (R (R Z6726 u44 44) u68 68) u108 108),Z1850,Z1850⟩,⟨(R u113 Z2727 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1069,(R Z5640 u120 120),Z1069,Z1069⟩,⟨Z2121,Z6934,Z2121,Z2121⟩,Z3082⟩,⟨⟨Z474,(R (R Z4868 u102 102) u103 103),Z474,Z474⟩,⟨(R Z1362 u31 31),Z5864,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2368,Z7193,Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨Z669,(R Z5055 u120 120),Z669,Z669⟩,⟨(R u32 Z1516 32),(R (R Z6476 u44 44) u108 108),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2574 113),Z7472,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3503⟩,⟨⟨(R u79 Z789 79),(R (R Z5343 u86 86) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z1919 u97 97) u102 102) u103 103),(R Z6749 u68 68),(R (R (R Z1919 u97 97) u102 102) u103 103),(R (R (R Z1919 u97 97) u102 102) u103 103)⟩,⟨Z2769,Z7730,Z2769,Z2769⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨Z917,(R Z5377 u86 86),Z917,Z917⟩,⟨Z2030,(R Z6818 u68 68),Z2030,Z2030⟩,⟨(R u24 Z2872 24),(R (R Z7824 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4299 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1096,(R Z5787 u120 120),Z1096,Z1096⟩,⟨Z2189,(R (R Z7004 u44 44) u108 108),Z2189,Z2189⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z518 15),(R Z4902 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1401 32),Z6035,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7247 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨Z711,Z5137,Z711,Z711⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6624,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2655,(R (R (R Z7626 u44 44) u108 108) u122 122),Z2655,Z2655⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,(R (R (R Z5394 u86 86) u103 103) u120 120),Z978,Z978⟩,⟨Z2046,(R Z6866 u68 68),Z2046,Z2046⟩,⟨(R u113 Z2955 113),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4733,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,(R Z5809 u102 102),Z1235,Z1235⟩,⟨Z2328,(R (R Z7048 u44 44) u108 108),Z2328,Z2328⟩,Z3197⟩,⟨⟨Z576,(R Z4945 u86 86),Z576,Z576⟩,⟨(R u90 Z1436 90),Z6140,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2504,(R (R Z7338 u44 44) u108 108),Z2504,Z2504⟩,Z3413⟩,⟨⟨(R u15 Z732 15),(R Z5196 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6684 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2693,(R (R Z7673 u44 44) u108 108),Z2693,Z2693⟩,Z3661⟩⟩,⟨⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R Z1018 u88 88),(R (R Z5412 u86 86) u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2084,(R (R Z6896 u44 44) u108 108),Z2084,Z2084⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z440 65),(R Z4792 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),(R (R Z5832 u103 103) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2356,(R (R Z7158 u44 44) u108 108),Z2356,Z2356⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z622 15),(R Z5027 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u95 95),(R (R Z6216 u44 44) u108 108),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7437,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3463⟩,⟨⟨(R u15 Z759 15),(R (R Z5282 u102 102) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z6731 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2738 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩⟩,⟨⟨⟨Z244,(R Z4018 u103 103),Z244,Z244⟩,⟨(R u24 Z1079 24),(R Z5650 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2130 u97 97),(R (R Z6941 u44 44) u108 108),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z485 u26 26),(R Z4872 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1367 u31 31),(R Z5870 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2377,Z7200,Z2377,Z2377⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z686,(R Z5075 u86 86),Z686,Z686⟩,⟨Z1536,(R (R Z6516 u44 44) u108 108),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R (R (R Z7482 u44 44) u108 108) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5347 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1927,(R Z6756 u68 68),Z1927,Z1927⟩,⟨Z2775,(R (R Z7777 u44 44) u108 108),Z2775,Z2775⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5353 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1938,(R Z6777 u68 68),Z1938,Z1938⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z7790 u44 44) u108 108) u122 122),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z262,(R Z4126 u86 86),Z262,Z262⟩,⟨Z1085,(R Z5756 u102 102),Z1085,Z1085⟩,⟨Z2136,Z6971,Z2136,Z2136⟩,(R Z3119 u122 122)⟩,⟨⟨Z496,(R Z4879 u103 103),Z496,Z496⟩,⟨Z1376,(R Z5999 u68 68),Z1376,Z1376⟩,⟨Z2386,Z7229,Z2386,Z2386⟩,(R u63 Z3269 63)⟩,⟨⟨Z693,(R Z5082 u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6583 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z950 87),(R (R (R Z5382 u86 86) u102 102) u103 103),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2035,(R Z6831 u68 68),Z2035,Z2035⟩,⟨Z2880,Z7830,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),(R Z4306 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z5793 u102 102) u103 103) u120 120),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z2238 u108 108),Z7019,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z543 79),Z4919,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1412 32),(R (R Z6084 u44 44) u108 108),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2454,(R Z7271 u122 122),Z2454,Z2454⟩,Z3324⟩,⟨⟨Z717,(R (R Z5162 u102 102) u120 120),Z717,Z717⟩,⟨Z1782,(R (R Z6655 u44 44) u108 108),Z1782,Z1782⟩,⟨Z2667,Z7653,Z2667,Z2667⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,(R Z5401 u86 86),Z984,Z984⟩,⟨Z2051,(R (R (R Z6876 u44 44) u68 68) u108 108),Z2051,Z2051⟩,Z2977⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4752 u86 86),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1265 90),(R (R Z5814 u102 102) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2344,Z7099,Z2344,Z2344⟩,Z3213⟩,⟨⟨Z594,(R Z4950 u86 86),Z594,Z594⟩,⟨Z1454,(R (R Z6152 u44 44) u108 108),Z1454,Z1454⟩,⟨(R u49 Z2517 49),Z7350,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3432⟩,⟨⟨(R u79 Z743 79),(R Z5202 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1824,(R Z6712 u122 122),Z1824,Z1824⟩,⟨(R Z2698 u120 120),Z7683,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1023,(R Z5417 u86 86),Z1023,Z1023⟩,⟨Z2108,Z6910,Z2108,Z2108⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z450 65),(R Z4797 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5847 u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2361,Z7167,Z2361,Z2361⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u79 Z647 79),(R Z5039 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1502 32),(R (R Z6331 u44 44) u108 108),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2546 49),Z7458,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨(R u15 Z765 15),(R Z5300 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1892,(R Z6739 u68 68),Z1892,Z1892⟩,⟨Z2756,(R (R Z7718 u44 44) u108 108),Z2756,Z2756⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z886 u26 26),(R Z5359 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1947 u34 34),(R (R (R Z6788 u44 44) u68 68) u108 108),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2806,(R (R Z7808 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z270,(R Z4242 u120 120),Z270,Z270⟩,⟨(R u24 Z1089 24),(R Z5760 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2155,(R (R Z6977 u44 44) u108 108),Z2155,Z2155⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u90 Z501 90),(R Z4886 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1389 u95 95),(R (R (R Z6012 u44 44) u68 68) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2395 u102 102),Z7236,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z697,(R Z5087 u86 86),Z697,Z697⟩,⟨(R u98 Z1753 98),Z6604,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2633 113),Z7612,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3799,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z970,(R (R Z5386 u86 86) u102 102),Z970,Z970⟩,⟨Z2039,(R Z6848 u68 68),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R (R Z7834 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4617 u102 102),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5798 u102 102),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2300,(R (R Z7028 u44 44) u108 108),Z2300,Z2300⟩,Z3182⟩,⟨⟨(R u79 Z551 79),(R Z4934 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),Z6111,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2478,(R (R Z7283 u44 44) u108 108),Z2478,Z2478⟩,Z3352⟩,⟨⟨Z721,Z5177,Z721,Z721⟩,⟨Z1787,Z6663,Z1787,Z1787⟩,⟨Z2673,(R (R Z7662 u44 44) u108 108),Z2673,Z2673⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z3849,Z158,Z158⟩,⟨(R u24 Z989 24),(R (R Z5405 u86 86) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6884,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R Z2990 u26 26)⟩,⟨⟨Z406,(R Z4768 u86 86),Z406,Z406⟩,⟨Z1274,(R (R Z5820 u103 103) u120 120),Z1274,Z1274⟩,⟨Z2349,(R (R Z7113 u44 44) u108 108),Z2349,Z2349⟩,(R Z3224 u122 122)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4988 u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1470 u31 31),Z6164,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2527 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3445⟩,⟨⟨(R u79 Z748 79),(R Z5206 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1843 u44 44),(R Z6720 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2707 49),Z7697,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1048,(R Z5623 u102 102),Z1048,Z1048⟩,⟨Z2115,(R Z6916 u122 122),Z2115,Z2115⟩,Z3068⟩,⟨⟨Z460,(R Z4846 u120 120),Z460,Z460⟩,⟨(R (R u90 Z1340 90) u122 122),Z5859,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2365,(R (R Z7183 u44 44) u108 108),Z2365,Z2365⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z658 79),(R Z5048 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z6432 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z7467 u122 122),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3498⟩,⟨⟨(R u79 Z785 79),(R Z5311 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,(R Z6745 u68 68),Z1897,Z1897⟩,⟨Z2765,(R (R (R Z7726 u44 44) u108 108) u122 122),Z2765,Z2765⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z904 90),(R (R Z5373 u86 86) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1998,(R Z6810 u68 68),Z1998,Z1998⟩,⟨(R u24 Z2863 24),Z7815,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4282 u86 86) u103 103),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1093,Z5779,Z1093,Z1093⟩,⟨(R u98 Z2171 98),(R (R Z6987 u44 44) u108 108),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u63 Z3128 63)⟩,⟨⟨Z507,(R Z4898 u120 120),Z507,Z507⟩,⟨Z1394,(R (R Z6028 u68 68) u122 122),Z1394,Z1394⟩,⟨(R Z2400 u102 102),(R (R Z7243 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z706,Z5131,Z706,Z706⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6615,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2647,(R (R Z7623 u44 44) u108 108),Z2647,Z2647⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z975 24),(R (R Z5390 u86 86) u103 103),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2043,(R Z6860 u68 68),Z2043,Z2043⟩,⟨(R u49 Z2932 49),(R (R Z7844 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4698 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5806 u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2318,Z7034,Z2318,Z2318⟩,Z3194⟩,⟨⟨Z562,(R Z4942 u86 86),Z562,Z562⟩,⟨Z1430,Z6135,Z1430,Z1430⟩,⟨(R Z2501 u108 108),Z7290,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),Z5189,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,(R (R Z6679 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2687,Z7669,Z2687,Z2687⟩,Z3649⟩⟩,⟨⟨⟨Z165,Z3861,Z165,Z165⟩,⟨Z1005,(R (R Z5409 u86 86) u120 120),Z1005,Z1005⟩,⟨(R (R Z2081 u103 103) u120 120),Z6892,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u1 Z426 1),(R Z4789 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R Z5827 u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2353,(R Z7151 u122 122),Z2353,Z2353⟩,(R Z3228 u122 122)⟩,⟨⟨(R u15 Z619 15),(R Z5024 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,Z6203,Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z7423,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3456⟩,⟨⟨(R u79 Z755 79),(R Z5274 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u98 Z1856 98),(R Z6727 u68 68),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2731 113),Z7701,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3985 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z5643,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z6935,Z2122,Z2122⟩,Z3086⟩,⟨⟨(R Z482 u26 26),(R Z4869 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1363 u31 31),(R Z5866 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2369,Z7195,Z2369,Z2369⟩,(R u127 Z3257 127)⟩,⟨⟨Z671,Z5056,Z671,Z671⟩,⟨Z1520,Z6480,Z1520,Z1520⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z7473 u122 122),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3505⟩,⟨⟨(R u79 Z791 79),(R (R Z5344 u86 86) u103 103),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z6752 u68 68),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2772,(R Z7732 u122 122),Z2772,Z2772⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u23 23),(R Z5378 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2031,(R Z6822 u68 68),Z2031,Z2031⟩,⟨(R u24 Z2874 24),(R (R Z7825 u44 44) u108 108),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4301 u86 86) u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u87 Z1167 87),(R (R Z5789 u102 102) u103 103),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2212 u44 44),Z7007,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z519 15),(R Z4905 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,Z6043,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7260 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨Z712,Z5156,Z712,Z712⟩,⟨Z1765,(R (R Z6635 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2656,Z7636,Z2656,Z2656⟩,Z3596⟩⟩,⟨⟨⟨Z113,Z3828,Z113,Z113⟩,⟨Z980,(R (R Z5395 u86 86) u103 103),Z980,Z980⟩,⟨Z2047,(R Z6867 u68 68),Z2047,Z2047⟩,⟨(R u113 Z2956 113),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,(R Z4735 u86 86),Z383,Z383⟩,⟨(R Z1259 u26 26),(R Z5810 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z7051,Z2329,Z2329⟩,Z3200⟩,⟨⟨Z579,(R Z4946 u86 86),Z579,Z579⟩,⟨Z1440,Z6144,Z1440,Z1440⟩,⟨(R Z2505 u108 108),Z7341,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3415⟩,⟨⟨(R u15 Z735 15),(R Z5198 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z6687 u44 44) u108 108) u122 122),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2694 u120 120),(R (R Z7678 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5413 u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2096,Z6899,Z2096,Z2096⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z441 65),(R Z4793 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1325 90),(R Z5833 u103 103),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2357,(R (R Z7163 u44 44) u108 108),Z2357,Z2357⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z634 15),(R Z5028 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1496 u95 95),Z6219,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2541,(R (R Z7439 u44 44) u108 108),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5284 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1874,(R Z6733 u68 68),Z1874,Z1874⟩,⟨(R u113 Z2743 113),Z7714,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3692⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R u24 Z1080 24),(R Z5663 u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2131 u97 97),Z6943,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3097 u44 44)⟩,⟨⟨Z486,(R (R Z4873 u102 102) u120 120),Z486,Z486⟩,⟨Z1369,(R Z5872 u120 120),Z1369,Z1369⟩,⟨Z2378,Z7218,Z2378,Z2378⟩,(R u63 Z3265 63)⟩,⟨⟨Z688,(R Z5078 u86 86),Z688,Z688⟩,⟨(R u90 Z1545 90),Z6520,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z7486,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5348 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1928,(R (R (R Z6759 u44 44) u68 68) u108 108),Z1928,Z1928⟩,⟨Z2776,Z7780,Z2776,Z2776⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27177 ok27177)
