import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 1044926379994841126) (lf 57349)) (node (lf 1053944579064422562) (lf 1135039058432458864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096273) (lf 112163071557696) (lf 7584096273) (lf 7584096273)) (node (lf 16175194345) (lf 1099000916571226162) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171595) (lf 3277173) (lf 891810590002561074) (lf 1171595)) (node (lf 134702322573461) (lf 1117005965339246620) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 8043744298613848326220) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 1004418178912763974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237139) (lf 113260637044776) (lf 8560199085085080240196) (lf 1237139)) (node (lf 33539064438813) (lf 1080977167783411752) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 860285394489851912) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 6124985639985762959368) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1117012562409111596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1004400584578973734) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1044909887589253128) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3211609) (lf 8560262118987189125158) (lf 1204363)) (node (lf 16040452267) (lf 112159850332176) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 1135012667535818816) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 122610311200824) (lf 16846315699) (lf 16846315699))) (node (node (lf 13691388036) (lf 3359103) (lf 909834881834975288) (lf 13691388036)) (node (lf 1107989974220161190) (lf 360488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 8265123242996786741326) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531563521933528) (lf 1044946171204460618) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 87970997764232) (lf 10939433004) (lf 9002956972751445442630) (lf 87970997764232)) (node (lf 139101174472891) (lf 11677319212) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714764448) (lf 1004423672310235144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067577) (lf 8560036922513145774088) (lf 8658067577) (lf 8658067577))) (node (node (lf 3557138473) (lf 14631329882) (lf 3557138473) (lf 3557138473)) (node (lf 99740291233317385788735498) (lf 819754093865517108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028456) (lf 1004423674323501094) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 846758097833099284) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1220741) (lf 3440993) (lf 7305757423382114566186) (lf 1220741)) (node (lf 32439284424723) (lf 112155286634524) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 123159127523406) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 972882535489667132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187983) (lf 1080953530431176720) (lf 118754504278072) (lf 1187983)) (node (lf 11511308769138242388008) (lf 918834384642424872) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956382669815962) (lf 1080983764853276756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1098993765584617535) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477269) (lf 1080971124630487086) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 100061195714604) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 81370236256276) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 846751500763332616) (lf 17249018049) (lf 17249018049))) (node (node (lf 100617059360903) (lf 113262784577614) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625469003) (lf 1135006070466052148) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 891817740988891178) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 8560136008302017871892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 909820590465564714) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 1116998268757737500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103366625961301253300994070) (lf 131956025983066) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1004418178778546244) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 123156241842204) (lf 909830486070214716) (lf 12013723795)) (node (lf 138001260109995) (lf 13690830888) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556749) (lf 8855446081551400173658) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224522429) (lf 1044957723861254236) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 14362001452) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 972858889748545556) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 9002857859474782650376) (lf 3260681) (lf 3260681))) (node (node (lf 7046766601) (lf 981902379597906006) (lf 7046766601) (lf 7046766601)) (node (lf 131405532717199) (lf 9150503894947532996662) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 860290894866645042) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 9003001981259928535060) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 90119) (lf 3342673) (lf 8117414160427787976742) (lf 90119)) (node (lf 4094009387) (lf 783705503087001616) (lf 4094009387) (lf 4094009387)) (node (lf 12396716473472877428752) (lf 119859653066816) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7852679251) (lf 107758515421240) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 3375481) (lf 9002983983354093436978) (lf 11476787339)) (node (lf 134152566751380) (lf 138546787287068) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 9298167931624653324364) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 1044957722384859206) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 136350381572136) (lf 8117513256112264724548) (lf 12282159251)) (node (lf 35738221977629) (lf 136347495596072) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 882810539452432392) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 1008911880586788928) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 1135030259721961516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 882810541465698342) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3359067) (lf 7231925411090868355114) (lf 1597587)) (node (lf 12953444497) (lf 119856431841296) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 9298167925027583557696) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 7248535608) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 89619861667856) (lf 1044942872669356088) (lf 9731956875)) (node (lf 35737953558581) (lf 131948911886376) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 8855446074954330406990) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 122609103372362) (lf 8389615707) (lf 8389615707))) (node (node (lf 118757994430600) (lf 119859854393388) (lf 8117513259410799607882) (lf 118757994430600)) (node (lf 1135012671898730676) (lf 819754091852234796) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 843877) (lf 122604674187272) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 6936741458422261956616) (lf 8658034801) (lf 8658034801))) (node (node (lf 1315106069726691332) (lf 16107724912) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 129207314784459) (lf 112162266251316) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 91266713640998) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 945837291111645204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 8560136020396645777450) (lf 2617319431)) (node (lf 11289920813158069854226) (lf 100059182366748) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672078421) (lf 14362001492) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028021) (lf 1044957721713770556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 98966985670684) (lf 1098999263142838328) (lf 1319057)) (node (lf 67624059232299) (lf 864793387331960872) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 1135030259721961556) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 990910678095855704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958042) (lf 13087703092) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 102260219002924) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 972852292208754696) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981531652258) (lf 1008919577168183374) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 9298239976024551850036) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 945849386612178986) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 7969876226739257507860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1188959098322862084) (lf 3244397) (lf 990885383758381098) (lf 1188959098322862084)) (node (lf 4094074931) (lf 14362001436) (lf 4094074931) (lf 4094074931)) (node (lf 135804250415315) (lf 136354475212896) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 990899676537126980) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 136350381572124) (lf 972880880853516348) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 14630469672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105181121531399715726983244) (lf 9298276029010826690656) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606779068) (lf 1098999268176199772) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564833) (lf 864793393975787578) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 16643981356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827461) (lf 1004423673115541524) (lf 827461) (lf 827461)) (node (lf 3440907) (lf 8560172030501967134728) (lf 3440907) (lf 3440907))) (node (node (lf 32438747504683) (lf 1008926174237950042) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 8855401025763917086774) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 6936741474914936373286) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 7305793449980110340134) (lf 1138821)) (node (lf 1351139265865949226) (lf 1134986279256391696) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 50033618231379) (lf 138551351017536) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 122609103093816) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3187075) (lf 882808885621522488) (lf 13624500363)) (node (lf 30239992635415) (lf 1135026961187029020) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1008919572671791182) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 1098987168514957382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429905047) (lf 100066497314860) (lf 9002983993249698086980) (lf 14429905047)) (node (lf 68723839311901) (lf 1117010363385823272) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 1004411577682149384) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 747672308692598792) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 13691805772) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 819750795330633774) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1004411579695415334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 6936741465019331723284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73733) (lf 3539291) (lf 882798990016839722) (lf 73733)) (node (lf 12886327440) (lf 138548129792016) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 119860458373196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 134155384815672) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 13087408144) (lf 108858899480632) (lf 11745222795)) (node (lf 66524816023607) (lf 1135002771930857512) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 9298239990318203011150) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 972892974609006674) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 131954482479148) (lf 1098989367538319434) (lf 6107144219)) (node (lf 1564735) (lf 918833285130780716) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 860278798225293332) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 7969759126551875895304) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239724216359) (lf 927853684363739212) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 119858847760436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880548) (lf 1099000915765919782) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506479) (lf 81371108671508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 8117450191423830261802) (lf 10134560903)) (node (lf 100617462112403) (lf 136347495268380) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 16643981396) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513076) (lf 1099000917242314812) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 1335324) (lf 8560172059089269456956) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 1135009369000722472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1044953867785855064) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 837769597188259894) (lf 270359) (lf 270359)) (node (lf 1153027620231151776) (lf 918839882200645676) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1098953083654176776) (lf 3285391) (lf 3285391))) (node (node (lf 3825541159) (lf 1135020366734786638) (lf 3825541159) (lf 3825541159)) (node (lf 14832738501) (lf 9150449851752004452406) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630988) (lf 1044928579018416170) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972292932182020) (lf 3375473) (lf 972875381952938034) (lf 1188972292932182020)) (node (lf 4094107701) (lf 16643981340) (lf 4094107701) (lf 4094107701)) (node (lf 135804116164807) (lf 138555109113976) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 107764958199876) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645553156114) (lf 98966985670696) (lf 1044938474891575356) (lf 10182981059645553156114)) (node (lf 1548349) (lf 16912449576) (lf 1548349) (lf 1548349)) (node (lf 139103053766861) (lf 115461539487826) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 127550597431391) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 927848738104918074) (lf 1564827) (lf 1564827)) (node (lf 112163408068740) (lf 1008919572671741996) (lf 112163408068740) (lf 112163408068740)) (node (lf 134155989721284) (lf 105013293449236) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490067) (lf 891787500258377736) (lf 3490067) (lf 3490067))) (node (node (lf 32438747488267) (lf 1135026963804553306) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583948877) (lf 113262180548666) (lf 7583948877) (lf 7583948877)) (node (lf 16040911055) (lf 972882534818578482) (lf 16040911055) (lf 16040911055)) (node (lf 3260743) (lf 8560054953404329705510) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 9002893904764476096550) (lf 1138823)) (node (lf 11142328850567594852366) (lf 1080943082922672144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 7896134310629814681664) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 118760074313784) (lf 16443662515) (lf 16443662515))) (node (node (lf 112159850840196) (lf 3416479) (lf 990895278289027128) (lf 112159850840196)) (node (lf 100617327796375) (lf 98959536521256) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007638) (lf 8265105228598277226574) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956185305) (lf 972888576562495562) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805747849) (lf 1597484) (lf 9003056050843736145988) (lf 10805747849)) (node (lf 68723570745373) (lf 1117015860944044072) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474265) (lf 945830694914506760) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958079) (lf 7453232278088559411208) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 1597524) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385855918146) (lf 11677630510) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820840) (lf 1004418176765280294) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 7231925398996240449556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3293533) (lf 1044928579018096682) (lf 565253)) (node (lf 131954281660560) (lf 9298122862643030704144) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369429) (lf 138552156323916) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582258228) (lf 1004411581171810364) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 1044950569250865208) (lf 13892968591)) (node (lf 66524279119913) (lf 12080021544) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 1080981565829988436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 1044950569250971730) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 13087653934) (lf 9003002018643323879512) (lf 12550627467)) (node (lf 516143) (lf 1135006070465789996) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 801715504221143048) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540203047) (lf 1008918477656555596) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996997) (lf 138550545711156) (lf 5167996997) (lf 5167996997)) (node (lf 7181262891) (lf 860290894329774122) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 7453331363877431509012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 7453376411968333201450) (lf 13355835527)) (node (lf 133603213631667) (lf 1008908577555300380) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 131955757547606) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748852) (lf 909834883244310596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 10939432988) (lf 8117459208518689669180) (lf 10134659219)) (node (lf 103916399583387) (lf 963875879145439272) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 9298167937122211463254) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 1098997069152944216) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778267) (lf 927848737836482614) (lf 778267) (lf 778267)) (node (lf 680003) (lf 1135012667535654956) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 945860935041040404) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7969840191345168711688) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 123156241842260) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214671) (lf 117659958689846) (lf 5302214671) (lf 5302214671)) (node (lf 110016824868412175078228012) (lf 1098971775352168490) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506497) (lf 945837292856688660) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3506545) (lf 8560136024794692288562) (lf 1138699)) (node (lf 7852236853) (lf 981896874993221660) (lf 7852236853) (lf 7852236853)) (node (lf 8191327264458147414166) (lf 9298086866831360507980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 1098986069003329604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925125) (lf 102265520603176) (lf 891820485607211076) (lf 12147925125)) (node (lf 68723839311931) (lf 1080976068271767592) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553499295962) (lf 860268901815189512) (lf 138553499295962) (lf 138553499295962)) (node (lf 974943) (lf 1099005867393450088) (lf 974943) (lf 974943))) (node (node (lf 1826967) (lf 1008913531397734458) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 136347495596076) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1098959680724262932) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 9002956938666584981512) (lf 3375389) (lf 3375389))) (node (node (lf 10994736881380184383498) (lf 1117015865977405536) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7583948817) (lf 136351925076026) (lf 7583948817) (lf 7583948817)) (node (lf 1974385) (lf 1044957721042681906) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 9002812839971183280166) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 91266713321510) (lf 90117)) (node (lf 1053937981793255562) (lf 1135039060579942512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271053890732108) (lf 113262583201856) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 17248952553) (lf 105015977410616) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269899) (lf 3309941) (lf 9002902918560800620594) (lf 1269899)) (node (lf 134702859460757) (lf 119852807913500) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348821) (lf 9150548943038434689100) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 1004421477447696454) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237127) (lf 119857706909736) (lf 909834884116725828) (lf 1237127)) (node (lf 68723570860077) (lf 1135020364117164072) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 1004400582565707784) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 6567707497755597504520) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 12886237248) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1135026961187029036) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 105014500982822) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 1098953083654602760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3227993) (lf 8560280133385698639910) (lf 1335435)) (node (lf 11745419407) (lf 113259361976336) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 8043744292016778559552) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 127556167467064) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 3383707) (lf 945863679390810168) (lf 1171471)) (node (lf 1107989974220161174) (lf 113254932512808) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 8855419053356566134862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186392) (lf 1044957722653294666) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 118757994446996) (lf 13086916652) (lf 990900776921169990) (lf 118757994446996)) (node (lf 139100906021045) (lf 95663149137964) (lf 139100906021045) (lf 139100906021045)) (node (lf 9445746397716005191840) (lf 1044957718224109576) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067569) (lf 747672312182259720) (lf 8658067569) (lf 8658067569))) (node (node (lf 6778363945) (lf 15033720928) (lf 6778363945) (lf 6778363945)) (node (lf 120410416455883) (lf 837768492375031860) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 1044940128051331110) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375405) (lf 882786895388934164) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3490145) (lf 7453331375972059414570) (lf 1613957)) (node (lf 63225878470707) (lf 5637472284) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 131955220676686) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 1004421476776607804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956873) (lf 1134996725959720976) (lf 1098997064119550008) (lf 9731956873)) (node (lf 1531963) (lf 100061195714600) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1135026961187029076) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1098993770618060882) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962132) (lf 1135014320159031342) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1581121) (lf 1008906378532012076) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 122605479067668) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 882780298319167496) (lf 17248952545) (lf 17248952545))) (node (node (lf 127005875364007) (lf 963883583041880142) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755205) (lf 8043744285419708792884) (lf 6241755205) (lf 6241755205)) (node (lf 15772246187) (lf 1004411579963850794) (lf 15772246187) (lf 15772246187)) (node (lf 3326265) (lf 846758101054357524) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1122313) (lf 3342697) (lf 8560262121186212380714) (lf 1122313)) (node (lf 8929061901273685835922) (lf 13690830876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 972885284470063172) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 123158389325852) (lf 8117513251714218213436) (lf 14161207443)) (node (lf 138001260109979) (lf 13825065000) (lf 138001260109979) (lf 138001260109979)) (node (lf 51132995575837) (lf 9150593986731289870426) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664395965) (lf 120959097733212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 1080971125167358006) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 14630469676) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 1004421474092253204) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 1008923977362178134) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 7896134305132256542774) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 1004406082942500914) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 9003056024455457079316) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 8560136018197622521894) (lf 155655)) (node (lf 7315234859) (lf 837748699420753936) (lf 7315234859) (lf 7315234859)) (node (lf 1513271053890732048) (lf 123158187999296) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7852679219) (lf 122608700391480) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 3424633) (lf 9003001997752602951730) (lf 13624270987)) (node (lf 134153036538004) (lf 981902372551442460) (lf 134153036538004) (lf 134153036538004)) (node (lf 12691900407449987498068) (lf 9298239989218691383372) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 108858899480639) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642899) (lf 138549404860456) (lf 9002956971651933814852) (lf 14429642899)) (node (lf 68723839311925) (lf 138546787287080) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 882780300131205128) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7748299118475156291592) (lf 2056431) (lf 2056431))) (node (node (lf 6509830161) (lf 1080969474624847936) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 6715425586424339398702) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 882796792805621798) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 7748380189865518874644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7748434245155675324458) (lf 7158066364012550996100)) (node (lf 16174817455) (lf 123154966773776) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 113263388508236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 14966161464) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 107759387836472) (lf 9731956871)) (node (lf 31339772813353) (lf 136347495268392) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439131) (lf 9150593980134220103758) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 1098989367538212938) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 123156241842220) (lf 9002956974950468698186) (lf 1269787)) (node (lf 138551351550138) (lf 837768490630152236) (lf 138551351550138) (lf 138551351550138)) (node (lf 876645) (lf 1098983321566609416) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 7231889363602151653384) (lf 8658034785) (lf 8658034785))) (node (node (lf 1315106070263562244) (lf 16644333688) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129207314800843) (lf 113261777895476) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 122606687453222) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408175) (lf 972858889278521364) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 846770195682263082) (lf 4764803079)) (node (lf 11289920815357093109778) (lf 105557411594268) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51133264076821) (lf 14630469716) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205941) (lf 105015977803836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715081) (lf 100066497314844) (lf 127550597431352) (lf 10805715081)) (node (lf 32439015923739) (lf 12482723880) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 1135043453861691476) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 990910671653404760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020038606868) (lf 927848737702264884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705568800) (lf 1008908577555300396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 990866690986672136) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583015338118) (lf 1008919579315667022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 837769591886659638) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 990896932791222314) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 8117450179329202356244) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 1044928579286925354) (lf 9740061023700435124228)) (node (lf 3557187605) (lf 14630469660) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 138553498501216) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1004423676336767044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 138549404860444) (lf 9002983988851651575868) (lf 1220629)) (node (lf 9224227824150620029082) (lf 15033172008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105180088500219139439820828) (lf 105012488036360) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1139548161054572732) (lf 1098999263142862940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826977) (lf 12483584058) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 16912449580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 1044940126843371540) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 882780301003620360) (lf 3375377) (lf 3375377))) (node (node (lf 58827026571307) (lf 1008926176385433690) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998018190) (lf 105565599039546) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 7231889380094826070054) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 7453367402570055188518) (lf 1204357)) (node (lf 1433647) (lf 9664036880) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 7896125303430559924288) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 115461539381304) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758505099) (lf 3219847) (lf 891816085010481208) (lf 13758505099)) (node (lf 65424633258023) (lf 1117015860944044060) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 1080977167783460942) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 1099000917913403462) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659209) (lf 102265520603180) (lf 990899677409542212) (lf 10134659209)) (node (lf 33538661785629) (lf 1135024762163740712) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321753) (lf 909801897895477256) (lf 6510321753) (lf 6510321753)) (node (lf 2023647) (lf 6936723444023752441864) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 13825761358) (lf 1843361) (lf 1843361)) (node (lf 50033081294923) (lf 837765193840148526) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 909832139229970470) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 9002776801278559600660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3195229) (lf 909820588183715882) (lf 4630585349)) (node (lf 16107700398) (lf 963849490866536464) (lf 16107700398) (lf 16107700398)) (node (lf 51133264076883) (lf 123158993305676) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305913909) (lf 882810542942093372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 972888576092618808) (lf 13892706443)) (node (lf 66524279136297) (lf 819754091852234792) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 9298276019115222040654) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1004421478253002834) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 138549404860460) (lf 8117540285406610391122) (lf 6107389979)) (node (lf 532543) (lf 98961684070444) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004393986301149204) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 8560054936911655288840) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239321546759) (lf 112163272949836) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058123378647646346) (lf 123157382692916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 1098959680723943444) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3424615) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 133602945179827) (lf 138546786959388) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 16912449620) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863540) (lf 891820491177246788) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422740499) (lf 1597468) (lf 882808888305942588) (lf 3422740499)) (node (lf 103916399648939) (lf 12885426216) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 9298140915524447191126) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852565098911132447113276) (lf 1044957723592818776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778273) (lf 864791194952532022) (lf 778273) (lf 778273)) (node (lf 565315) (lf 105558753935404) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 909832138022010900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 7231970428395444469768) (lf 3293443) (lf 3293443))) (node (node (lf 2751782921) (lf 1135020368882270286) (lf 2751782921) (lf 2751782921)) (node (lf 120960038027460) (lf 112162400469046) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623630630956) (lf 1044957720505810986) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 7969939277134040809492) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 97863783088178) (lf 9731907719)) (node (lf 3825639445) (lf 16912449564) (lf 3825639445) (lf 3825639445)) (node (lf 118211661586583) (lf 927853679062138956) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 107759388057668) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645083369476) (lf 107214463729704) (lf 9003056046445689634876) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 927853678659469352) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218701) (lf 127556167467103) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056863) (lf 127558314983528) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 102265520816186) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 1080977167783411756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 81371108990996) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7969903241739952013320) (lf 3277077) (lf 3277077))) (node (node (lf 58827831894059) (lf 1135026965952036954) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302231057) (lf 12482936890) (lf 5302231057) (lf 5302231057)) (node (lf 16040911023) (lf 990896933328093234) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 765703203366191142) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 891803992932794406) (lf 1204359)) (node (lf 11142328850567594819598) (lf 98965710602256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 9150512907644345892928) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 122610042732600) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159850840196) (lf 3441021) (lf 1044938474622779448) (lf 112159850840196)) (node (lf 135801968418983) (lf 100059182366760) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 8855401038958056620110) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 1004421477716131914) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942549) (lf 112161125400620) (lf 1098986069003436100) (lf 14563942549)) (node (lf 95509714830349899919687724) (lf 1135030259721961512) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123709890961569) (lf 1004418174752014344) (lf 123709890961569) (lf 123709890961569)) (node (lf 1827007) (lf 7748380183268449107976) (lf 1827007) (lf 1827007))) (node (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 123156980039726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 972882534013272102) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 7748434233061047418900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3318163) (lf 93465736577066) (lf 1122437)) (node (lf 16107700368) (lf 2953117724) (lf 16107700368) (lf 16107700368)) (node (lf 51132995625029) (lf 13825114190) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 945860937725395004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 1098993765584617528) (lf 7600842263877932630150)) (node (lf 66524816023593) (lf 837769590141796392) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1117010363385823316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 1044957723190165586) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 918841538044854318) (lf 1044953868054364248) (lf 14698111115)) (node (lf 1581247) (lf 837769590141796396) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 860285395295158292) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 6936777487219280986120) (lf 17249050817) (lf 17249050817))) (node (node (lf 10847144912193109426215) (lf 1008918479804039244) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6241755211) (lf 8855355988668131672116) (lf 6241755211) (lf 6241755211)) (node (lf 16040943819) (lf 882810541734133802) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 7748479269057321205780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 8560181056392919564330) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 1116994970222805020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 136353804124246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1004413780731969604) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 13086916636) (lf 8560181066288524214332) (lf 10403094675)) (node (lf 138001394393259) (lf 981890277923356712) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057741) (lf 9150666042126304673878) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067049149) (lf 1098997064119607384) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778263) (lf 981884785264377910) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 13690830892) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 8117414143935113560072) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 123158389325908) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 131953610063926) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623227781164) (lf 1099000916034355242) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3522881) (lf 9002956945263654748180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885902347) (lf 3539313) (lf 846774593728774194) (lf 2885902347)) (node (lf 7852171285) (lf 1008918473160097820) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002144061571222) (lf 963882476215369804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 1099000917779185732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 98966046916740) (lf 105564055535656) (lf 9002902928456405270596) (lf 98966046916740)) (node (lf 33539064504365) (lf 1117004865827602472) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944780) (lf 860278797419986952) (lf 138553297944780) (lf 138553297944780)) (node (lf 909407) (lf 134153237332076) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 1080966176089964602) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 138546787287084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 8560262102494514708488) (lf 3391773) (lf 3391773))) (node (node (lf 102816082649227) (lf 1135030262339436640) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096333) (lf 138550948364346) (lf 7584096333) (lf 7584096333)) (node (lf 70926084186217) (lf 105015306715186) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244363) (lf 846767993437749286) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 1098969576328593446) (lf 155653)) (node (lf 1053944578863022218) (lf 9663905808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513262256589733904) (lf 12885590080) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 140753663541480) (lf 122608163455032) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1400971) (lf 3342709) (lf 9002920932959310135346) (lf 1400971)) (node (lf 103366241173652) (lf 123151745450012) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426882133) (lf 9298122895628379537484) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 990900776048754758) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1499287) (lf 123156241842216) (lf 9002920942854914785348) (lf 1499287)) (node (lf 68723570860061) (lf 119852807913512) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 105012487716872) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 666607515399782408) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 13087801408) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1080987063388209196) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 122606687027238) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 747678905762365460) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1044926380263669798) (lf 1597579)) (node (lf 16040452263) (lf 9664364560) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 8855401031261475225664) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 127558314950712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 3408255) (lf 972885277557686328) (lf 3154255887)) (node (lf 1107989974220062870) (lf 5637505064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 9150566958536455831630) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968664) (lf 111063493083210) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 118757323341960) (lf 117658683621420) (lf 9003002008747719229510) (lf 118757323341960)) (node (lf 139101174472885) (lf 1008901980485435436) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564941984) (lf 105012488142856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 9002758780282980319240) (lf 8658067553) (lf 8658067553))) (node (node (lf 3557105669) (lf 15033983072) (lf 3557105669) (lf 3557105669)) (node (lf 129206509478091) (lf 105565196386356) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803301) (lf 1044957720237375526) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391789) (lf 891794094777892884) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7969840210036866383914) (lf 13221666949)) (node (lf 11289668611578937106450) (lf 123151745089564) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 64327135158293) (lf 136353267253326) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 1004423675799896124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715081) (lf 10939072540) (lf 1044956066809086008) (lf 10805715081)) (node (lf 33539064487979) (lf 1116992771199516712) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1080987063388209236) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 1098993765584724050) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875818004) (lf 878301994975412276) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705601592) (lf 1116992771199516716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 860290892853379092) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 909801896486043656) (lf 17248952513) (lf 17248952513))) (node (node (lf 127005875298439) (lf 981897979403911246) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315497029) (lf 8265123228703135580212) (lf 7315497029) (lf 7315497029)) (node (lf 1126030764498567338) (lf 909832139498405930) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359035) (lf 9002857866071852417044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 972870985248866346) (lf 22541129293831)) (node (lf 1482805) (lf 13825064988) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 138553095848026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 972885278027612228) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 131952334995484) (lf 9002956967253887303740) (lf 12013756563)) (node (lf 138001260044443) (lf 688168) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 120953527591004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 1135007172595253302) (lf 1319063) (lf 1319063)) (node (lf 11953940565911115702338) (lf 15033172012) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 990896931314827284) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 10920940896786378440712) (lf 1080981571400237142) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998051014) (lf 1135007169977679926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 1098959680724369428) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195219) (lf 846767996659007526) (lf 9518817189505810874372)) (node (lf 59927477723179) (lf 9664004112) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271053890715664) (lf 131954281152576) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 7986896947) (lf 122608834625592) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476885643) (lf 3449251) (lf 9003056040948131495986) (lf 11476885643)) (node (lf 1499191) (lf 1080981565829988380) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 963883575726997582) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775554793) (lf 108858899685446) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 138551552344104) (lf 8117540277710028996676) (lf 12282159239)) (node (lf 35738221912093) (lf 981902372551442472) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1004410478170505224) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415))) (node (node (lf 6510092321) (lf 1135012670153392192) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 6862999539014284247086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1004410480183771174) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 9002758786880050085908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3440987) (lf 9002812842170206535722) (lf 1089541)) (node (lf 16174669969) (lf 131951059927056) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 13690896460) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415221) (lf 134153237332024) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 1098986069003108408) (lf 11745239183)) (node (lf 66524279136309) (lf 138546786959400) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139083) (lf 9298167932724164952142) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 123158389325868) (lf 9003002010946742485066) (lf 1946378259)) (node (lf 138551150198964) (lf 864790088797028396) (lf 138551150198964) (lf 138551150198964)) (node (lf 942181) (lf 1098953083654496264) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 7305676339897124077576) (lf 8658034753) (lf 8658034753))) (node (node (lf 1315106070263595012) (lf 16644595832) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 120410416439435) (lf 12080283700) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093924) (lf 1098983323579875366) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440943) (lf 990873288056438804) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 7305793452179133595690) (lf 4765048839)) (node (lf 11289920815357227327506) (lf 360476) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327403610181) (lf 15033172052) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 103361341546556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 102265520603164) (lf 1099005860212703288) (lf 1204243)) (node (lf 67623924949035) (lf 102260219002920) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 8265123247394833252438) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419804) (lf 1004423677678944344) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164998020239958036) (lf 963877534721294388) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12953559201) (lf 1116994970222805036) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 1044909887320424456) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981061849222) (lf 1080977171206242382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980293) (lf 105565330604086) (lf 13758980293) (lf 13758980293)) (node (lf 62129722466349) (lf 990885382885965866) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 9002893894868871446548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972292462395396) (lf 3342701) (lf 9003056036550084984874) (lf 1188972292462395396)) (node (lf 7852171315) (lf 15033171996) (lf 7852171315) (lf 7852171315)) (node (lf 119311441649815) (lf 136355548954736) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 1044942872669577284) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 138551552344092) (lf 8560280145480326545468) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 16107044904) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977997) (lf 107764958093380) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609204125884) (lf 1099000919389798492) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269911) (lf 13087752250) (lf 1269911) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 112155823800364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1044916484390510612) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 9002893888271801679880) (lf 3490065) (lf 3490065))) (node (node (lf 32438613270539) (lf 1080983768276009050) (lf 32438613270539) (lf 32438613270539)) (node (lf 8781650092016033906830) (lf 8265006138411358617658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 909832140035276850) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 7305676356389798494246) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7748515307749944885286) (lf 1335429)) (node (lf 25841409253391) (lf 927820693310373904) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 9150503900445091135552) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 115455096930360) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758505093) (lf 3375485) (lf 909830483788398648) (lf 13758505093)) (node (lf 93696104730989123407855638) (lf 1135030259721961500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 1135020364117213262) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 945866978798223434) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563860629) (lf 105564055535660) (lf 9003002007648207601732) (lf 14563860629)) (node (lf 68723570810925) (lf 1008926169741606952) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 1004413776705437704) (lf 6510321697) (lf 6510321697)) (node (lf 2023615) (lf 7231871349203642138632) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 13826023502) (lf 12953329809) (lf 12953329809)) (node (lf 50033081278475) (lf 105564793733166) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 1004413778718703654) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 801722101290909716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3244381) (lf 972870983906426922) (lf 172037)) (node (lf 16107552912) (lf 1080943082922999824) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369477) (lf 131955086458956) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 882808887433527356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 111057922768952) (lf 11745222791)) (node (lf 35737953542185) (lf 837768490630152232) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855771) (lf 981902372551442516) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 990907373118521426) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 878300895061114926) (lf 9002984000946279481426) (lf 12550627475)) (node (lf 516155) (lf 1008905279020367916) (lf 516155) (lf 516155)) (node (lf 13060808272824844976194) (lf 860280997248581652) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050873) (lf 765686710691774472) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540153895) (lf 963882483530252364) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478159274122) (lf 131953475846196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 105014769418282) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 7231970434992514236436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3506535) (lf 882798992701292586) (lf 13355786375)) (node (lf 102816485367955) (lf 12080021532) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995510293) (lf 119861129461846) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 891820484734795844) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570453523) (lf 113260637044764) (lf 9002893916859104002108) (lf 5570453523)) (node (lf 103916399648923) (lf 918839882200645672) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 8855446079352376918102) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 118754504335448) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 13087719478) (lf 221207) (lf 221207)) (node (lf 581699) (lf 1008911876090232876) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 909808494965243924) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7453331357280361742344) (lf 3318163) (lf 3318163))) (node (node (lf 7046766631) (lf 119857706909780) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 113261912113206) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 93465736896554) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 8117513229723985657876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9731907717) (lf 3457393) (lf 1098976173398360114) (lf 9731907717)) (node (lf 7852204085) (lf 112155823800348) (lf 7852204085) (lf 7852204085)) (node (lf 135804116066455) (lf 8265069198701746569292) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 122608700719172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645553156100) (lf 100066497314856) (lf 1098981670956924988) (lf 10182981059645553156100)) (node (lf 35738222026797) (lf 112155823800360) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520908) (lf 12818677855) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007735) (lf 1099005865245966440) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 981891933633462330) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 1135020364117164076) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986815079) (lf 122605479493652) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 8560199052099731406856) (lf 3293461) (lf 3293461))) (node (node (lf 10994736881380318609451) (lf 1080987066810892384) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7584096335) (lf 123157785346106) (lf 7584096335) (lf 7584096335)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 801731996895559718) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 909818391442309158) (lf 1335431)) (node (lf 11745452199) (lf 102264245534736) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 9298086860234290741312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 120959097602104) (lf 16577880243) (lf 16577880243))) (node (node (lf 13691388042) (lf 3506557) (lf 103361341259832) (lf 13691388042)) (node (lf 135801968418967) (lf 102258474057768) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 9150548944137946316878) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 990902975072010314) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14563844233) (lf 112163272884268) (lf 909835983628353606) (lf 14563844233)) (node (lf 95509714816837451367415836) (lf 1117024657037197352) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345474209) (lf 972852292678778888) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445859000902036996286) (lf 7969741112153366380552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 6863008549512073887796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 1004421475300212774) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424553) (lf 801722104780570644) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 1098971775351849002) (lf 10000343173)) (node (lf 1466419) (lf 105557411561500) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 117661569302606) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 945859282216828988) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 990910671452045368) (lf 1187857)) (node (lf 11511056563710617616424) (lf 864791188308672552) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956933029675162) (lf 1135024762163740756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 115455969452114) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 1098997064119713880) (lf 14698373275)) (node (lf 1564859) (lf 864791188308672556) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 7748434226463977652232) (lf 17249018097) (lf 17249018097))) (node (node (lf 10847144907794660253702) (lf 1080976071694614604) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315497035) (lf 9298077846437966217268) (lf 7315497035) (lf 7315497035)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 7969840197942238478356) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 891806191956049962) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 12885426204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 138552827412566) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 945863686705791044) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 119857706909724) (lf 891816087560699964) (lf 12013707411)) (node (lf 138001394393243) (lf 1116998268757737512) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555702301) (lf 9298239994716249522262) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719069) (lf 1044956072647655516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 516111) (lf 1008906383028650038) (lf 516111) (lf 516111)) (node (lf 1630403) (lf 13825065004) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 1004418175557320724) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 8560136001704948105224) (lf 3211529) (lf 3211529))) (node (node (lf 3825541129) (lf 131954482479188) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 136351656640566) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 105015306289202) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 8117540251321749930004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 3178869) (lf 9002857882564526833714) (lf 5033517067)) (node (lf 103915996995733) (lf 113255335444508) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 981896874993287244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 909835982755938374) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237015) (lf 1335336) (lf 7748542345840383574084) (lf 1237015)) (node (lf 33539064504349) (lf 1135019264605519912) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295948) (lf 1004393985495842824) (lf 138553499295948) (lf 138553499295948)) (node (lf 115457138689183988937637950) (lf 134148204101727) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 1080971125435793466) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 1117010363385823276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118569510) (lf 860280998456541222) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440925) (lf 972852293551194120) (lf 3440925) (lf 3440925))) (node (node (lf 129205167055019) (lf 1135030264486920288) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510190609) (lf 1116994970223018042) (lf 6510190609) (lf 6510190609)) (node (lf 7584194665) (lf 122607492759602) (lf 7584194665) (lf 7584194665)) (node (lf 3342667) (lf 882796790993584166) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 7748479278952925855782) (lf 548869)) (node (lf 8633913991695749628042) (lf 79167790317584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052682756112) (lf 117660629778496) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 1990771) (lf 107764957872184) (lf 1990771) (lf 1990771))) (node (node (lf 1663115) (lf 3252619) (lf 9002956961756329164850) (lf 1663115)) (node (lf 134153036538034) (lf 136347495596060) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769431) (lf 8265123241897275113548) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 1004423676470984774) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1761431) (lf 131952334995496) (lf 7969939303522319876164) (lf 1761431)) (node (lf 35738221977645) (lf 123151745450024) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 122604673761288) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 6509830173) (lf 927847087293972544) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 1117015860944044076) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 860290894061338662) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 6936723450620822208532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3342681) (lf 6936777505910978658346) (lf 1335443)) (node (lf 8781505959233624260750) (lf 117657408552976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 8265123235300205346880) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 12818677816) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 3506559) (lf 990899676335603768) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 123151745122344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 9298140911126400680014) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 111057922941002) (lf 2056315) (lf 2056315))) (node (node (lf 118757994446984) (lf 119857706909740) (lf 1044943972449714246) (lf 118757994446984)) (node (lf 105565801365684) (lf 1116988373152940076) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564909216) (lf 74774039224328) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067521) (lf 765686707202113544) (lf 8658067521) (lf 8658067521))) (node (node (lf 1315106070263595048) (lf 16107462768) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 113813212455051) (lf 864790090139303988) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 105014501408806) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522861) (lf 909808493555810324) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3539297) (lf 8117414162626811232298) (lf 1105927)) (node (lf 11289920815357227335731) (lf 138546786926620) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51133264076869) (lf 138552290541646) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 1044940129527726140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187977) (lf 10939105308) (lf 120953527566392) (lf 1187977)) (node (lf 67624059232307) (lf 1135007169977434152) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555817037) (lf 1117015860944044116) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366077) (lf 1099000918718709842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 837768497676632116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 12482723884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1004406080929234964) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 945830694041878536) (lf 17248821441) (lf 17248821441))) (node (node (lf 819750800901554310) (lf 981897981551394894) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315628109) (lf 9298140896832749518900) (lf 7315628109) (lf 7315628109)) (node (lf 62129722712109) (lf 909820589593149482) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391803) (lf 7748515297854340235284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3195245) (lf 9002983978956046925866) (lf 9740061023700435124228)) (node (lf 3825639475) (lf 688156) (lf 3825639475) (lf 3825639475)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 1004421477313478724) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 131954482479132) (lf 8560262131081817030716) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 14362001448) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 9298240000213807661152) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975676) (lf 122610311331932) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 11953868503918561476612) (lf 16107044908) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 958565) (lf 990873288258060308) (lf 958565) (lf 958565)) (node (lf 3358987) (lf 7748515291257270468616) (lf 3358987) (lf 3358987))) (node (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 8043744286519220420662) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 765703199876530214) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 9002857875967457067046) (lf 1106053)) (node (lf 7315365933) (lf 79170474672144) (lf 7315365933) (lf 7315365933)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 111063492804664) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 3539321) (lf 1098976173398786098) (lf 13624369291)) (node (lf 31339772796967) (lf 1008926169741606940) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956297302) (lf 981897974504915022) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775554777) (lf 122608834936902) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642887) (lf 98966985670700) (lf 972885278900027460) (lf 14429642887)) (node (lf 68723839311917) (lf 1008923970718318632) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 891787499385962504) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 6272640657369000624136) (lf 2056383) (lf 2056383))) (node (node (lf 1319057) (lf 13691543628) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 810743596075876398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 891817740720455718) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 765693304271880212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 846770192461004842) (lf 1409359877)) (node (lf 16174817425) (lf 136349106503696) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 117661435084876) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 134148203995192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 10939924496) (lf 972886377069330488) (lf 13892722831)) (node (lf 35737953558569) (lf 11677319208) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 9150666037728258162766) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 972892981051457618) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 131952334995500) (lf 1044946171472969802) (lf 3959660571)) (node (lf 138551351550132) (lf 12080021548) (lf 138551351550132) (lf 138551351550132)) (node (lf 876647) (lf 1099000913752653832) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 7453250292487068925960) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 117659824472116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 1098969576328912934) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457327) (lf 1044916484390191124) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 7969876238833885413418) (lf 9597689991)) (node (lf 102816619602099) (lf 123151745122332) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 16107044948) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 1098983325056270396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 105564055535644) (lf 134148204101688) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 1080966172666970152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 8855419057754612645974) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 1044953873624399960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 1135006073083625524) (lf 270363) (lf 270363)) (node (lf 17248559293) (lf 12885426220) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 891817739512496148) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 74774038904840) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738507) (lf 7527136373262611120182) (lf 14832738507) (lf 14832738507)) (node (lf 68726792233005) (lf 1004423674591936554) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 9002902902068126203924) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188972292932182022) (lf 3285391) (lf 846774590507515954) (lf 1188972292932182022)) (node (lf 64324987412501) (lf 16107044892) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 138554572243056) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1044957722250641476) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 10939105320) (lf 990895279363031100) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 16643981352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 111063492976714) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 127556167499880) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 927843788759089210) (lf 1269903) (lf 1269903)) (node (lf 125358017388738) (lf 1008918473160097836) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547845) (lf 1044957719029415956) (lf 16443547845) (lf 16443547845)) (node (lf 3424531) (lf 7969885227341442498568) (lf 3424531) (lf 3424531))) (node (node (lf 58827831877675) (lf 1080983770423492698) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510207053) (lf 9150449853951027707962) (lf 6510207053) (lf 6510207053)) (node (lf 16040943791) (lf 1004418177570586674) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 7453250308979743342630) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 882796793678037030) (lf 1597573)) (node (lf 61026049810471) (lf 1008885487811002384) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 927847081992372288) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 122609640030264) (lf 16443662547) (lf 16443662547))) (node (node (lf 9664807044) (lf 3391869) (lf 972880879511109688) (lf 9664807044)) (node (lf 93696104730989123407757334) (lf 1135043453861691420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 8043744299713359953998) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 1004418179181199434) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563860617) (lf 1335340) (lf 1044942872938086468) (lf 14563860617)) (node (lf 68723570810909) (lf 1080987063388209192) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095537184) (lf 945860934235734024) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 7305658325498614562824) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 1335380) (lf 15100813457) (lf 15100813457)) (node (lf 58829174300683) (lf 112161863598126) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860044900) (lf 945860936248999974) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 6936777493816350752788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 990885382684344362) (lf 4630683653)) (node (lf 131954281660560) (lf 9150548910053085855760) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610195) (lf 136353133035596) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 1004410481660166204) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 107212048072720) (lf 972892974139195448) (lf 13892706439)) (node (lf 66524816023605) (lf 864790088797028392) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 1008923970718318676) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 1004423677276291154) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 11678277678) (lf 9003002015344788996178) (lf 14698111123)) (node (lf 516151) (lf 1080962874132037676) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 765693306889125908) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 9002776794681489833992) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 981896882039767116) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 136351522422836) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 122606955462698) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 7305757411287486660628) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3539303) (lf 9002893906963499352106) (lf 11208351879)) (node (lf 102816619585683) (lf 12482723868) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 123159664394326) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 1004411581708681284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 82814444134824463330082835) (lf 113262784528412) (lf 7453376421863937851452) (lf 82814444134824463330082835)) (node (lf 138001394393267) (lf 105558753935400) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057749) (lf 9150593984532266614870) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 122610042896472) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 918841538581725238) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1116998268757737516) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1004413777510744084) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 7748479262460251439112) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174537) (lf 119859854393428) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214727) (lf 12214501430) (lf 5302214727) (lf 5302214727)) (node (lf 110016824881924623630434348) (lf 1098983323848310826) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 8560235087493820203028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 8117414167024857743410) (lf 79174032212100)) (node (lf 4094074901) (lf 963882476215304220) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 9150512914241415659596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 107214597963816) (lf 8117459212916736180292) (lf 12147925139)) (node (lf 35738222026781) (lf 1008918473160097832) (lf 35738222026781) (lf 35738222026781)) (node (lf 123160135155916) (lf 134153237332063) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007711) (lf 1099005860212703327) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 1008908582051905594) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 123151745450028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1098983322371915796) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 909801898767892488) (lf 3326229) (lf 3326229))) (node (node (lf 10994736874783114616842) (lf 1080987068958376032) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510206993) (lf 131953878499386) (lf 6510206993) (lf 6510206993)) (node (lf 8855513644349823500462) (lf 1044940128856637490) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 6936777503711955402790) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 9002956955159259398182) (lf 1597575)) (node (lf 11745452175) (lf 105562780467216) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 1116998268757901376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 120952655151160) (lf 16846315731) (lf 16846315731))) (node (node (lf 13691338884) (lf 3539325) (lf 1098981670956531768) (lf 13691338884)) (node (lf 855784546461073558) (lf 105557411594280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 67626206978123) (lf 9298122896727891165262) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284696) (lf 1004423676739420234) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563942537) (lf 113260637044780) (lf 8117513257211776352326) (lf 14563942537)) (node (lf 106115557187765) (lf 819750793317302316) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564942040) (lf 990866691188293640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 8117315064743311228936) (lf 2105473) (lf 2105473))) (node (node (lf 1466531) (lf 14631067738) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 7084369478396991160372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044840) (lf 990896932522786854) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162411) (lf 9002812830075578630164) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7231970447087142141994) (lf 13221568645)) (node (lf 32439284441139) (lf 327708) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 119860592590926) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 1004418178241675324) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971784712) (lf 1008913528579162128) (lf 1044953867785797688) (lf 1224996691971784712)) (node (lf 11511308765289750364200) (lf 12214255656) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029609626) (lf 1008926169741606996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 122609640243282) (lf 16846119099) (lf 16846119099))) (node (node (lf 981886983751221386) (lf 1008913530592428078) (lf 1099005860212736104) (lf 981886983751221386)) (node (lf 1564855) (lf 12214255660) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 105013293023252) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 9002812823478508863496) (lf 17249018081) (lf 17249018081))) (node (node (lf 10847144912192706764806) (lf 1135019269370642508) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710789) (lf 8265069185507607035956) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8117414150532183326740) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 8560199070791429079082) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1008911876090232860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 123159932829786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 945863680263340100) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 119859854393372) (lf 8560199080687033729084) (lf 14161191059)) (node (lf 102816351084699) (lf 1135012667535654952) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 9298276023513268551766) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 1044956066809110620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778255) (lf 1008913531129298998) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 688172) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 972882532805312532) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 846751503984590856) (lf 3227913) (lf 3227913))) (node (node (lf 7046897705) (lf 138551552344148) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 7896125297933001785398) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 122607492333618) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 9002983966861419020308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9814001136677396004875) (lf 3195253) (lf 9002893911361545863218) (lf 9814001136677396004875)) (node (lf 134702859460787) (lf 963883575726948380) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798001593970114710) (lf 1008918473160163404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 1004413780866187334) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 1597480) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 68723570860085) (lf 1008919572671741992) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 860280996443275272) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 134155384815724) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 1135009371618508858) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1008926169741606956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 860285396503117862) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 8560280116893024223240) (lf 3473693) (lf 3473693))) (node (node (lf 837765199679471754) (lf 1117024662070427760) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583932433) (lf 9298167921729048674362) (lf 7583932433) (lf 7583932433)) (node (lf 13577380161132323242088) (lf 1098983324385181746) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178833) (lf 972868784883171366) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p30415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ca1a4c725066606341878348a3c71c9c1a351e186a60f142b08368a3bf157c0188796a3bb157c36385d8a3b717dc39a871ca3b30d74287850d071d47563a391d4a3af01f40fb47b391221eca8eac5090332149a7fec1dd03a63ff2094c5670ac6446a092c12502ca04a28e9c0e908610a5619b8294a3a300cc1b48069239f095c3f05195866646528e6c03306d1072e0cd805f044a072a1d7c087075d46e63e987a991461ea28dbc83f0ef722643bd51b5832246ce08381268bef1ac43578552814316ec2fb409d813a004405051af8336072a1d8c08707612f460cd8bd0a34704c425246ed8a1e02e4376519f810e0eca8cec7d9108721144215197866e0abc8cac18d069545de02080db005545ae0828191024d430e19e86bd216f179438e50718a160cf435f871c86e701141b94fab8c4603a412f48698a6a46d42ec479f8aba06aa3aec57b009a0e023aac1d30e9f06a403586298f1a095e449875c843f155412b90bf0ada429401c8755043e1d3c0d6421f8aaa095c85f90c10ad6430c2b690a500721d543cb90970c5214fc29e85391c32386c105919722d646bc81a8fff04060b640e9821f1e9200ec8d391768f2f09e410781ac8eab095c85f856d214a43041e28257217e1e4c3aa87e70ada42941a980390aaa0da23a7c257217e15ac861826504f609b47d590710e9703748a3462984ae42fc2b690a5007215ac86190c10aaa14fc29c81a90356082c8cb919e84af46747a481e1006246e485982572186155486085b50e9606a4314878f212e1d3c3638869077a17623a5d0c1233a3d243cf8fff009215e40f080310a7e14e41059197206a468c101878b04261d2c3cb81bc8c5346747a4879f1ffe01242bc859303c2095c3508031237242cc86185550a7e14ec0d4878b0e961e5c42481bf23660a3430590b720e2097c1318323155618a455650bd809601b23cfd19d1e9207840188555236e43048b581a90f1e1d3c434878b0e961e7c8dc90b30b6a095c8619195206a01f40fc82c3239a1b0c36286c7217a425c02183d109fa028419581970e8e176a8e6c5b5239717f42e95195a36e43048dc90b30a7e14e410e9195040545ae29f85390416465c8b590348d4b1ad438e46a18d4a1c0435051c98e6e1b928dcc087237242941e68043013d471e043809ea38b46a43c751c38d661b928e0c3c5218146fe0f081a8a37b1f8c2fe874f10d217528ddc7eb0fbd46e61b191b784ae164c2b8519da182469412b85930ae246548ce51b590ca224442451958b6a0ef48ca519da33a46928d9c3570b6a14d285bc6090c1642dc0749070a35f14fc29c820b235d46c62da85d4a34b00ec8d251af840a40d28d6c3690bb246ae3f191a9910e21a28d3c0c5012d46960638096a347095c86185550a7e14e486081d5035206ac105919f841e09b48cf9034a34309e4363863ca33715dc408c5fd0b35095e860919b102215bc85280390aaa14fc29b8e191c3646840d681a904ca07540f08fff1e92014c0e681cb0446468c7d5826b04ee41c484b8299007614fc29e802b04ae048c0c88326a34714fc29e803d0056046406d51a1902215bc85280392182155429f853d0a72082c1079035212e080c102821d05a63ffc83881d5035609ac7d58041012e454c0c780c7024d467e102909705a641c2408c56f214a00e41a990c10aaa467c1b490c1232e01e400c856f214a00e42aa853f0a6e1f7c3f3874b0eaa1e7c3c981a903aa3ffc0e5821d0426204481a519f877e467604390b2a3371e4c3aa87e70ade429401c83530aaa0f141b451998ce6044415147f78fee22443ef5195a182465c2b690bf0aaa14dc03c83570bfa46542ea91610739465e105808520694656012801907aa0f5c1c590aea32700640088076a3230464089817ea31f159401b845906d946362a7853b06ef0f441bb518b8ace09ec0d651898ce6044423d51878f221dce4378772a30b1a34349871ca303021404b45db8a12149a003c3bd000d175e34886990e3914ae1af918087b7176c29585d687b30f641ed911ca30716d41e085d8a303170c04883b0a2ff02148b5c21d0405036e06d80d902fd45968b587968ddb17d41f4437186b60dc2375c6eb0dfe1bb28a8c19f05024542003c007000645928bec60b049145ee0828120a2f3143c1f45177a2a605fa3f9c83b0fe545d610e8234a2e717e42d5517191221fda8b7c35b06ed1fae3a587eaa2db1fac8b5c89110b1457e1ad915ea2d322443cf51678fda1fe2408c5b703ed1f0e083817e8eb31d643e147518ea2204242dc007000215dc1bf474d8e9a216a3dac7510f691fb63a687eca2cb16d41ce516386b60dd28b0c7f7112221923ccc8930f31457e2b78376a2bb037407d515b91221e5a8acc0df01f5455e085810f0055455608681090055454e081810100552f4602f81cc95bb142c1d183e882bb05740ab86ab05a21b44562c7c51146225232cc3330691194e32c853b0ca52af655e82b705520ad45624abd957a2f441558adc957b0ab415c8abca2a3037430c825ea29f1c14381835d06be0fb283ed151229e09d4133907ca2a309c48a8514fa29e454613c826920e9453e837826d213d288661984011441453663383fd1459452e1fd83f11881452602b805b02fd450e0219142a28f010407d514586a6113c1b35143879a0dda8a0c18d068d) (ReplayFast.packedGroup 6 0x47aa44bc5672341224e281923c912300cc901488d8d6242da443c50923cd220619991e290ef0d4c8fd487586a64732437c5b923ad215e28191a290ab00d48c548458e66465a41dc03b234d0e860ce917e86970ccc1a54219867208621c0c35707410dee1aa837a866f0d541c04297866e0a5a10dc33904350e761ab839c905f0ccc8a0434786660d1a1a2c33306890da61a983688fbb00dc8a2436586a60d921b6c35306d90df61aa837c86ff0d541bf441b86b2106a210c359084110761ac841c894b140c25247db8fba1f6a3dfc7dd0f7d1e9e3ee87a682c321140b040d7908a035a3c0c8450f011f46422882e8edb21143b6400d8fa200323cac7d10f291d963e887648f6f1f443db475390761d4a41cc83b1071201e41d880690a721dc43a47af90ee1eba424c88d10911d9e44687669037223440d48519132225a415c89910551f1e44c87c68f4b22643d2484b9146212a3b4c8a30ed11d5e45187569053228c41447c591461f123dcc8a30f71213e4378880906f21bc41b482590de20923e7c86f0f9d1f0643787c0906b221c41a4803910e200a3fdc8870ff5208644988209003224c400477191221dc23a4c8910e91202e448880a8dfb229437e484d914e1bf2425c8a10df915f642b857c9093214c2be479790aa15f229ac84f0a691e2642685348f0b212c29a4771909214d23b7c8510a6905863c481608ed31e140b040d78ee2035a3b3c76f01ad01fe3b4807e8eaf1d9c03f400d8eae00323a9c75300191d263a4800c8abf157c3cb42cf866a0b3a168c33505a1128e28184a288bf141422f44638a0a118a230c50508c11196282846487370d5c1cd439f86ae0e7a1ccc3570731107e1ac841e8a2f140428b5015831a405291cc33d24710dd61ad83748a4f1424293521b8676486a911c19b24450dde1ad8376a3fb14348fe4bef833a2fba90ec33d243948961b09224a32b1ccc8ca43af86be0eba8e9c62323a5467e1af919ea31f0d4c8c743b186be0ec23aec3550eb94636021918c86e70d6c1b952578ada458a113c341044d0fb628783ec83ff06740ff4203833a080a100c19d0401450e1af91428973142c25c436f86b60dba1dac35f07690f9e28783e687cb143c1f243eb8a1e0faa150c33f05410a9619f82a4854f0cfc153442986c210a2177c33d05dd0ba619e82e885cf0cf417341cd833607320e4c19b0391073e0cd81ce840b0674102425b833e096a12fc19f04bd10c61b0843088570d8421541c78336071a1c6c35d071911fe286847e88fb143423e447b8a1a11ea14fc33f053d0a8e19f82a284c7067c131425d833e0972130c19f04c1081e0ce8206871f0d741c7438b86ba0e2a1c3c35d070d0e261ae838887670d7c1d9442f86c210ba23bc50d08ed11e6286847886a30cec1a845238a12148a92ac5e915b9130628584c0897b142c25e44bb8a1612ea25fc50b097d148628485208a3f142428f45258a121492925c35d249548861b09220a417067490551898a1a46227d5c19f1f55466619f9198a2bf01148af41cb8b1e072a3c3c78702c1494e0688a5a8eeb20ec3ba80f28f3b22343ce481d8f7a211440e47bb911a1eea441c8830c75494631d901986d6220e3f388829f133e2480c524f80ae02c48d7524d8b1a161434e524b80be163c1c740b1816a02c4015436b86a60daa923c545003e46ba883c33f0cd2041415150158a021ccc28b4f8b9f1610dc228844d1f8d3f4e17b92469f173e2c22284411f913e2e7e98459220d10b61b0842c9f133e247c5845920293e2622284411f114926186924789b248b2922c12f028d490e2229108a4831cac282923d082220a441588a3113220f440c91eb02a2118a91fc72b09122b640c38847028a1e0e3ee8782a45b0634916523d82661ab420884a2a477063c09052398d6a0ba2587c489090a2c3a1bac03f06e948de2868509093148d62c285aca467179c2f28552a4630cfc082829e95b72104445c88d11152b66280818709b2145a56bcad715b2104456d522f8b0a16a28f7c2250c0208ca80fcfcd222210e48854b4d9fc24454221913694c31c0438486e494b70d4c01b80f323de0daa216c623085929465a68a6114b60bd452850199f1a407c2219018a1cb35ec76384431cf543567e290e508864352216c0e9085948b628087330a2e467432c4bef86be170c2a94b4d97de2d5c17b8b4ca45701048c0437780860dda175c33d05d548a60b1816d02411e863e887a0a44f05ac0bc8120a44b037c217522380a60732910c50b0a1a10a260fc58d0b121c725f7c301061a2fba5feca8717fa0bdc60f521f86c2037c216521d8d6a0baa85bc737216d486e39d8350a4330d84216521790c21d8e41d8762a42b063c0935213820a0a92908c35d0b060e2a87dd0fb07ae4412907c19b0b0a0722906c33b03220c941a842ed867a0bb2905c5c301220812904c7210c621b3a903c55b0b3948162f985ef0aa50d9e1a983668a4f1d0c29352038ab60daa900c7090dfe1a8a8ffc7230d9d47f6083847aa3f715841b647e790761f9a8fcc16302da049a8fbd18701e547d641d8774a3e7180c300871ca3e31b8c32951ef8fd21dde3e887768d8315042a186c097a3163c5e851ed81da051a8f5c4890a2d0fa628480af07d147a619d874703320d428f3c7470a4947962f08339014a0862439c8971132)) (q (ReplayFast.packedGroup 6 0x361c6454171876e369c2b193391b0e05c48b888651afa17620b8d3591b122e2c6d3933902e236b438783cd097e364c0188cfb00060edc6cf8d7f1a620e7c24e8d97244a14ec1ba4b8b9b4e4d646c48dad1b3e2e2c13283cd1b26361c9b48d7da67e082c6be53698ac606b48e291829b0f36b46cf8d7f1a622e2c36286cb1b0d4d9e00c8098a6c70d0419d8230a6b336b46cf936326cd36b65c5826526b24db46c48569007206b43c987e726d20da26c3cd87050636b29b4d36d1b124da46bf8d310772364c02091c6a6db4da46bf8d3126d701141b85369a6d20f446c45369876e4d9e9ac8b8b04ca4d5e2b48039035a4d3e3c987e706d1360e2bb837a9aff35fc6c18dad08b236249a78da7267214e422b8d9f26b24d5c9a68da30f1e46a42228d970ace17f42ea83b7077a364c9a9c4a7233d4d3e6bf8d831b5a11646c4845726a5360e6bf80eb02ee05a46c18d9f08aa36242b783750241360e6c1856f1b12369c9ab87930fce00d48f04d9b88ce363e02a838c9b07360c6cd93570f1a1d346bf80eb17164d746c485690886365c30b9349050a1b8c9a7864f1b4619dc0ef93371b1e119c90c801b071a15cc2ce536580fa16e41cf4d9b9afe366c227935d1b1135fe6bf8035171609948fb9357a6b200d45c5826526ae06b29b1c3c91b4d4d8619e833b26bf1b8c195535d8ade0dda996c34106764cb29adc17702d204829acd33f1afa082c6d353578ac6369a9aac3c50bb14d4e1bb8d9ea6a3010c8b1534f8ad6113c2218d9b1b2e1a5c30b864ea69b15b41bb4d7f81a2033c6cb93491afd4d2e01a80f2a6930cf419f934781d2188c13153458ada0dba9a1d1a90bb14ce62db93391af94d060638230a67f0cf41a09330a67b047434f533b8c32097299cc33d068216cc2da82070122364a40ec81d25ed461e079918703554c9e2b6817702d24c9a99bc577240d4cd6233921ea643119c98fc58307192e2e9908d7f263e2e2a999c1ad0c76213c3c85321867a0cec5c58269064e361a5c5c33f06824c845c5833d173a2ca40f48d7d266302140ff532f8ade0dd2996c60504654cae2b69329808a458a11cc0bd04714c9e8b19323008a0482991c56d06e94c866c1932106764c8c1578ba4a64b185c912532395724c8698f8d7f04ce360a98fc33d067e097496886191a6209ec6d6531d80a6071a98dc30b11014c6619a86ab10954c5e98b8a23944631041fc8a2a944710041fa8a22a62f28b462183f718cd4c5693f81a8884f150c1c5842708fd1876310861ca6271aac368531183060522987c74324254c360cb8526a61705b42605309806207742b38275260f01b4982c62903554c0e09e86bf097946b639291aca6031cfc34f40a9815202ac01552ff80ea01cc01552fd83264a9e39c92a6859f04bc35582cea5f7066444352f9832e176a97bc66101fe0a5a94ac31903d24a5297ac4df02914bce26f8b0a90a74554015825105451dfe429877ea2ef02140ce9176a5e331b41fa8c44a5df0fd453752ed830e04c4265924fa49e145a975d2eb219619f489f52eb8cf219fc86752e9822211fa073c65d0d09038e07380e302fd4b9e5178c6d07f23112958c2030bda4ac2972c5f501720faa14ac0ff05294b8e2008c68a4a306340f482f50d5a04cc92882d10f8f1f1c3ea52e1a372086296fc18d24a149ce3569272a5bb31a451783f718894b6e1f783fd14454b6630c86548b6304c426891ec8b5f16bc29b85b0a5af00ec04b52d58b820812969c6a90da14b4606e825aa59f044423e52cd820e11f28d6c517235a1b3a0aec1e902b94b2e1b0835f09750a563308294a5930e8c96252c784da0b3a962c6ff0e0612fc961c16f22f14b0693a8148a57f1e043e652bd8262128a95dc16f097d4ae63a68784a56f1d343f04051807a014401552b5807e0dc2959c30d25494ac62e19178a55f162c1c652638d66498a956c77b02914aae29c85490ca94aa62b58654a54f13cc29252a58cb20524951c7810fb108e62fc8238a54349fc1b5529f820e11fa949c12f060a4a4a94ec17f0532089a30ec61d0e394a6e2f18218a533167494bc74d0f19499e1889266a3cb079c8f25295825e4a4e35582d0a5231d0c292528f8ade458a3e1c50d0f854a36393928b8cb21b44944c8510fa94a1e24991b2a50b1d34433528380860dc2940c73909e6484a93fc7950fd112960ba812087271ab41c984a4a4fb1afc26044658cc203fc232527b820a0a8a93cc041013149de3bd8786a4eb1e0c44f527382661292938c58524df014c8d7526d82ea048a3dec7810f7949ae2f58604a4d316148d752678e4e1962932c58f0719498e1d184bea4c347142ec525f8326149292ec3a30dd9057635586d102ba22543d48218a4b7061492cc7310cb149463998658a49f46dc0a45241815e495291fc56b0b5948f6097814890f71f6c43d5213832e1492901c11502fd47ee0288076a3d704c435484110945479e2f1821aa3c715b42c185aca3af1d443f251d18d52128a8e6c175024d46b6428883ea34f064c2ed51a3909620f2028c04f00a205fa3a9c7530edd1e9e3d3889e82c3058442651a18bd20faa8cbc56524a1462e2f48604a2ff003c00d80faa28b010404b514186a646b285bc65d2481407e26c923e914f0cfc90948a586a647423aac0310ea9228e0cd924e91433e2c80f48998e56) (ReplayFast.packedGroup 6 0x9ac59687930fce392c07783c510ed03be077933f1b7103be6a28e4b007215a46f0826b165a1e3c8d4820b0b6e4d54361828508b2393c2218e3b0c2e00e42b4826b165a1e443e081710cae194c2b586771c8e380c0ea80ee828305c419e833f06822e845d18b8f048606e203dc1eb03e601ec0f58de504d205c419e833f06824cfc55a8dba81df0a3c15f407b9a9200d46f2826919da39c42b1820f165a1e2c3c987910f1e45a43d991f5235205043e780cf02e20b142db807b048a07d40d880ee82834cfc6dd407b819e05c419882c50b6e07d40fc824b06360c7412285d3042e085403d860d0c1e1cc40a0829102c107ce1428b2a81df099419e833b03e603ba596c3410676225a595c33d16562cb469d826917460b147614b2d867a0cec13b8ba3174e0bd45994b2b9656377469d84591bfe113c6f882770ad200e40b881d103561e3c3c691a90e9a2cb41048d9f0d8637ec2db93549b3f05c432986770d2e37dc6fd8b9d8af217f42cc4b2da67e36ca595c171067a0cfc19d8269173a2cac1478e2c965715a401c833d0676367c713820f0b6a0efc0d6878f2352176459582f91659367e6da8d9f1c1d3b0e99f8d34973b09a40b8833d067e0d0455a4b8d8fb6223a55ac2c5171a2e740d88ab49d5f0f3c9a94e41879221da716cb9d173e0bd45944e138fd21ddc0794da3876e027a695c7e7078a0db20f5c1eb0ad2345e2b18e7083d707ac9b14d0580262ff6010809a959316dc2ea47558a8614ec2d6423986da46ac2ea41f386222b220f5c1f303d64d240b88bfd03a208e46ac8d2b067a0cfc30c825d04fe351405e81711ae2083c0638cf900921d5211cc17117fa074405e81f300724d2413981ab0f2647d43b182391a0a368c22180c71a2d368e6d181710072074413991869b4703349ba4d05a6921164063937d1a2d2ff60f981eb1a0a34fc01c9349067a0cfc709844317fa38b430c825d04ca06ac3c987e706da0f147134bfd84f62ff40d54d2b9aee110405e8171018e33e402493709a0b05c40e980c71a0907ce0f58d4903e64d8a5fec44501a247da0f9c0bd047a07cc01a81711c0e07440d587930ec608e40638d088473012403341f384ca09ec6d141eb83d605c419e833f22a24cdc968854904ca09f411c8e071c663abc0e88dbb0412069c3c9878f0ec646a49c78d09006207cc71982091cee0d0419d82370bf22ff473841f382e2012405e8066837306e40f9877097fb1b1c2db85d284730cfc19e92d104ca0d0419d8039047222143ca889783564d046454239867e0cf4968827d266e14ec2a19151269208e46958bfd0cee3b0c44b8e030cfa047472048978c0e19dc44b853b0a8616b47774ec38b5a3bd2757c33d068208025fed349067e4544695833d25a209f413293370c0e18ec727833d0e0e1c5419d933d17f934ae6958ec3086a047476c4d2b889a110408e8eae84730cfc19e92d104ca45449a481711a5608e4024803919164c1a695c0391b4e322e0b881d103a6341211ccd17088234aa0f5d34902e20cf419f81d5047200e40f59151266e4b4430382650f3e1e4c3c8878d0ec6213c3a68c8b254201240364c8b82e215e42c99207023a322a950cd171a564a84220863a83d708e401c817103aa4d2419e833f03d6356499c84411aee186412e82650f3e1e343a6938d272233e29c6c17702d2018c090533980720d4c0b881d5267233e4024935911214ce601c81710af207541b587e10e9a4e320f5c23903d600e40b881d50f3e4d2499c8e132726345c0249298a7271e343a6939182e215e49c6d38d0b354ce63c987e708860daa0f5c23900720d4c0b8857903aa4d2419e833f0682099413d825b04ba008430385490c32081c6eb8ec308864ce40d4836b0fbe1dc40f581ef17254ce61a9878b0ee216dc77d4239847a0cf419f823904ca4b446d1827b1a9108e69a48e5d06b205c42bc81d5067a0cfc1a0823904b64b4412e80211a92181c2a48035040e1e7c6dd878b0ee216dc738423982e2075411c879f034e00d46a4933f04fa4ce211cc2391a124e3e1a0833b26814e362fc83410676031c11b42398f1a1d343c9876302e215e40ea8341067601240188238a717069c996d1c50ba905c638c870702e24cb29c4c06b270f485c2cd53858fd60dfa8b3cdbb041639c2003c3d7000e459c42d53838aee166a942c5570aee17f42cd92850ba94e068b3839ca6ff003c8b1537d81a203ca9bdc6c522814de63659368a69f4d3c0d553778d2e169a9bac0d1067a0cfc9a482630c323b0a9b9c27503554dc6019836b239e01aa9b7c1e326db00cc9acc7e90eca01b299dc76321794ce66dd82091c654cde19e833f25b703741314dad807236b40d552a19a5619ec6825299806a07749834ecf8a9219426d6c78d0e9a4cda6d3d2a10355368e19e833f1cee4cec6f24d31806634c211cc06b0472166a698c04b1a61367e19e83410b8602441034d97806209b43cf4b8b877a17520b8cb8b02e1364e007916e9b1316e41ce4d878e9235fe3c581aa9afb157494c879e9a6318a40364cfba5b631041f98a2a9917322c67d8ed90cf63b3a67dc67f0cfa3bd2645ce191c4619e47164b8b867e0d0490741719b5a367c0b883c71b4d05c66bf8d3126b236240b8804522de35fc69893591b1205c48af8dad0e1e1c64383856d1b4618146d386e50bfa))) (q (q (ReplayFast.packedGroup 6 0x321a52dc61901ba0a0413042378ad208da20cc04d0af60dfa20bc05523b10e567798d9f1cde1584286850b17fa35941ca84171d760d848e98ba3174210ac6fc8ef91ade03341378a5a882f3bcc6cf8e6f0ac2332475183bf1796106420b8da51a4636e43ef83649b733bcc6cf8e6f0ac2332475183bf0b6a0d5c8b8839d07ae3a2402a91d90ae61dc26d2cef31b3e39bc2b08cc91d460efc2da83570a1a143c01988750fbe45c41ce83d71d12492c6d280490e910e565fe8cc91d46143c1ca8c3a97fb3bcc6cf8e6f0ac2332475183bf0b6a2f2c5fe8e251ade2e8475d8411086a3b4c08e8d23006621d40ee87df0fd245c43b2839f001201b26cfcd9f1b6b142428583d109ed36ce34e92369acb143c2858c8f0a1232fc38b87050c0a35926cfcd9f1d76361c77c8ef319923a8c38687050a163b84372843d093a1b146614d9f974235bc6648ea30a1a142c21592210036150c29d91d91d120f5c6c38ef91de61c34382850f06ee3b8437284570d8a32526c3c56f06ea489c6b8c56f265135ae286850f171d35961fa8cc09a6b084c05e823086db0db493f8236999314342858cc91d76143c69a83b5004210aa69accc91d7615249104cc98a16143c1d78ef3076e0f3c1e68ee11cde158421d8cc91ade034401b836d0fd21ddc07982731c4933265e5850f0a160ebc1e68087076a150469a83cf1dc239bc21d8ef30ac2152429c8d5f1ba616dc1db811d1a4600cc8f087e323523324361820b0bb134d6286850f1da60e1c69a4cc99de62a2436586c51c923be41418656951314242858a891986132c6644d5f8a16143c04885c30769356630c82609aa71b8c27c4d4fa5e231a26a4c019012d3516286850b172534fe16983269a77186432b4d3588ba3a22695c0a72535345e2468d0990421f825e5ccf91795340605385e325c133e638b87050c092ff622c84431df22e8c75d4bcb8a12143462b850d0a1e2f2c1fa8c3c9797143462c4ba78a121434285850f199a333c1fa8c96974314342858ba09747185c9104ba181be10aa5c9c36123a52e4613d81aa971f01541c44a8389922a0a5c5c7270d524a2a11cc56104712b6e02f92649133140426b862f11322b6c3424b49a5de299259dc73d0d451a9639b86a496674adc2cd4b2d85860812595c04d03792b0e136827b1e052ad62a48204912f0b4c90547cf8e2218123ccc2d304091df633c848a8ea71acc25c460f8a8246ba306c5c3076517ee2ab919b252e06a22e9c21d235d13ee2da85fd17150c762bb804b06fd0c6e35a86e6857f15dc2ce42918b92313a122c10708f1090e32686e6848319cc9744237807206b20fac28125b107ce02080fb0042027a0f8c1ab037e1e643c641bb894e48920d9c56900722cb2077c347171a1a1203dc1eb00f637946a4803504d6033c0778e63028206cc0dd878b1a2e06aa0ddc17102f60d0419d915b0f66092429886070c2206fc72e8047009201346848e530076031c2338237085248641c4925517f906e612487b30f1506ce0b881d11c0d05060f58de502e20a3c70340ef890205dc0b4812280f701ec0f5833d067603bc0a08d3b08aa11646f9935f1bfd05060778569007205c40a081b303721154229843b088e35ac6bb8d591abe15ac30b86970caa193c13286c31a7e35c40e8820b0b6e0f2493081aa837303bc0a081b305e205c419e833f067606e4227845903763ba476e8ec90d2e3874771828f04162cec59e8a49168a0b2c0f7c1850e5a4a920ddd361067a0cec1448326837305c46b29361037235dc0dd81d3271e33e20ddc44d1abe11046ac8569007205c40d581ef0f1614bc2b9857b22e2353c2338387071a0f5400d842b0936129c6a9807d070106ce0d981ba83df15a401c83530c1609b422081ab1ab21e2c3b885b30b723abc6a941bb82e215e40ea856900720cfc69f828f04ce06ac3c5915b0f6606ec0df800b048a07a459f41b384d6115422c817103aa15a401c81ab0f1e46a4178833d067e0cec19586c303661b8c70e8ee3051e082c2db85d316762cf452485fb059607b60c292a483670cec19e832b0d863bec10585b72395050699f833d067634d422a84591b964d7c6eb40ef81de4cfc6d98db502e20cfc14781d1158503be2b4803902e203bc0a08d3b1bfe09ec9c78d0103a6369a0a0c0ef03ea06e40a080ef037207c41058efa8283033c2b4803906a605c419e83410c16050442a81ab03e606cc0da81b1172607b40f78752842f0524344888b0ef907d60dc824303e307cc0b8833d06822d24591824103e207d20dcc26d04d635da077c0ef0372085c69d4243841635c210bc17103e60a3c69f41b982e206e46fd81f3051e389a0fac56900720d4c0d881b71b0d07ce19e833f06822f2c5c881e9168106e62b4803904160efc1b687e90f2a06b4132826b03ea085a077c0ef0ad200e46f68d5304d63a9410581b881df03bc6b88dfb0ad200e41a0833b04d6225c0a0c0cf23ed03be2b480390416050469d81f30f161e4c40587e706da0edc1e48d650dc613ec24d84a71ab2035407741f38ad200e40d682671a7d0506105856900720d4c0f981f5042e09ac0d681410f15085e2b480391be60f241b687e90f2a06b41398ddc83eb0cf419d86e3065107ce1058569007209940dcc1ad1a561e4a077c611083d01ee0f5807b1bc238cc6a280390ad2) (ReplayFast.packedGroup 6 0x9940208d5322ba34e219bc55b06aa03cc3da8d7f0fd61dc4079850d0a16104c20a8611066e2f0c0258281023a340a448c3b709ed1ed62ad85b30b6a383c0d58d31023a345224fc2d306590e5e28985fd07ae32a218ec49f063a0e5c1398e0b1746110c70b4397863a2e8c2ae84170a1214341cb844f08863acc70b81df1b5a19dc24c459d87e22bfa1cbc31d174600d42ae849f1cc210e47338e0b03be06ac6cf878d0e9a1574079859c863b00d42ae849f082e0d54079850d0a16143c1cb8d8d1cf609ec2228e6106c2474c21592211bd20334010801b0a86181c2a483b51cb60c746869223051a46bc12487b50a6a08742dc8dbe872f157424f80eb082e0d54079850d0a16143c22c90e51b620d848e9842b2442380406680210036150c303854904d60ed4756889104920a340e6431d8aba0d540258bfd0f161fac3a48771072e0c72448c7b50a6a16d477f449f893e14ec910856f1b6a2e9a24fc375082e0ddc448849f087e346c2ae81e10062012c036876510c6466c75f449f9a4215740f0849f0eca218c8cd8ee6974f2e9c77684451d6d2e9e22b843f1d8d22461ad850d0a16143c8e98ba3085648840108549076a2e9c22b8d2f1c023ab42ae81e1006209ac1eb889103552e9e7768d211d3e37d40f083d71b2e224618e87f30f25127e690802f2179105e2c98d110ede105c5d08d32882f105c67e80310aba03cc1ac849f1a4618244488d91174e1dc43c58def17f92e9e2d98e0f1c3a39fa448c50d0a1e492c24f8d230c120d642ae80f31b5622443b888591ac922462d985b51c1e365224fc3591a22164c3b7804111224a3c24f48919a222e9c20b8cfd03c21574079850d0a1e22443f0874d1aca492c4088e8e9acb105c67e81e10aba03cc4088daa893f1434287849e974f164c3b7855d082e33f407985090a1a142c2878ba11a6635949258ba71cae10ec7438d851d1d2e9e2c9876f174234cc287850d0aba35949258d9906b2105c67e81e101e60d8c7018dc31d1e39fc67c849d0b6a2e9c408841325713666691843d08823a1c6da8e569acb164c3b78ba11a66366469184371b4a35926ccc5930ede2e846998041082e33f407985090a164a3c6c6843b1b4236ac6c2cd8509ee0edc6fb4d118a1a143c6888d991a661114221843f1a46370c9258d8d0ade4dfc1c44dc39cae4d747434d998a1a142c5d1842b2442348c00d854308ae11648ec8e87231a395a688cd11082e33f401881e10aba36648c34d1181a2033c7128d330c46344220bcd6b1b22105c2a083a11b8638b438b87050b263a3c302820b16cd38b66b585fd1d1d3896286850b019a03442188d329c3b16e41d08dc29c1b111431d4b2d8f661dc412585b31659105e20b8d911bd7014c6d9c03b0ee7031c03b40f38ae615e42bb877319fa105c0798db31b0903ce2bc857701e636661398d849b0305e40b581269a2314342878d988ee715dc2bc80f302f21434389850f0b2636146888d230ee61dbc1338db324960a948a88d808ee7018c3b94db381e609942bb85930ede099c3a58dea9a2309d40794bfd83c206aa584c7e3094346a42e840f38aee15e40798d651a2234cc5848433086a10dc5fe84a126ba348a584c5790aee36142c981df01e6359433f87130e0a1a8c5844d118b2634445d0876e9b3337ac9258d809a2305e40b580f301d6048a079c0f30ee63442699c50d0a1e36649258e809a2334cc68885930ede037414091469a67164c6d2477381d6489a079cd111a8a15dc6b58e81023a34cc706803501a214a42c980f30ee61f946d9836b094136ce3828713265e36ca706c5770af2110c22284a1265e348a688cd1102f21c4c15185770af215cc9138d6b24463642688c1790e260a8c2bc85771b0a14a42b981df023a33f401881ab0f261d8c6888d9100da011c0e64d118a1a143c1c34cfd8a1a143c688924b19f937be13a8d858a1a143c706924b1b0937b60f08d969bc7456c3ad4da783aa078467e4d758072369a6abc085040534f61328ba11c2e099c3a58dee9a7334e413382711bc534e670282691bbd2e4e3b287f48f130ee474f476f9aea0e542ae850b0a1e37b469e8d7b0ede355c6af83af1c0634e41db83cf1a9a082c6b4803926f51dbe69e83950aba37b46998d7b17260d5c3c491a90f0a1d341de85fd0b2e17443b786c51a9a36d46b44d3d9bda34f2707c50b0a1e021c1da4ded8b6a16dc6ab8d5f1a7134f66f683950e2e1c142858d3d1a9a4d746b48e031aae127430285fd18c1380e285850f079a0eba69ec55d0a16143c01c8d3d1aae357c1d78d39076e082c6fcd1bd06d134f62ae8d3300720efc1b487e10e9a17f42cd81df1a851dbe3c4876f23521f9c2e8862f06c92e4e286850b0c12182c6ae8b931a7937de0f18875256e20426f9c3d7188532ee21b8cba9be33aa424e8ebe9bdb2e8c6ae4de189aa137c65f4ddda3560da26ebc3d70831374e2ab81e11021372e2bc804903b606f26dcc55d237d354e284850b1aa535460c687330696467480a4d338a1a143c2bc85771a66492c6a84da58e0a1c4c6d94d9f8cee48da6cec3d7191d35be08e8d1a8943143428785790aee127e6c6924b1cad0586250849f02c13596286850f1b3a492c7414d238a1a143c6d8924b1d25332606e826097fb143428785790aee36849258e869797142428584d109b2)) (q (ReplayFast.packedGroup 6 0x27a72dc2b11cb5488e08292148d17094c93d46878d161bc4343522185f21aac90bc62f0d9d483605d817ea41306c47c45207908220fc44588510d0a1bd490451f798e2314c3198bb8a3eb13040b6847ea3d71b3c93a8146a3b318d45db51d3a6321de28e7c3ef1805472e1858e7ea37f2d945ae83ef16b546f612791988223044415351b783324a9a8d5c0ff08c5468e2408a34942b10041fa8a14a33b46dc28b519b80aa0f9a3aec75d1655463626f83111cfd461e21684c0a2cb05b41535141830e0c0491e513d897e12e409b9218a1cb48948fe50b7821e073a781d30500cd39c60258e7127053bee16f817e9df302bc041808719f23a041f34e539ca61e2a1cbc53f0a7a0e5a77ac13d026a10ba779c11105493bbe01c81aa9dc300e47704ee9806200e47954b2b8af62caa6a4c0e51a913b8e071842e9dc34c546cb4edd87ea2a9a76cc13125824b4a57cc3ef15f12b0e5618f0d04d63cfa0a7c2d305110536076814b8296053c0a642438e161c0c1214ed784f611641b64ed385a60caa766c05b03993b261e883709d87020c04b4ebf87a6026a61cc5cb0b9a30e275dc4f10dc93ab609e82ee9d47017c8d74e9ba39e01c274bc0491c91372e2bc8dcb22ca166a747c347171a1a22744c65f11313a0e09e832c9d030174236838c9a930b541304b39801e35223f9c00f11111e6e1df88748ebb1e6c3f9875c911f18cc9b848898106027a3dcc10524f609f409041519112223c3dc87db052e05441a34b31967217245984e7fa02a46744174e71a42e01aa737c67b2279398e35691a29cbb008404b4e5b8cbe1a22729c0d10e9139260198e489c9f01549084b7387ee2dca724c06b239e21d2723c3cf076138ee042809a9bc700cc0248dcb1bc601aa71bc60b232d38b602a838a9c4b182c067824a96672ccc1b44adf95be0c6451e4e23819e45f270ec019040537f62b1938a9bef15848a048118aae204244cc7211131109e00d84269be309cc94c4def830e4bd26e1c487216d20d60c3883486db15a41b6431d89960c725fec55d17f92e9e01a8ba68d4b0cf43524dbf8aae466a27dc55709f536e60c88120872704cc1c94db189a247aa6cbc5691b2d36b60188db89797138c5e542cf860a0b3a6d5c18524cd369627892629b3f064c9434887832a221a417c733105d367605791a09b331cec9064d9780720da26cac55b10e9364602183cd238d363625383b29b0b036c07d4d7f8ce64b3a6b7c56b0d2e48d26b2c57f0b021c722e9c5850ba5226624488989a7b317c51483f7187d34ce02e83888217006c08584269a6316ec1da4d298b0e0e2a691c7190e221434087847d1a2b01640bf4d1182e207540e88e229a07307c8a481cc99fb18741304cf98a1e02bc0bf48358996145a407c835101d335e280850519ad32a62f68552993713b41d192c915af14940b18167097e1c2c8bc476f830e1ccc9594417811e12bc1d9436d80720db2209c08504090e5e8a98120863b04c40c3814883730c745d181b9082e4d7470187170e0a143428785930c0a0e5c75b8e9f1dce17f41eb845d19350e5e38b87050b261814284850f082637c43b783971d2d1dbe286845d086617f465c441388261c5c38285930c0a14242858ebf0bfa144c67044138a1a142c22e8433196906e618e935d1c062e8c0dc84170a16143c2c98e9b1d9a3acc24e8cf91dae17f41eb8ca2863b105c0dc831d0b262b5c3b78ba10e26164c38286a30ab632a476b8e1b0072077c20991e0998b120c6284ca98e2e1c14284850f0b261814654867f1a9d32a638b87050b2618142868e171c5611742fe8c5895af06e40758ad696230fd45ae4ad782f205ac09143378b6a174218ec31d1746398218ec337082e06e4733845d063a143462443378372399c20b85930ede2e84730845d1cce1c1428687130b261a8c705867f03be2c420dcc1b915ae0cdc73a441584e62a6219bc1b915ae105420b850b0a1e164c654876f1c160cdc0038e5b1abe383c1d78dbf0b660edc1059284866f15748cd88630f2a17ec3cf820b041e099c6df8e37066e37a2654c1b915ae157420b84152336218c3ca8035174e382a56bc415082e1c5c38285090a1e164c56b804b19520c740178cfd0aae18148cd85fd10c2324c662876307ee01aa67ecca90ade2e8c18e84170a16143c1bb8e031dce3aa46f88d9c9953164c5e1cd710edd2b5e2b7932f1746105c285850f0b26346c1bb8e0319f234a46908d150bfa0f5c24e8ca2882b077c20a8e2a866f0b4c52d41b9882e156c0dc8337063a00dc1b587e90f2a2b5c0ef8ba784e606aa56bc1b91746385a19bc55b0b261dbc5d08e17007234f40ef81ab1a6235ba0dcc4170b260cdc0dc8ba70ede38ac0ef8ad704ce1d2c6fe4ba7866e2e9c0ef8e2a974f156c01b831d06d61fa43ca81ab04e638aa56bc55b0b261dbc01c81ab0f261d8c08e90bd1a5106e61328337082e156c382850d02d6142c2c98ba70ede0a0c1408e2b06a237f401c81df15ae184406a81ab1b5a0ac40dc4ba784ca156c18e9252946b1cac9764337866e077c20ac7170e0a1424287859303c2341c063811d0c0a1dbc2fe831d192633141fb8a34866f105c19b841495ff02143dac21d03fd105601c855b06d6104e3f0874d23350cde20b8593063a10ec3b7804100720cdc13284131c42099c8ae8df48827) (ReplayFast.packedGroup 6 0x26949e4922c93074a7c24c45f38bd20d74694801d1a9d109e0648645274a025404980c10e161c0c3888991084e16bc2bf85ab0c9214f429f82430dca0c8c52c4427932203243228093250203042f9832504664e8421385ef85064f02213c5ef064a0c8c38587030e221b9427883d10ae2109c69192cd024a4eec96c93b6884f1c6438884990f86041c09f8029004e109c90245f39322191494080c901821c2c38187110dce1ba412192e90c9213c477193cf045217bc2f9898324c24eda4c1c5ef0e22120424c8983020e498a52cc4f10d3e2964959915300c1296638c871724223a049cb49918bea4f3a322cbd32772499c4c8864d0c8926465e9870b0e221c6438b91f327424a0c52c8bd3045e17a438587110e321c5c8f9822d0bce264491e91af05e20c8c38186e50986452c8df85e50762481c5fa8a5917a608bc2f491cf0e222644178922d247a34a42f283b117aa4b349a0934919892fd66198bf51eea3da24c8c5e91322353c4c989a307de263a52ccbd30bd208b4117870b0e221c6438b91f301920304986930f1fe24ee493384c309de353c37193a12772499c6a783230e161c4438c871723e60bc48a585e7247a46bc9419267277217a42f283b10e2215c49198a5909261a2c9dd8b971ed23ff41e283b927be44c498490b4a2972bbc5698a3f278e2b2a6a7c70b0e061b9c12186458c8a48ca5f8c2f727892f4e381871117e22f4c324869e97a74f3c1148bf117a617d4388923d1a524b348a593ab2692353a587caef161e2b925f8cbd31b3208cc2f785f507622f525f4caa7245a2a7a5eac0c90e161c0c52c812124524f7408386490dca13dc8c3828897a7032438185dd25f2149424084c309de4f3c11485f52772499c9ce82f10646482452c8493092e48ec0828be917aa0fc461b8bd314c630042ca93c297ab300c5328c4517aa2fc40c2859505ee4e3a5f4cbe918194fb6013819f247204fa9d5d3ab18cd4fae1f78c42a76f4edc9a992051356268c2448996a76f17cc95c8983130a26944cc924911a5348e2fa85f306ba0e1c69493b7003a006c691920525d2108c191813e930717cc95c920511a3268c4cb8983249223429e7cd9904654e961128233064a486a8a5d14b18662d6c6008c2d2492298a8a5d14b279e4e946334a59822a2962904caed15c60fc45704ff1a47a34a25cbcbd3185a48245cb4f7583c2074c7f84f699ed2075478c83b91e293da67b483b91ee94fa60248f02a7cf01249f2c5631e0700c478153e3a0aa082486953e1a2a6049a74dc87500663a6a874c20921d14f7e025804920354f760c793c0a723188c9c853db8ac606aa9ecc2850dc60a229ebc20b1fe14f561058f26a673082c8184be9866631b45f48c43186a318499c8bf6a7a70bdc4bc52d984fa4b629cec70b0e061b9c121939ca7a34f2452e8b4f06022faa9e7cc0d18020fec60553cd8f5234aa9e5c4cb18f94f269e4830d05ee2d1a9e4ca4d05ea295a9e3c72d278b04bc0f653c3830a4e3a9e0c121024a4efe0838498a77b1f2c3d78d2a8d0f1cb4343834aa7771c6438b80e308554ee600a8023013d4ede388858724c24d52771c7190e2e3b8a9dacfd508823f2a9d4cc0b275230329d9c3d713294b66385871125b14ec6398834aa75f15a477053ad87ea30aa9d5d14b18654ea61fa8c02a74f1e040a153a596ce29bc9248c4ea7471cc42ff53a18e061c4499bc6490d39496639885ff10f6496294dc093012a45525facb9b03d22fd25ffd2392536487252cc121266e03e404f42f997fe0be41888a5897ff2ffc17b8a94a73f1aa409884d509454e763229204a737124c2ed539984be153c8a9539782fe006c09f53958c5e122426b91aca7270fdc6014687971a1a1a98dc04d037d4a9626692a481cf18c43908189056e4c6c5c680e6a0df3e84135906ea72303a42175285849e4a14175538f8cbe0ac4747538d870a01829c5c015004602628fac00f26cd26464d28991132930a6385871123e92fb60c28e8e868f1cb41a34a5f94be2fb41828c28a6ff161c1c7537d8c32097a9bdc0af07cd4dd61368f9c9d1f1cb47475363815601823a7c0310e9d2fa632e865f17d14d8626584d918954d7e2b59274a6ab161c1c35353935a2694243899ca693121c9a0cc2f07de30f24c8c3ef13214cf62b08e48a5474a8c0a153398e5a4a9299bc7190e2e4c66041808102fd4c560218096a60f003c00880baa60b16f41014295847e0a5297ac08d02fd4ace8a992b300554a160b682a2a39f302c8e78c00821717a438c87170e2248cc8ab810b25094bc600c838a9cc714047318834a5df0d8498189f2a33b05941514def89be46746f752ed8b7a08025dec5cb0b9a2ef2974c64525c31c2c38186e6a5b3191431245b1861216c2967c49726194ae648c89170aa54ade2bf85aaa56703dc09051cb89ae472a440c185062222045c68684a54b141c1c986ad0df94a8615182a1021a46ba94dc139040547ae27291ea862f1c840c38316a3db04bc17e91eca533066c0cf82a0a40f16f46ab4317862e137c31892070a2d4a2e44a86cea50f14146d886a90dfb20ac37e5285815205fa93ac57f0b4d32a62f88ca88d0b1c843178684a4cf005c012809e94970c5c5255265827a0caa931c35d08fd498623d8477021e0e2a929c36106ba11da496c92b125a154a91ec00f0032)))) (q (q (q (ReplayFast.packedGroup 6 0x34420e405f80be39e4204932b1ded102677e85fd192e3aac9fb85070a06140477e85b507321fe48b8880110ca102427d80bd041648ac6ec4c9780be39e464b83cb26d5325e02f8e79192e4daa9ffc0df0055325e2838501192e0e8c9ff8c40a80314042838c40a7ff141c28293c3092630f264bd3ff27864ffc28385030a0a50042498c96a8033bf402f8e7926563bdc2fe93ff0a06141424993fb199d4ffe77e8eeb00be39e428385030a02328465f932b1dee17f467085e90c0a1cdc67284e5151d4ff661a8c2b18664fee3a1918aa7f3012c1be53f7a7f24fdc75553f9877a3bf29fbc08700be39e40228da280bf141c282856927f234b402f8e9100960df43f587df27e621d29f3c5070a024fda02fd3f3275a017c76d93fb03e74f9c77b405fa7f234b40f98daf00be0d740cd85070a06365c3ef9171101601049fe802b00f2021c1cd8eaaa7fb140c28280cd01be3b1421a841ca7f74fe469681f31b5e140456d93f3275a17e42d78e2f0922077457553f9a7e600f428385011b2e1f7c3f087eb1002101405e80770a0e1414023805506fa3a429fbcd9727eb4e8c20253f3878a3bf29d6c5070a024eb29f8d1e11df94fbe3f0880127d3100c9f3c5fd1df907ce02481d303e602f49ee83b701394f762b4935980664d641b441f38ad2074c024896b1c9209941db81f2a79f046402853c980e648521cfc5b5073d4dbe024936ea78f19043238ca8a78b0cfc334871c8c1b024430653b780be4eda9e1c1930a414eee2d285a30aa545268a481ce9f3309ec1368f98a76f163c1c553338cde11f296ac2db25a94afe2a085390b5947de0979293257e4c4230fd1f70c3e2eb43188c50a3b3159c999461f8c5e476230dc61f0c361c729d8c66b0e3a187c23f53ad9b2e4e8c20153a58b0a0732562c7210d564a4c56286cea747200c3f146158c2a184c38e53a183060c640a4539d8d6a0bba9ccc6a9099e1b328f3c18905ea196270dc0a723cd386670d8e1902fd148e0c987392332124c8c4852309de4e42331c6650cc6154a980c105032619a4883812314b64c029cbc7350dc901c602e838c80df01c4000806ea4af010c92b535d969e0aec5b45353870e4d549a7c58b0e394d266b285a6a683066c11352e987f22eaa073c0e715e14b6629b916280b301641c4529f8312196294ec4cf082244da931c35f06b60f4a930c617085148268e78ba5061e2ee28e7c307062a3042073cab915ce2bbc50680e715a5471e0cf8101020a4e628c3c38d00b245e28a5c05500ed3b660c183191db144c638586ff0c0942ee2d285a30bed428e68092de837306e41ca4ef38326125c07ac73f0bb503c607a800501e13a8e2c185aa94bf2b2c51f82f715a50be617c8a5e9b8731ac605831114d930562628dc297fb00c45fe468b8cda1a2a5f0c6731de52f3e2c78ea282c3140c0b0477581a21dd25a0c3412539090e5a0824318d2120c62d4ac18bea17a4119464d95822f3c3268c14979f0abc15d8be08c9b0acc5e745718c9a15c276ecedd17bb2f7415982bb17992f765ee82af181d40860ef81d1204142861de90a0a067082c82d4243968212241214b41989a31442438c4896472d040d88b22a0470f3c8e3501987f60fc44e4479d8f3a1f5a802caed15d60fec570500191423e2c22784351fb53fc60298bd489bb134c26e8cbe95f315a401c934e95ef2bdc5544af38aca00dc22c90190c7d167657c8af307f61672085c0c702153c7e78f81e103a6408a7d4c589039121ee43d93b09dbb2b4c57782b1157d2c5e1059038962316d42db903295ab2d9c5888b6495832bec56a82b1158129667a79003215629648654b01960207740e88f2296033d3c0e9900295f32c0457c8b1695ef3b745514af395ee0fd45794f6d9eda40940e98f809edb07840ea8f229ed33d047fd81db21353d9e5718aeb07ea2bb243dc87b274528f60c6818714793cf69d68c349b1301f46c44f1f9e3e07547bf4f1b88823c6a790c1dd03a64012785d15324753c267d18fb308823ea2771c2bb05662cf26f1c0331c6d353e22091968c5300c40348629035934a6373935d0dd12f4e6948bd303be07447904bd397a63d32694c1dd03c2074c8004d2387720f147bb4cc58aba158c2b4911697eb0ee480e4bd58b1246ba5e9c1d51e2129660ed8de2935726ac22c8443217526ae85684452145267e304860b1e79266e801820b1fcd265e02588a4932326447848f0b08823c324c8c99108b2110c7bc49919eda11147b3496b83a64fa23fbc3c526791c5e8b8839e8c7b182431e46458c8a3d740ea8f128c8b074c0f0900a8be71fdc1ce45ef83a64f9a2b8c6490b59109e15d8e8e8487121462b410b884e1c2c38887190e2e47cc9d080c10192191494084270e1608bc116920704861c0c08585ef0dc9042e06080c90c8a4a04213870b0e221c6438b91f3045e08b4903824306460bc404a8093098613c41e886e30ae2042c2f992cd12d64f844d689a511a64d4c51a89a091a33d240e98ffe8be71c6438b87110932260c3e180e3027d042e2f4835d26aa34a400e801b027e042a121c5e90bce179438587030e221b9c374824325d219242788ee30be64ae44c1926111a247e417648d18e061c2c37484c30dce192446893531a9e25ae4cb89ab134625ac4cf8dc313352346381870b0dd2130c4688d4f130a) (ReplayFast.packedGroup 6 0xb40198037101a1d443f687e50fba0d941db83c5077235cc7468cf51a4e3a9c76280871c8e00ac06c80c482b71fbc3f587fb0fbe0e6c001836880ff017c00684c30a7201fc1e283b91c5d01fe261853b0aaa141c282850102b61f740af807f08b2463c3f08801080617f475e8ed51d1a119c2148cb709da31ea0afc5050a02113433c836501e33424245407f8a761554283850100fe0d943f0880101e1056e29c85550a0e140c28087ef0fd6200c3fd87df08060da42fe8003073638ba03fc53b0a0e140403f80f1880617f475e8d731daa4cd4746407f8a7614e42aa85070a061ffc40091710fc236541b48003073601fc6e480f11d2a4cd473e40f18a723abc08e8d1881af010427f8099010e02040418cef2405019631985a0801b017c29c875709d61f7c2749171001a349c1e28cf700721fd46898eaf1a31003626187e110021f7c8b8915b0aaa141c28080331d2206f41e28405080602f43ef917119ee15540198e910a7200340328ee115f2082c13d80d700ff35547578d5a801b00cc3f487950abe130c3f288250eee155437c815902a61bcc2828501001a116413d88551be2172c57980f1091a085a006c7df017a45c467b855500661fa43b2800d261201b40e9807f0a62091c6a080d7a28a021c0428dc680ff1f2428287eb0a0e0df43ca855f0f660d4c2aa86fb0df21bdc0ac815b00fe09b411b820b0b8e0b443b882190afa1efc14b407f8a0a1fac283837d0f2a45c467b85551d220d4c1cc86fb0df205640ad815f0416171c03f87710e92035c3cb400d817a14143f5850706fa15540198e910f2a1d941a986fb0df205640ad930900da074c42483990b8e1dc43058767001a01e48a28d408733155474882371db6099402091591c29091e3f487950fbe0d4c2db820b0ee208dc3168df681e3116413d80f08433182c1368246837b14e437d85070a06057c3798e79275a38bc2ff839b073221c4004807d0a5e1ea46ea8219074236a40e981bc89d71554275803310ea3a448f08e7889d7349c01c91e089d31f9441b84e91a4e347c1e284530ed513a63ef87eb0a761554283850500663a44274844d08a611647658eb51ace4cd49fc8e8489d315540198e910fca20dc37d850302b2054c37985011c3e376473c8ee5275a13a427586c902861dfc2ff4dd98fca20dc3ef9171078a33dc3b58dd91ace3a7405e80872289387e3f288371dee0f143b5827b15f2077470f4ef78aaa00cc7488e7904f62be40ee8e289d57116443c47578eae017a43cc50318951d5e43c83c50eae37363ef8d968eaf202c3ab844108351d5e43c83c522e233dc29d85550eae04746e483651b9a1f926e4c44d08a637226e6c837104a1414280848d0ed637267658eb103763a6269bc113023200f429f853d09fe036c98c802a9a2f084c11a476b8a06140468b475790f20f148b88cf71d56018c0ac815302be4f9c6cb93ad0fd21e546e480bf1db61dac10587571a6e3bac6e34dc99ab621541058eeb1b9134de6cb87e90f2a1f9441b916900c614e40a9815f017e1dac3e28dcd1a6e3bae01d91809db7365c3f48795046e215476d4dcd8072157c37b81590b6e082c0fc92c7046d34de28185011a6e116442a8eaf0b9613a46e64edb84ea350243cc0630aaa1bec0a9815f0de600e47488e7927ce4eb42ff88790eda02fa762c5070a0a011c02a837d1d1939e61e18e789d2311047484eab817a3aac22984411d8a0f149f34ec5817a15542838501007239e49fa83689cf30ee473c4eab817a15546ec83c3078a0ee401c8e791d230dac8eb841a9cf314e4717cee51d4e3abc75e441b8a061414304841a9bb3141c280840527460d92062c03b233e0f7c04384af02fe031404c4daf8c1233b429f853d0a061414210841b019a034421b8d4b1cca010401580990206046c67c480f8a061414304843d1b5e203c20d4daf8a061404362843d09d135e6063914a9a5b14ec29b8467071a006c90c47f58a06141422086090fea21da68bc6c509d11fd68eb841a80bf017c3fa93f31cf11fd602f837b876e4a0a0f9c80b103d017e71781f31dee077c02f41f383e639e41bd93231a59017e717805f1af2141c2808efd0bfa155c20188090f2a2e9a1bdce2f03e639e402f8d790a0e140468b8ef71bb2100c2fc8daf0fea15b41bd4dd99c5e077440487650ffe45c468b8ef700be35e401781f31cf2141c281806d00120e6c9a283cd1d5536be3ca802f04e607749ed8efc9b07020404391789a2f141c28093e903e639e43ff91711dfa33dc75583cd03c22b8267bc5070a0616d41cc4c9780d61d94404437b86f616ac2c18e908fbb141c2828d82881300fc03b41f380be35e401b84091db607cc2aa83690fd21e543ee8ef71dfa38bc5d381d104e607746d782371a5a014c2e9820b1bb11f76280850700be35e401b84091db607cc2aa93ef06d110760ef8ba68813017c6bc85050a02113c68b87dc83e7017c6bc84091d8a00dc2838501083a3bac22a83670fbe1f843f58801080617e40f9850506f63a442338c48883b017c6bc84091d8a33dc28385030a0a140420e87df0fc21fac40084030bf23bf42fe8ef7192e0dec748846718ae13b462a437b8a0e14141bd85730b55325e28184ff0a0a14046188c33185e12a428c84912691107602f8d79006e4fc2204c03708860d9c8eb85030a0a)) (q (ReplayFast.packedGroup 6 0x1fbc3f587ed0ea2200c42c84030816165c1db80bd03c60ddc0f9ce5f1cb2021c14b41e38ab20ddc72c84a71d5e21e42d9862b0f0906f602f807f02be17f428385050a0206f40f9824703c60f1c4078eb10cf2112420187a1091507ce28285011cca397c33c843703e6122a123c1bd00fe17f4006805f0a0e14043ab82471d623a641e583731ac2111420d880d1002102c05e840580860362123c07f0bfa1d5c006805f048e114421b8d5b1d2a0f2c1b9424780be19e403f85fd0ab200342838501080a207c41188251042202c401885f10fe106c2018597076e14c41b9863b04f6356a0f1cecb1d6a10dc3cb41bd80be01fc2fe81bd0a0e14040f18403100a209424741e380fe17f40de875700be057c1e381e31cb239a42538eaf0a9248941238d4a83c70edc0f141bd80fe057c0068e65037a0f1c1bb8eca837b01fc0af8e65001a06f41ba8d1c837b017c03f85590ed5057e2fe83c52759056e2818505079e129c640407f80be156403f83b70f7e39cc0af8ed5037a114c22c84411dca35cc75e87c908ce3a343ee815b0e2e3a9a3e4c0df0a0a140421584ed18ad06f62ac8e73076e057c76a85050a020d943ef87eb10161f7420d8e8d1d7a119c3e481bd09da32da3e4c5030a0a32d20adc5070a06056a3dfc043001a458a3dbcca907ca0fac04380b700551e8640188228f2f3b2c75a840503e707cc20d477f9ace1144765477d8892115c6b0421790061fba03fc07f03c700341b7407f9ce6017c2ac807f00723a4203fccf50ab213fc03f8ea70772057c76a8c2d08b235cc020811d023604547148d272632078c04c80bd1d3501fe75e85590e2e130c1e1845302be0d9410b807f0a92108c8cf471787223af47728e2f094e15249128eab1ae50e06283850300fa16e41c0462d8e724be2123c55908a210144138795083a3822032c5b519ee45842e8400d801a017c12387170aaa18b403292828ed707842fe85070a02100c4048801100e1e54433886117fa16842cd86310a5e17423abc5070a020ef467b84030e9320043fc40658bfa141c28083b707a20f3420187ff1012201440391710f2a20dc4308cf71d3a07845fe80650ed51c5e123805f001a18b42fe85070a021c5c3a483b707a20f3420187ff100a45c44128cf7080a112474e4749801a017c12387170e9212043ab930d01391d5e02f800d048e1c5c3a48679090215b428087670eae31a23b3c5070a0a140464c8cd70bd21d7639e86048eaf1cf4333869a8e93091c02f8481001a18b42fe92830a0e140c28083d1079a310c6338c61258a147a38bc56d0c5a17f402187171a3a031c3a48399077a036474c47498a0e14041db83cd08063a643ff917119ed1c5e31685fd0a6e141c2809283076e0f441e684030ffe1fac8b887dd19ee344c73e8e9d1b1e203c2338e948c5b155438b862d1da91c5e021848f103e209c3f587950fba3a3438b80310abe38a238bcd791a4d18b62aa85070a0614043168d7325060f447728457189a312c64d8c3a8c5b140c94183b7079a3a9c08e8d2700620784714867b04ea157c9848d7d0f160024297871689d3010c764448f8cf21414280848e880b1414280877c8733141c28093fc85a300fc8a54247801a15b4778855500be141c2808043048e0edc1e883cd1dbe3a843628cf70ff245c44008865080a460c05e820b23023742123c00d008615b477885070a06140404f8079010e3a842da83bd07320e02006c53900be141c280800d048e13a41db8e73077a39640438eaf1c8e467c72f84af1b5e204c406879510020b4420585cd10aa171e6a58041204515f668591df1c69157e0ef937289d3091c006805f0a72141c2808e7309d21e2c3ff8865080a100c05e85f905a20f3c72c8cf70b6a1ff43db84eb1c6a157c1058dbd082648ac16182d31a96379c7cc8e248abf33dc3fe87a110aa352c9158dbd1a2e21ba275c20f23b90a5e20d8099088a0a5a274c53922e2202c67b8e59010e3abc72383cf0766397c2578dae891b1464302439b878e14042d78ef31865091e0068e731cd20f1c2838501048e39641e98cf707331fe4400840505a302f404e4247810e003412391a51a15091e006805f1cd239cc1e3880f1cbe1b1429c85050062091c1688399041636f49058d5707420b4c1098d8b1bce074c136875d27b639543c98d2d10723994224876a8733021c29c85070a020e641da8b7516e212cc39c86e48733140c1d18b6285a339cc28385030a021bac71a820f17122dd464d8b82848f017c0068e690a720ec473983c7101e397c36285050a02091c6968e6508921dac419882109190a5e0208d4a848f14e42aa85070a0a3954972804b1aae0df46de87ef0b6e082c9a140f1878e39ca06cc087013500b628385010bfa203c2018e5f0ffe20143f588370fba1dac72a84570892352c99a8e64801b017c29d8555001a00b406c803701e20f0c229815f06ca1f7c10b880b083503c629d85551dca359c1e280f102be1ffc4008ecb0fd61f843ee83651d0a110499a8eb481b314ec2aa8e9101b2085c1b491e104330f0c77242178fbe1f843f588010fba03c47728ebd1d1a0f0c2298ed508ce10a40dec5070a0a01fc1e983a3191903c62838501078a17f420140d98a0a1404226867901e20daa03fc50518f500b6006805f0a7e14f429c855509fe01fc2208e910836) (ReplayFast.packedGroup 6 0x3122bec4231951100e7798402874b141c28283a48a373a841dc8e6c89eb28cc1ff8cb88807124c282840303e613bc624851b00be18bc27a451b8a0a316a27ac50518b912366418c850c5e31ea201c4930a06141462a800108064b1456b44038926017c2838505191a141c2828c9d0c5e100c64f442787ca45e4233838302de0e6c26043cb98520f921cdc6b70d76154a032c5e922f100061e5849300ca0004016805f0a020e6c76f84271cda0f0c2298c7e884f00348a1439b80ca00341b7800d06be0f2c032848d0002017c1cd85070a0231d42818c87137213d42338425084631fc3db842708a601046b344f58a0231fc22084531d690e6e02f800100ca12342808503190e39a473986c519121acc372873707351236032848d07860f1c9a28e72891f159c21e86c904f218f2246c065001a0dbc0008428891703c4214ce69078a3b92078c3c301e10f2e1be85051892000402f85050796106e2828ef318b50f2e31781930a4a1ce462e40658a0e141403283cb0746000420d8c9d0a02326402f8403193e18bc646441b8a0a14042838ef3193101961e583a30a0e019420d84911889106e283850107960e8c620406587960e8c000802d001a017c20d84930a0e14040328c90884f116422b8e6888370f2c28085070746124c33b800100be106c65686b3239216ba20dc5010746141c3178c9088071ce48e143cb83e6124c2818501197e1404281805f0796338c3198bc50c5e33940008481005a36642018c26881702bc1f544038a02140c37c81530dd60bc42138b14879712540f940659dbe114c22b8e6d265235b2000c05f0a061414280800100ca0f2c66684f3196a334c3178ef319a10f2e28385050a0213b41d18c98874b323464e862f193d019600085030a0a0df40328c5486fb14141b9c50118ad019600085070a0a30f40008065094e00341b7837300be12b428c84ef06fa17a4779927486fb13fc28283eb02f61c743488c4918ba18bc62d4377947218bc51b4373805a017c2828eb91cda1104624406580021414280837318ae12bc25684a7000200b4006805f09fe146c28c836f06ee0f7c1ee837d1d02363c0bf8ced00ca00cc675437d89fe160c2c58cf30e390dde27f838726a6160c6794373800207ce281850518a9078e281850118bd06f638883dd08fd0006000815b8a0614042498c5e819b312c632862f18c50006249800080cb15947488cf08003017c006802d0002019406684a7018a110475e83c501af140461940cd895a129c1af850709fe140427684f1074627246488cad08b2110431786351d723af46788d5b19562efc06686c70d3238f46b2827d0c4a154a032c4ad094e00041af802d001a017c28384ff0a0201941e584ed09e20e8c7368ced1cbe39cc4e48c91195a111436380cd0c5e18d46a58e3519562efc13e86990c4a35942a940658926019425784a7000200b4006805f06de39b472f84451a960ec4676835f0a02125408d87c307be260c4d180cc80cb019406240cd8b0219ac2a940c58a023132032c4ad005a003427f851909220dbc7368ced1aca16b2000c065094e0ea41d584af0a82000402f80c5078a00b400680cd001a33ec1b7818f19da03043e140cd89220dbc95f8e6c818b141c2808c7509de1244639807f98f218bc63b4001801a017c28385051d7a0dbc73985650882106c40687ed1d220004019837d1a4e38b4746406580be0334032802d1de201fc27b406580be03342dd85bf0a820034032836f0189033628385030a020e94650849109e6323c652862f194d03162fc802d001a017c28184ff018a146424885a719e639b438e83c508d231f42208eb8818b140c2808c870b9a2dfa032c5070a0614040328ca1074a13da032c06500ff124495f40658b7616fc016800d00be141c28184ff19e6019428c86050e3a33046518469074a3ae41b784411cd901962dd85070a0614046708ca10c0a1cdc1d284f4805b017c28184ff0a02164c03f85fd02be06f40f1802d00ca33b406683b7077a396404381f31cbe056c06b846b018a16fc2dd871d0a3233ec1d58c5e818b11b467684ff0a02391c8cf83df095e05fc28d80c51a16078457540d79cb2021c0f98e5f06e6391c1ee85050a02035c65b8cd50ece1814317873719b1035e282851b0a32035c3028d4b088a32e21b9c5410b760dcc1d591f5071d0dce28185050a0233342468cce83e7119c2538d8d0a9210a20adc15f0bfa02f4283850102b62034400840a82b7106c22285c6819b019401681e306ba06f402f807f02be140c28282971cb20f3c04383730ffe2024405879502b607cc72f86090836108422280cd01aa352c8a38de7033e09f497f857c82b7119c0ad43738bfa141c2808402852f17f43ab4247843a2f3a032c02d001a0dda016c00d005a091c016806500fe017c2ac800d06ea1dac68f406580fe017c2ac876b00be156403f85fd0d8a019400683752286344a016c07f02be39a402f807f02be0f1c4078e5f03c606f42fe85070a0200b420185430c4620246cd8de70f2a37b468541e380fe057c2fe85070a02078c14b8e691caa0f1c3ee821708050a5e03f85fd00be156400685070a020dd412384030ffe1fac3ee876b1a1d091e1db836e83c701fc0af800d03c60ddc72a41e380fe17f43ab805f02be156400685070a020d542bb87dd0fe2))) (q (q (ReplayFast.packedGroup 6 0x1c7423d86bb095210841e941378002194c32782650ad61814000856b0ade14046348c6701e239cc778859515f103c6000856b0ade17f42118e6c80ff00b40ba871107c611f424a8711005a05d41f1847f084a00041b080b70166059c0b7807f1936369410c802b008200ec9e0407f8e2200b40ba83e308fe000430b836108fa0f8405784930a0230cc2f4850106ee32a44fa83ff117900b603f853502b6140401680f122f100b6016815b0a6a01fc0af838508da119c0008501037a30cc38583dd098204dc09d81630c4a0d742788653043200ac07c803b024106f624a802c82bf14041f380f1874630ca03fc3b702b6000421a810700fe0f9c1f581bd094e122a03fc07f00020edc21a815b02be1acc016835d08ce11ac1c280f107ba100c260813b026e10dc01540f181e245e203fc53500fd086629f85510c9d057e1db853502b600b400084350522057c3478697043203c627f80f109ea1c74256842884330eb41af8001076e10d428085e91346319c078838108ed057e1db8001086a0a4429a815b0a02041c0af85e926be06f463384a70431057e0ad8291005a0fac235815e8a6b124c016415f81e2057c27acced078a33d223bcee5094e06f48ab84379d7a39cc22180411ae5057e00084ff0c2a193c38e856b095a3b7c734815f1dc910d62b7836e884315bc8b180150aa5056e0ad802c852f15ac32740d58c2e47f2016c02d0a0614048d38c5e80bf39cc76a844f086a35cc9128ebc805b017c8bc83a3052e0dbc066805f22f20e8c14b802d00020f1406a402d87d60e0c8bc83ab07460d7c00084ff0a0210844c78553005a184c0bb847a88430d7c30b84a70aa6147c4dc40d5a2f20e8c1f5836f07060d7c27f8ced1cca18540168bef0336067c6de8d8b1bce16dc2b180d51cbe11c4259871c81ab13fc67686150a0614141ac84330c2203547348421095a1d4438e85350cce15e432a864f0ae239b214bc0010a0215bc2b58605019a0a5c73685fd234e319a14bc0010ade03342b58501078a0e6461985fd0a3e3b4425384351d7103367398ed5086a111c75e84a71dc9017e00085010e3217a4066842500be15bc2b582970746129c28f8c67186608661c082191ce50e061e285fd1cd90a5e1f38385052d017e00080cd0c2e1c4492985ed0be2017c2a94297800215bc2b583770702108c72c82971cd9108e2118cf71d4217f49d64423a2e237321c0c377000215ac2b78ea71ce63b54778844f1b2e4f9c6b987df0fd202f48a391710f2a34dc132922b07022ff479a4377800215bc148c4031d4e0ee473940cd8e2218f423b405f80be0edc03f92f9271501fe28089a280bf14044c78c9b134500b61cd871d22f219ac1d58552801b0564379851a8003108c00091a7084600049e18001019a108c00687390e86475401686fb0a0e054c276805f182e32546498a7d18e61724148405f819a108c276800d0e721d0c39f805f0a0e01fc21b83770b9217345ba43778a0e017c211873f0e7200343a18437000247540168377183a32cc58186fb02a60aec43d43778a0e017c211873f0e72003406684ed00fe1d0c21b800123aa00b41bb4437996218bc6574403877a0f1472c43778df6141c0a9862f0b92306c540829186224962006c00d000203341bb870124a60e9421187430e7e169c14843a58a86151c1c186b6852300342118743019a326c39c805f005a00041bb87030e7e0e947788c53052230b21d2c43707ca0e0c1b785a708050dde21180cd0002017c283850506ee0e94381873f0e861ce464e8cdf19b6326c64183ff0b9228dc0cb83e90a42129c75e8cbb1da90e9600091a708450dde21180cd0002003402f85070a0a0e94246862f06ee147c2ed84ef02ce327c21b917886ef017c246862f074a108c0668001001a141c28287430e72327c64d8c8506ee0fa421bc4370c7512362828c48874b19dc21180cd0002017c28287030a3e4be427684ef091a0e942f484f506ef19dc317837707fe337221bc3a322de01143be877f094e10dc22884451d6110de6b084371ab51b1e09b802a8c7718ec2268449086e39a42538e5e8c77399422084531d62129c765440388063b42211c5070a0231040668001001a017c27f86f30a0218ec1b0837d0846268c6268ca90d6e11c41c1839b0aa60eac3769179173605bc0bd80af0e3a28ac3638c6707fe30cc6d28c6b0c5e31a43a08c0b1b864a7c3e985c50f524792363c4ff0a02223439e8c6b0c5e31a235bcca907ca0fac1d581752666154a31dc5050a02315c066800108ee18ec388863d8e160f74985847a8c77041c000847707060d74066800d0a0211ec384866b0b8e45e41d589a30aa5171e0b783df0981165e2d6860488ef11e423b81750e220faa293c1930a4d15f639c91a68a370c440f640cd8a06017c00081e3234e1cfc39c80cc8807113473640018806140c280800118bd109e1f283e70e220f2e0ba847e8003171c00084030796109c1b0800d0a020df44d1857c884f141428083e508ce315a1e5c5970b8e100c000800d0a020df41e5835d0a3645e4213816f13f61acc260451b8b8e000420185970c4a00b400685010bd231ac278836f18664adc28d4597880614142808c5700be165c31784030a021254634462b87ca0f9c38592ba8c4b12e425d870b2585188e09e927c8b8f100ca0045978806) (ReplayFast.packedGroup 6 0x9ec01a8d5f1d3e0d5c078856705a608140ff85b30a8208746d0817b0ee21e2c0d581d302a505ee286850f0af60e1c743415b9dda056413d803501de357c74f8e6b08b23b9c1df88770fd21ddc9a541599dda05641ca8d691abe0214020809f26560f4a0accd5f1d3e0d5c078856701e6021477385b50ee2469442c8dd31a41054e8d28d20828b39141078ee68277082c77340ef81a2033c0774137872a077c71040f18c161824077cdf51a8a3ada06bc0d71f3e11047cd40d788b2110c84340d58aba07846d69297057d033626f81872359031626892bc80ff1bc4377841108c6128c038c82b103100b60c3924e801b160c1c34001805a000424985050a0e003461e4001801a141c2818c3f005a064c000802d001a141c29084ed185614e40068e4706ed0006016807f23aa003400086f70a0e054c379850500e2031460c8a7f193e323431384e506223bcc3298c9d0d1605ec1588be2818b000430980d480e300b4000819300e101fe39c84ef0a3d01c62ed852101ea1b74327405f82761b1a016d401001b05643798501001a017c03880c50e6e1d14605802d258a130c5368dc303d900b6000802d0ad6031403f800d01de17e42b7805f0e020e8c1cc848b094e47f2062c07f005a00042b5856f00e2017c2808c67018a0e8c6198381019a3132062c07f005a01c4006850118ce00042b7805f0c4e1bdc0ac81530de64b141bb84c30dba31340788c6b1daa1b347398a6d113a113c3c08144805b01fc006870101de494c038805f005a1c0c28083a5018a035c4d18553075645e405781bc81af003401680d70001031600680ef00e2017c01687030dfe000428092c907461b741f29179018a193c32b847302de059c3a08c4d18d61404038800d14da1bfc00086270dee05640a986f3026e03ac140828323d60bac17c413780fe048a077c50500e20dca06bc73d0e6e193a03fc05f005a003438186ff00021a5403f92c907461b741f29179018a193c0b380b308ce4cd429b92191b36004c1cb407f8a0201c46198001001a01fc245800d00be4b141f0800080e300b400680010e7e1ce4038851901ae122c2b7864e81af017c0388493193607ca038c05f193614140388c2f00e2017c00687470e721d0c39f802d00021414327856f0ad60ddc06b8cbd19ba0e0406640d78002122c25386270dee05640a986f30a0a123406685c9078a2a346128e5f1cca0c4421c91ea80e3000400687390e7e017c380821924a61c1c27f810703264f0c6cf91fd0246109425593cf01661f0a02fc00d03c61d1c02f8071005a140c28280d702b5017e281850118be01c4282800d0e86140c02f8ccf0e8e308c09b800101de15ac77885951619017e00687430a063184249800d0e8e01c401680010a063024077856f026e017c62541378002189c37c81530de617f409b40ef801a1ce40388677005a193c00040d78e02124c083819321ca048a038c50303c63bcc631402d801a00043138619005a01c439f87390e8e035c24084930e021be428181530de614146698c2319a20d1c07785050a060f2c61140d7801a01c43a387390e7e00b400086190e02189c37b850302a61bcc28280d719a6308c66893c309860d1c0bd83cb856249ec5f343478a0614141888a8a82f71b3c944834681af003400086170e0247f2038c501005a140c62f402d80e2003437f87030002185c06283a3005a10d4245407180e2003437f87030002185c06283a301ad01c600686ff0e06000430b80c5074600b425e81630e7e1ce43a385210ca6120421a848b09261be42828c7b190a320c53b8c1307c61a2c5ef402d8a0a14040168c57001a146403840c587ca171c8bc4071805a003400086dd0986185c38181590de614143a18747193601c41f283eb015e05ec0628c250a362a32062c0010c4e1bdc0a986f30a0a031453b8c130622196494491fe818b000428283ff0b920314519417b947233741ff8c8480e30034000851d005a185c2a187070e061bfc27f85c722f212bc038817e818b033476a8ebd22be10e46b9402d801a000430b87030dfe1c0401685c722f20e8c8fe807f8dba146427e402d87960faa006c00d005a0312006c505005a312424991d524be130c016850314ce312c60284ef001a314a016c17b24be05ec03f802d0a0614142778c5482b7308c15d8b0c80ff141403f802d18b901fe016850514d205ec8d3817b02b61394000807f0cee193c329802d0c4e1be437b815902a61bcc28284810d162f641f18c0723d20bc4201d2c10d9d0f8e158888083e71414617415b87c600042b5918b00fe19dc10c817b005a14140f98c9b03263174617850506ee0eb425384af02b6172462c415b800215bc27a853d02b610dc8a98cf883e700b40f943e3a4be05ea1f0c56f22850f7609e86bf05d50df60c883508523227c3ed865880ff01fc0bdc02d06f9057e9a883d280ff106c016c07f0a06140462f802d02ce4e6a03fc02d02ce4e6c03f415b886e026209bc34b171a1a0a03fc07f005a04dc0ad815f07ca0eac1af866f02f613fc0008615015e000428089a30aa615ac30281bd986628ac1ff8c6682bf1c2423885c682b705ec0ba84ff0e3a056c1ae838307be14044d1839b06ee30ca0adc47f09660f9209bc02d02f613fc000807f0c2a05d40b783b70746326c6d283e506ba0e0c09b84950cce)) (q (ReplayFast.packedGroup 6 0x258c42488550eea25042f18427139d215612282b11cfe0bd4498484986ba0d8460a89e50482258c32f8335048a398c473482b905627ac1fa89c70efa100445d4839848a3f4a415c82b134920ce20891aa905726b4122840110561df441985df0bc2270449e8c15098a1dd441bc819106b0ac46a848338ea2100441583f50efa0cd44d682451382305440c865f1cc6235a415c9ad06ba0d7c1b088b7182a22e41fa84271169209e7e989848a0b0fbc19a89ad0a0a4a944ed46f1a61e1bc2412c025002e4a0404b482391620fdc20089950e2e26a23fac72b10691dfe1ae83610cba1dfa3dbc35d06c2197432f87f48ed30aec8c646f98e2e1be2282c35d06c2197432f87688a07141428189e086670ccc19c87b690430edc933481f860a491240cc35d06c2256412089c2900f188c4c0477f8cbe1dfa3f7c2450fdd121611788be848b201c4ce84850489204e1ae835f07ea4dec4ca4245848a2692407c311070120369e988e2890b120c4cc4245848a26642428ef31359091624082451339202611688be900f120412248058e4e0d123fec1850262051a3fdc6a90e4e1b3a3fcc22f241909161ae836104891fd64a2824112991fc62b48eee8fdf1ed400f80170ee51fb603b87b48fcb08b492347dda38242923e4c0310ac64cb40d447bf8e4a37ba3dbc77512711ed647f87b71e921ed40ef8f7a8f6b0d7c7b9835d1ede14f42a287b48f6f1edc47f835d06be42cc85788d1248e0fb49d947b783ba23fa3dac5ab0e2e4eca3d0c56903511e6e38486ff0d3d1e5e2bd931a8f130d0c11d478586b60d847c5911108873f7c22191348eff259c12089e68df713c437d477d86ba0d7c9bd4777890240020aec30302b911e608384788e2f0d741af86c68def1bdc38b88ec8eeb1bc4114898488f30d741b0849308f11dae1af836112da188c4d0476992be09044f14767864210823abc5cb26251d4e0b183508ea31d444fc872f13fd1d46394872b13ed1c5e4fe84cb13e51bee1af83610ea51be61fe83f313951bde37b84d509be27aa37bc8e30992237a379c6f309ca137c4ed46f391b6135c471409b804a005c04d46f1804a005c04b44918cce124492943ed8bea0d741af80b907d91b761ad83612266443422091388d9b1b24877820b208d1b26104820f20d11b1e2f483e4837b093c0de46b79f723efc24e8fba8d071aa46d887210c5e20a4945414f829e0a2a335c107092a048a008c013002204fa259c71d096610da31ed3a3080d18ee74182dd0d8118968c68a3e8c2f162c3398d8e8c271364016460f87ea2b8a0cbc49323a903d60cb80f48bff0a6477d45fb8e6a1a8a2f9c32b0515176e50c8b731709176629c8ece81d303a48c445c78c2e10ba2e1c7110e061a8a2d3c6410c8e154a2b9ce6f227515c63a0834686371cec18d45359f9a11247e5451d878a0ef4880451b8ab615e459944ff88721dd227ac5691ae912f62f4937e895f02bc03244ad820e199c24a847a89570acc5cf44a990e617fa253c1051d9904463398110891b129c9c8448b832245ea23bc5bf095a0eca239c5a50cc511c604885c3040510de30d842e886b150c29d85a6885319a44534425a602093c8834423825e0c140a443858bd20e141f544218e820df220dc5390a92195a1f4c0371c250f8630e82628797088c8d743ab832e021c1f487030e3217c477c92f8874b00f49ff4399843a183c1d043818e4e04c426a81ec86ef14dc2a1865686e707240e385411c3902260ff808925e90d1e33486a2866326ac78442f9972e2b8210cc219050d0b2e9c89325050d0b162e58b8a857f3e6483f826b1f99092e2b0855b0aca44fa078c3d701e109262a3853f0b5108562a085390b4d07ce0ce934083c70d043a185eb0e3906f633482a2834f094414f4141834e05040de833d067607ac99f8de51b760b141938e32834f4cfc8b3414184ca06f4676817106620cfc1a0833b03d637940a08b1f167a01ec99f80eb1b760b1416582151c660a0c7038e77149207442b3860b030a069c0a1878b0ef21ecc3b480d3049106f60a0833f067a05c470381d1157505662bc859a82771a5c91f41378b6e1762077c6970931001e0ac839501de04ec73580071d0e35ac6908dad0f1e46a47018e9f09f63b9a003c159026e0e5409d8e6b1c063a7c0778ee7000e17ea0bdc50d0a1e00320adc5850b55056609d92571cd504ee0ac813b1a4215a407781bd1dc10566285850f02b104ee2b4803901de142c287813b026e06a43c987e706d205661db83af0f1104ee063850f0ad200e407785090a1604ec74f8d5f075e373c1db8ee706d21f8c8d48a231591054e1fc8b708277143c727815b1d0d03be07781591a4204ec0bd8153037b0774710417b808e01240dc85d31b41054e0a98e6b02f63a7c773856902b234849b6879a82f7357c09d415982b23b9a0adc3b907ae365c3ef87eb22e210646d0858500a646bc6c4821d1b9d056601d81530416373c6af8085018e3afa0a9c0ef028b010c94740ef81de04ee09d8dce81e30ee42f98d9681df3bb40ac827b01de05146af8e9f06ae03c42b3808502b6054c6fa81bd0f662cb4125857302f60b0c3da8da0837b09ec01a85670f1606ac0f181bd074236820f1c56704f600d43c581ab02a605e43898541037a368410e82a3039106f60ea81d3072a4c8c6904153810a) (q (ReplayFast.packedGroup 6 0x441c127896d1fa6234a19ac35b066a23fc4d28955055e2614117881313510d6e00f8545066a073401282450a7a23fc96784970b56408219ac0250a7a151433483350e7e4b3c24b85ab0d450cd601289a50852491c1f68995045a0fd44d443298e6a4cda164c6090882476211ec7250a2d081e0529277274104ce0c8873b06420d42012c23d026600944d441338266204c4d2402582660d741b080250e22260c3f74025804a1cdc10342c79046269211ec133048a007c00b823d09321fb211ec23d026626944588401135108f61ae8361020e11fc3888701040f14f42a28596826704cc012407f8822118c0aa91d0804b26641038329004a01fc16384f8840f08f401282070a9e14f4327807f06ba0d7c1b0912107ae0b2427c862312f225c438b937b06690b264d689af0e420d7411e854f0a7a193c1b09121040e0f5c760807f06be11e43b5899511a626741f2865d0bba4a1a012c2c9040e153c29e864f135a00941ae835f06c20d6c1eb8393090a109c317844108b2274c7ea937b2289109e2a7853d0c9e0e4c2428361084e44da242c07f06be0d8437b86f3100d109e16482070a9e14f4327835b07ae0e4c122843b0dba0d741af83610932109c4ca43938a9e14f4327807f06c211e411e89af0ed64a744ce423d847a26b21adc35d06c20d6c2298441223d0d6e1ae8361224210ec89242c9840e153c29e864f135a0d6c1ae835f06c20b241c98485097218bc47692ef09a2442487b841107ae1be44f344b986b60d8488a910b093a237c27292ee890b153c29e864f00fe26b41ad898112ea18bc26791148727153c29e864f00fe26b41ad835d06be0d84311862b130225c431790fa8593153c29e864f135a0d6c1b082c9047a442a164c54f0a7a193c03f835b06ba0d7c1b082c921f60ca427c862312e225e43be8717066b22ac200897c865301fc19442c980fe26b41af83610c5e0cd44c042078a9e14f4327807f135a0d6c1af8361059243f4882862f087a260410383358c4627cc20889e708f213e2164c9ad047a0b242a7853d0c9e01fc1af8361225610ec10384f9065311e4167c99d08221daa164c07f058f126c3b5423d8c5e26ba103c35b06be0d8487f9129088244b207ec13109a6026e18681ec80ff234c2a7853d0136193c16189ad048a00a400f80250a960d6c2a28361025e08f44ef82cf00fe27f439581870a2e20f441f88470ef61f6c07e83290eea081c4a1833504c6259c0e782c7028e03ac7c481b112190b1e1ad836105920b1c814902d088240aa19ac23d01360ca43ba8943130a26b403f89fd030e091439589df059e145c41e88470fb603f4353835f06c21ab44f984c102de058c3d4833505e20b241a8914f1a56274a19ac23d013626b44ef82cf00fe27f40c382450e56145c41f877b06ba0d84120812f0a9e14f4327814701d612643c24329935a026c11e807f13fa061c122872b13be0b3c28b88470fb60bdc41782bb121903f60c3872b0a021dfc19a884b01fa250c3ba82f70cb103f62f185e113a61c5c501407f935a026c282823d13be0b3c09782c300520094284848507261ca43968a030eea261438b86f1033213b409f89f306520cec122801f004a01fc07e87f8890b0d7c1b086a70d5a27cc27684b8872726b419a809b0a0a08f44ef82cf0efe0d741af83610726274c1f687171936250c50184270a0627cc2f0848513cd0e4e4d6809b0a0a08f44ef82cf0efe04bc3678a030de213b44f984c712860e4c3ba44c78a0e0cd42f1884d0fa2131a367c507135a0cd404d8505047a277c167877f0bbe21343e8926309da27cc263c893065311e44f342cf86be0d8426184d109b227cc16789fc847b0d7c1b0823d09861bcc26a84e513ae0b3e96584b902c61bfc292423d9332153c29e809b0c9e1aac4d68721060a18bc36788950f8a0b3c161835b06c21bec86a86fd06520d0c3ba835b06c20cc411e924724623e24263828f057223da37ec3050c5e1c8435586cf112a1f14167823d05111bee35589ad0e420c1431786cf113a1e04075814a8df3109c4e94505813614143558821137d141604d85050df2139c27189de8df326fc27289b28a0b026c4d68821137e26cc39083050c5e1b3c44a889f0f8a1f6c6d5877512764a5448e409b81361bec93344c7926a25140d888f2890b1bf4449439385ee07b204dc09b0267009400b8825013d026e4d68751013627ac494872b048a0d6c1af8133136e0f4c46f84c3025e0c04016413382660ff445d413386ba36741f789c681371d44099848507262614117813301350e4e2638245202a20f441486f907261c5c28246f9898e26b4122835d06c226cc60a89b5048220d44ab44c7898a131c4d94505935a09144e08c15106d12160998751137612144d6872d13b613342a7853d0a96151438b89cb0726141441885e30fb624fc49691e7101112164dd89850df21212099c751135a1edc09982c306b60d7c1e984c311c61fd4396880d03d91fd60128017130a08bc04b47b7935a09143db88db0fea132c41f877b2282248a3dbc8d3048a1edc7e987748f6f13140c38245135a1fd441f877b23da305438b88270f6e366449a47b7935a1cac19a8245105620642f18e631b321eda415c2450e560cd432f8e630bc636644a54751935a0d741af83610ea220ac4ee89f713de305426289e50482) (ReplayFast.packedGroup 6 0x8c00a8097095200a42a586b885d3005417443818052152c162819d208e34ac4b7904b005215142548023002a172c4bd809705d3408c25742499a56261a014c54b0a8a00a4356854f0492256c1c088ca84930c740cf819d05d21bfc01485450492130c90982e78c56137c3114249833e067417384a9058a153c2a2872702560ba4353854b033607b433088c503620922330c727251a1b440c6889f11c21f6c7798345056223a2315c8dd09922382311c4d513d1153e106819d0d5a254c2a584a9033618ac10682c5036223ea2a5c545095208341878319119d1516254820d131a151418688ea8a8b151446184a9058a0674485854b03622594356897f03d2153629e80c71e51152e254819b033a18aa2a2c2c5041a34d2254c5510a7e15342a392b886fb00742a3838c85fb067c0cd834525be0bf44824315858a084c11942ff89ca25ca149c1b111dd08360cf819d041a0ba437f837c841b083416284a911de06c40cf819b1226086417f890f047e3fda106c4a90cc2188c162819b033a083414985cb0d720c540d8854e8527083425482c503360674485897f036207a47f4820f1fe508362548661058a066c0ce8293121606c4106862a8493082c7f4420d858a12a4311822f0cc20a4c48581b1033a066c06384210a9609247b6820d1ee90a4e0cf819d05d21a9c014828d058a17840cd87230b960a4c2a2854f84123fca149c2c50672067c0cd8e4d201a41ec0d882931206231442584d5112a4b4a254c2c50cc217840cd854f00521ab44ad88cb11ea259448884d506321c8c2e5900d03aa12a22a7c6610c46165c4b289110a9e172c35c4591833606742c846b9858a066c0ce900d2096031c0f48f5f03a623e2330c623045e0b144838a01125e19840d889610d5a25ec0f483030a7a07440638f408d5b067c0cd819d05d20b9c38491648cc3066c0ce88e5063218ae7f4820b201905960b28350895312a49694623858a084c30bc2350c231d141be4597833e066c91845919fd20744817454f92ca0c0c4a8454b833606741048f0e8a8b0b1418a83190362232a29ec19b033a074c7f4421988420862260c2c5033a0c0c0f48f28863b00540118096862b23bc18c88c48627064490d42fd855e48c44ae4219833e366410c42fb862a0bec489831311990bee17d82fd118d0c5648789470602232217fc2ff121e251c181894e85ff0c7417f831512250c7649982fb12fd0b1649b831d058a130429e83f711511306260822d12020fd4483453d89822402162c31d058a2412281c4d912410c7649b831d045a140a269d39d064d131e39b8604863b0c7416289370982131c4dc89b107ea26f2263c2c5126e130426389cd07de27d2263c2c5126e130480c431d863a134c1628937098214f426388bc8a7b0b1449b84c108020fe44e444d3926e0c7416284c1118227341fb89f4898f0fd4459431d858a24dc114831d0052131c269850793ea262c3998a0112f6239426f8bf089a724dc16284c109a6141c48f83f51255141e49b82c50982172c4e883f513f5134e114853d0a0e134a29ec029065514be80181d52195134e0cd900d03a6031c7af44c7863a13c449b80ad03e6042c014870b0e0608a419386e8863b24dc11482c50982141c263831d09a5131e29789e9098e2382297c52f11ba131446c452f899613644ea431d858a0c744fa88e513da04c43b7892e863b0b1449b84c10e6214bc96f87d907ea1e0446a831d138914be4f4853d11c1134e4c3898b07ea2622263c4d113b10b1649b93b909a6140c1149281015a07cc3819213098613b428382c5018e131c297898b122a172c4c6452f8a5e2394500838113d914be398852f11d627c429ec13103d914be2e588c70702249a162c8c5120e23ec477890b12060614162450785e2141c17b8915119e0c044b442f78a5e231c17b89128a5f0bd418688cc8a0f067c0ce82e705d205bc38581f28a07140c49b4505a3aa08ea281c4c109a6264c45783f9134d134e0118015045a025a263c19b1601130605c85f503e501c60388892897313543fd44918e461d5a014c13d0051121636a86ef0da511e600b90bb23e5118e3848701063e1d4c17544438ad225aa213c5c11aad109610e823287db1a3c34a871c8727021c93c43618a5e2c221afcc6b14da135462f435d95b6185c45342cf8cca1642163cf8b11421ddc2214245802e1ae435e93ba8483267c79f86111ef1081e26884e509b23392014c19f033a1afc1774025802e05d405980b7024e0e94091401fa182082c81a4017804a3bcc00b89a51026208a00bc9a9002e23fc014801f040e00941ae89551162367411689951272029c2f181b104361eb43d487bb0fa64bdc422899d0922269200fc985045e22c200bc245002e007c05e80770f6a009424b82c6837b4f547a74029804a091400f8017085226a401487b50fca01da014c0250cd2441c214835f06ba0d841208207048a153c0148497248e17ac4d28999037a09844a482c323960b3c4d78e170d4906f60128429020a0d7c0de896d1072234a1afc775248d0d6e24b8424866b1984419433389b247b2103c0251de60cd4012836111620ccc47f89a5095a062c280899d13320d6c3ba8985248e24e4210842912aa0aac07f89491b320c7c4d788d3123225b426b812f040d0d6e012824513320ad4157894912aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfc3038ddb0d860edc2db820b10d11d4e91b871302f206bc152875104ce1d4a3abc03d01f51d4e132817902d609d470080dd01f600f4093475181de001c8a88d531a7104de10581368e5f1cbc6a182711a8d1cbe13982771c091b961398d6287d31504937420787d2463a077c0ef0dca081c0dc81d5072908363f8856924fe0d92103c20d0dca081c261870d0e0a1ba43978283244d1cbe106872f02f205ac3a98126841b130c106872f07a6021c8d244338aca048a077c0ef0a12142c21944cb835e369a219ca43160e132c58240ef8dca14242868751087e10cc3ab876b01de4cac6b1476b8dca1d5c3a8843f17851d5e3a8843b086610fc38682070e0a130c37486e502f21c4c6a68e670506382c08e8d0d0ea60e540dc81db035e0a948a88de9051e099c55947538dca0834261856b0d2e19542a48e0f07a51d463728ba3041a0edc3978e6108aa111c6ae8eb31c2e047468d85650e630e540dc936f1b291cbe0a286e5840e130c38687050dc9081e103872f1511081e284850b040e1cc426284cf15291cc62858509040e2a4426b8a8e8e5f1424285872f15062a12397c5090a1637822b2c697246d13362b2888306c90eee05385e301450ebe01d936700ed08361d7850b041a0eec26c93ca877729e42628a74875f0ebc1e383bb1d510ebe285850f075d0836284850b041a2a1453d84cd151d0836284850b1796083463f471789122b6237ec66908521a8c2c2926f235e45fc09246fb89de484a2f6c7110e0617c42f684638c861a7a03fc89d0fa2226c40d807e82cb118c94282a30dfe059237cc27b26e91bde32487352385190e325864309711bce1e7809c8de309ec7ca46ef8d663aea36ec41d11f9108e0c184e708451b5609b916126c91b4e0f493bd25291b462b586568d9f017468a46bd89aa3b6235cc1af183e16140dc46ad816e00aa353c18b272919ae5e786ed276d198e2b691428cc30f341d88539228518ae2a385850b06018401545a78b4a09141cd813e82a31cb408882b10cbe05422d0c7110e061a722cfc5a10a52167a2c3c587269d01c60388334802f005c2d34473802e11ca1d2c01707490e6e00b839a80bf005c02f4623802e42ea2fbc0170cc516c600b93c68b2f005c9dd4591802e4f822afc0171e15154e00b929a8aa3005c959454f802e32a2054c0170151153600b88528a97005c8bb4545802e4812028c01700a114f600b88a28a2f005c9194507802e476a281c0170bed137600b91548983005c8a9402b802e00aa25cc0170aa51246333866b092a0a0c34f443989da221a20ec015122d0e060ea8fae802b00540638380802b007400a807707010e162a385aa8703066c0ce8b0104160e040e981dd13350e060cd819d1e4e0744787437d8216131a199c801080d0c7629f85470b590c560c387be85ff0c4425c42fd830e0cca17dc30f10090bde2ae855e85d300e43d042e7816e0e12166c55d08390a4e08193c883c714240f141a78212069a124c4972601086e04292d48163005c10982c5016108663939220841b138c26e4147830a16c2088c72d1cb503161058f30815f15842e84029815e45e2011c02300520c7494093b881474b7c8dc821a80470834011819f033a00a491c82fb05ee366448a4023841a24ac463819f033a00a491c891302220b14011819b063a08647fb82cd049208bc0ca892f0bc2140c80480c50f62086c051814727da249c0b88551004e066c490842f200e10443e18924828f00a427893b8818b1f443c088430e5e061c0cf819d005248e4489812f03360fec80481470a2e246c2788921124e10e40624249918e0b1448a92df0fb21f4c3e887a91c36247c0578315095e0e44124892724aa4ee2124c4cb10ad0866162859705262442106c11100460054106820b012e067c0ce802924721ae2106c19f033a00a491c82c503d2233418682fb1b3225a2088c20d11de04440cf819d005248e410c82fb0b210446106819f033a00a491c82c50426066c48a892b11de08c411982f70e663fa417e81b10fa624443d481111a560df46ce891e841b067c0ce802924720924106896905ee0c740ce819f005248e417f88f8841b008c00a8097033e06740149239045e23e410682c5033606747f481b105d109261248301063a0b1410982e704660bfc47d890525be49443e989030f5234ac480924127710bfe0ce854c85cf0924180831d045e0b9c174c19d03363fa429f854705d2075482484210b510ba62cb88f485cf0674180819f204e066c7f48029058a06c411f8d9911e109260cf819d005248e412482f505f6366446742498b222312106cd9905f500a61628213041a08c412484c30052151425482c505ce4c3c17481e905fe2332174c4a90052152c2a2820d033a412c2e5897b11ca262c94987c71b550b9e12480290a8a12a410682c505d212440f482e70701124646684df12ed0ba646784df13110b9e2a2824905ce4ee4014854b05d212a21c0c0290a961514254820d033a412c2e5850685d30b1439382fd0fa61ea43e28d2b248225bc94a88d4849300a42a5854509520b140118015049223340f48097018e130429e88c4849300a42a5854509520834162819d070225a40f4812f252a411c3e687cb0f8a1e043d7889527421244456898b05d209221c0c54509520b146d587d30f521f1494a83810416) (ReplayFast.packedGroup 6 0x2ea370c71d038d0f8e32f83e28db71b6c37048498e120b5c15148478656042c1934625961e2b4c578862515d520864108fb0908b1cd4303484188ba073241cc455087520de21d84591699095612a82ee906b005c2d04573a5d615ca071c0e324311b863708366906720cc22a8457215920ce8538459219120c62298fac905f331c66584df150d20ae54b84d71525209e22c84572219112e227845108964452412c6710cda12e2411c20b1e6512fe02f84be840b08142a48262904309ac83948198e521cac633481386ce0bbc2848674901b0b64193480985b205fa3fac34109821d42058c16702ea02c409045038046140c3fa447580ba11d23ffc7ff101243cc33e90e6901319ec33f90ea8943128442e4807989a4d845334805822a046c0bf47ffa13e426c33c90968ff342546eb909286531fd4384832886af0d541ab90d689bb06bc0b8817f09ba1a923fac6490fdf1cd437347ed8cf6419a3f2c561078a1f6e31e88748fa71c2437f869c88db1f342368a5c8f9b0c3c1868a728ee3101c3ff81798fd645c40bc87708f972b7c186830f148d085e10b84068f8f427c13d8fa086671f841eb83328f7f00e42ae9383267621823ddca05063228c2236c31918210e2623683888f6f156c59947b5809215e49c444a3822e047c0bf446181ba00aa22fc0c9018205fa0aac841107a206c414845f08c21bd40aa84a2880704c43548402809f013c8cd47b187361e123d6c7ad14251ebe1978ed305111eb65ae83f716c91ea62b3803517211e86284825e8b4f229c21485810b59007600d801d0032168c2d3479d896e1e162df83b48eff12dc1da477d87ee2b8a0f2c2af036207923bbd393143d1dd6359813e8edf0cf412283668ed71d0434f47618a260d7a1facbb517560fd45d9448796d22d842438b648993137c2648a6a827304e409a802a88eb11d495744a582ce12923a9c33f020a05fa058c0f701f202c23a8c18f015a05fa0f2c1e50f3a4652307caed141a2bac205860e82cb093c18f816486b313941ac474b863e47a21b2c56906c91cc605882268e5f0874238471d80b6015c0bf471b85821f043b0426f84de388a389c667092a1a7a21dc71308763f6c2298fc6887710ec21e8fcc8e274ed47f0470d8cd21a72066c6ab060a03322e4c70516ce2d6c2e48b6a8e0b30e461a85cf18dd1b3e55e8ab3176e0ac455b4007800e1b3a2c3c0070b0d11e6003847887db001c1f644b3800e12ca21bc007086d17fe00385fe8baf001c2eb4089800e02221f0c00707c11bf600393b08dcb001c67e46b9800e4c6230dc0070c35185600386148d4b001c8a4461d800e47ea303c007278915960038d848a97001c8c84533800e340a287c0071ac9143600391f28a17001c3524509800e1872283c0070a95038e00380e280a3001c02844f7800e2d02265c007111911760038c1e8867001c283439d800e46121cac0072185036e00380da86cf001c38e417f800e05fa1acc721242d09a609786ab080507f637692b083eb0f5c0258c97080d06e600386cf071505f62c18d9a82f7384c1b341798a6614c41ce800906fd05ce04291a4800f001c0b5c03b018e01dc00c91a481e7150c29d85aa81df45b46eb40079b02142428684990cee001c9138ba11a3603bc34b932b1a5e3434219860902f103be33b800703ea1c1438983950d3a05cc0798d871afa00e4686400781de001c284850b09ee05ac0ee81f5076e2be40fe8031037239ec2b381ab0f261d8c0be839502f642f472b41b982d607740fa80ef000e14242858359244e35c40dc8e6711222be20dcc1b9076e05ac9138d710aca0e54398817c837303bc00385090a1613da0bec0f303ea34340f08bfd0f1a1d344088e7482f300e41344173872a132c0dc416b82f205ac0b980eb024105ce683817d02f21424286816b02e60d6470c84991a862e8470b803103ea19dc22e8697265638c470586091a9d117601881f5072a03cc0f08d7c886734bc68d84411a190d660bc816b0902049a152c5430ca909a60fa8d0d232e34ba036c0310092074c03641fd81de36d400341f583fa07d471882691bbe099413d874b1a8507d60fe82691bbe0994077800702f21c4c285850f0c3207d41ca81b9035e0a948a8825d04be008439786e305a607546db8d3b0a7215bc1da8e0b1c5638441df820b275d07d60fa817902d610ca134c26906b203bc0038d5303fa09b471843599c0a07f61ac845d03fa0e540ec81b883fb11740fe85650c0e1b920fec45d03eb15ac13280ef000e1c6c38681790e0a05cc38987511aa64a6415182a50c32296c0fa86b909720bb434b81fd0df9181e240845d02f205ac3898607035e0a943a9460788ba05e40b581b90ad6048c22e826501de001c38d870d02f21c140b987130ea2354c94c82a3054a18640fa8a5b0d7212e437e81fd05d90d661ac845d8c0e117406e8265228d117613382751c010d661ac81b90aca1434287871302f21dbc152924b0546186413282710ed603bc0038ba30a1a1b8c7218e391c7e1174573476f82f205ac3a9c75102450d661ac87528ed71c1438986530da21a8a3a9c72f01de001c6a9860784e609d46bd43598e2605e40d782a504ca03bc00387050a12142c5d0875104ce1d4c34e817b265609d41388ec71c023a4c73d8e5106b20374968857b0ad2097c16984f909ee)) (q (ReplayFast.packedGroup 6 0x144400a87f9268a0edc43d86608ff3158c1058feb2672415c13a896a8a233674107820b0b4a1cf49ea88d31e5222b40e8890110f507d6199822f045a031c6ce80610b4a17e405e930d0a2200c42f793512022404c1de8ffd03e9144605e93511eca3c544098f6286671804117822d0416031c6ce80610bf202f401c833311620f148f087e11002101c20688d3119e14442f743338c0208bc11680c71b3a01842fc80bd261a0f14107820b1b2e1f844008407115e068419981dd03a6233c3fc8ffa919f3fb41eb8fee8ff3074c0ee86772662086c169839d1e423ffc7fa844d1bc50cce1b18d970fc2200420387df0fd600e419981d111a6233c3fc48d39e5e0f5c79648cf8cee4cc410d82d3073a3d444688f39089a38da457c8af04ca2be2183c3071ed5233646682090fe6232c86948cda0aa3fcc465c56903a63a5a464d0e920c9231e5fa90169187348c7b5488fa03640743a4c3d7080e1d246c440f181e2434a10bcf711ed6223c7bb41a3917a00c49ef81a300d61d943f48d9721f2440c10b90168347068c0e99017203640741eb87da917b3c8c7b882171eed204e1de82168cc319847f49041042e410a237c45f08de0a7622f82ef053a204a456c0c71e1d085e6eb83d7042d0cce78a8f171e3200e419991e08cfb00c47f9905d20c2074c0fa4061a4ae01822f7c20b0bde074c45641b7877216e40db4257871a19f41c341f18db20caa0dbc07d07ae4e046eb4061917a08b495f806103e206dc0d7923524d205c42aa856b001e011c00c805b045e095c22f40f181e2082482e90610772223e1eb83078c7a365a078d04b21ba03c48704257817a095c855911b03ba09d47814257845a2f3c05e830704ae077418ed03b0412427212bcaef15a63c0c12b9370860f36742fc80bd11120edc6cb8e490fc2077440090b1080e0f5c18e90b484af0c1c31990f4836f095c2c185ad0aaa02f403081f1045e018c5808aef15a606dc80b90ab056e25aa0dbc22d00c62c0455785830b5a15ac2aa80bd036e2f841c680471c920edc91e41b795de3b7455f9003219e06dc447844284af02f403081f1045e4afc6ce82568fe73fcc104900c8f473fcc10881d30f462abc9e68ae284af4f7c018806316022bbc0358ad30eb61d9412b915b0fd21e343f990f9202e42ac15887968fe715a443a87f1076e0ee415b83b1216907c603088bd045a4afc2fc80bd00d208240f881af24e248d45e7926902e23dac7af856b1b3a3dc4007801900b6015c11780c902fe22241db8d970fc2200420383d7063a3dda0f8c061018e07c47b5467da47a0f3c25741f1845e07c42c185ad0ad63e0c69292bf1e9e2c0413a8aef15f219f41db87f31ef907c62b480391ee23c8c2bd804d1e9e2c0476e8aef15a60a3415b81f080d3031c79a4061917a08b405e820b041e031c774806100d248d4934856b008e230c82b9031118b077413a93e4918701a445e822d24d2082c063820f1dd201840238563017a0f1445247e5835e05c4461888880d3082c10785f9117a031c7748061017a23142c185ad0ad601a47f590570bde09d48184069817a1f948f083d50fd248443b2804700d12316105820f117a08b40638ee900c202f46ce822f118a3fac2f781d315de2b4c5578ae30e5a0adc6808344918b158c10580bd078a0ed44cb8fec876b01241da477f84163fb44cd804b03ba1fda1dac1d30fed018645e822d257e17e405e8f2b19fe3ca411780c923c20f143ef87e10fd6200420383d500c248d45e792690ad63cb400c871d07ae3cbc18ece47076a1dfc8e4926480c30c7495f80610b060e1c9ea8be11db9018678780c119fe3cb46eb8f2f0762021c1da80950982117c030805e91870b741e986db06551fce2c18e8108be032435c86030c021fcc91e84af071a0ecc23584b706cd23061058f2a917f082c79648bda57e08b46ab4015802a23f245dc4c10056036c09148b7833a181c2e088b6913b06742d1889d070e199c3b748b99afe090a45bc33f0972209428492a0916b17041b348b383ba3df2455c73d00820a0c3cd869f2772027c43484729013355c2e093311012010445547f3a4221fcc0dc48b18d221cf40ce933f0ede175c2e08412915f2ae4456cad315d62b8c557830721450e26003838902fd22ae19e82d3073a0a2225ac1c9038e14dc6c9447f82da11fc25a842e89571b3c5db82bb0955228e5e98d11114522a644e82d90371228e22e81c89143160433a489f831e154491d489d840207fc2a092f085eb0bd4608830317d5226e39b86e685eb0c3c17a8bfa81e301f42dc80f080df4e1c03740ef81de4e0a44ac6b92289224641282a2816b059c0ba80b5024e048c01e8076911b0b4c12e854908251a96914917b0d49221e0c8833b22d647e4352420788b2081a441c6910edd22062d185a527721dbc219832c90ff0104092487b8b461dbc219832a90f30254049855e8ca315ac30a865090ef112c7f046a58b0a1a922a8c0f90aa121ce020888890e3093c1954869810e1712404c085013d12c638887030d3d03a6074919881132024044401185ba12c400841cfa49a1a7433481ce90bf1afc75648579092181a12ac6b9013d04d6049802b065604d412a461b8c36486242ac2ef0655214e1d39178909b30445d28631181d0f7e23a83df02fd1c363a0870c9097001c1c640bb8042) (ReplayFast.packedGroup 6 0x211c791813d09b9018605e806900c241aa09ac01d0356181411692070192031c38c870b045e17e41bf88bf20660eec5ea800f008e1c740cd8557017a082c107803103c2410403587f7026a22243af904d0d8636441db91a9066e41621ddc01d03561814116920706fe40cc06388bf0bf202f42ab820b006207d47f6437f803a031c0d58605045a481c06485e50e32367411785f9017a0dfc5ea80190e3a0eec2ab8577066602f425b8847027a34c41f743bb8bf20074116822f1b3a06ac30285e5018e0dfc38c80c917aa1c747d492070bce1c4405e882309ea211c16a92a086ff481c05e837f0aae15dc1dd83b5066602f41f7c20b0a210eee1bf8577077602f419943bba40e23041e283bb047f00e411f43bb841622b21bfd207017a4f5c1bf83b50416204c82f43b5879a0ec21bfd20727ae208c05e820b076a414a183c0390af208fe0ea87b68357367400e822f045a17e438087070e6e1cf43a180c7060e06ac7b89127017a00c42ae81e103ea01ec5718aaf15a62bac10483ba835702f411f81ab07de0ccc02590cb20d600c40ee820900d643c43ad87eb0b7e14a42aa837f07ae450c89745bf83ba3c0c132832e87df02f41f74591876244ba1f7ccc50096018486581dd1e062bbc15b8ad2835708fc79a8f8107de08247af81bd0aba077c9c1885910c61fac3ca8d91065e3ddc13283d710b606aa1f7cf810aee3dac7c08f4f0072077c5718aeb07de1eda11fc0c90182355c2a0933103ce08fc7b6807a866715740304307803a031c3a187370e0e1c046ce822f045a0ccc1834513806607d2183c3070a2504d605e8889065e04d413280471e05144e45f820b00f6078482d43338bf20074116822f1b3a1c0438387370e7a1d0c06383328a230d5479788d30b6a0ef43b844f58416158c1078061209112de105820f1e510ea61de874886670c1c05e833286930b5419543338416158c199804b00c240e40ee88c51e0641b413286528667082c0de8f3303be01ea183c0c901820c1a030c03100c10c1e6ab85412662079c11f8bd300f50b7601881f480f72b8c5578ad315d601ec578423f839217fc95041f583b61ed20f5c27d10a906e60398139065503c64538edc814f14dc2a1864e80f734ac8dc834880c30784738402790fe164200ec601003a021c03d866300c208b45e780270b4a168c2fc80bd045e031c00a80a707aa03c40dc833f067a05c40a081eb03a6110c6fd8abf047e2b2a0dcc0bd0bf201842d185a5004e08b403d8bcf003a198c043873d018e005411780a707aa03c423881b90e1216fc1cd919f076e21ec46641b98a1a175c23a921481e312dc18385bf07360edc1d940a7802a11c40438663179e16942d1873d070e1ec433381f5096e14343b7820902e20504725844304ca0c9a051c2091ebd007603d80610b4a12bc908800f22c61804030807b095e009c05e80c9003a0ccc0b88ea502820ee4465401d80c20324116807b095e48447278bcf004e168c69284b7003a06e203dc02700c208b42d285a30e7a02f46ce80c70c0203c40438663002a1ec4303920f096e028c0b8814100f6232c0208da28147018401382dd018e180407886630b46021c6ce85a5002a1ec4116873d0c0e483c25b80bd03ea0824117850d0bae0e74239930d16022b8c5578ad315d6029c2f183ef01462b8446583cf0752443c8898a610ec112de7b58d250bae0e747be8f8316023d3c226827509e907d682a8f351fe61e8c2218271207503c606486010182009c16e80c700c208b439e85f9017a00540788043268a0edc04981a3117a19f444781d3155e07a4565876f048a07d20d1c5a30e7a12da078c061002a0324300822f0182009c16e80c7045a168c39e85f9017a144410481a3241e49a43348607001e006407887e509b9068e2fc802705ba031c05e82170a22018400a86011b3a08b439e81a3118e074c5718aaf07de07a45758acb11064c3210bc8c3042d144682e90551e6a41842b483d707721f6a25bd20f24d2137400e860685bb36740138061045a1cf42fc80bd03ce4cfc0428471260a355c45880c7045e17049868607073a483c5808ae3155e2b4c5758d2b07de1eac0d187a5269a08448e487cc83eb1714239402780c208b405e820b03ea19843318471018e1444331820b08e2031c77480c90c0208bc5e7820f0ac6168c39e85f9017a17bc1ea82dd1fd640fc46081d3009225ac013806b04ca4c34827875f15d6200c289840720a20edc440866704ad0b761e2863d23c1009e04385a50b461cf434885d71d0233e416e84b710f6009c09f466183ea082c030822d0b4a1cf405e84af1c9e484400780470c0222742f781711b8a33fc0e983bd267a458c0a045ef81920cce2d183870cce4844003801d0a1907d6030822d0b4a168c6ce81f50666021c0cd81af241e1ec40b886690a190cce0fa86630416031c05e822d08e20ccc288c17119fe0ed40a04333817a01846ce80c703ea198c1168471010e16942d18333045e180400a87b10bae0e7498687f90bde1dfa199c22d08e2198c043820b0b4a168c79588ad045e180400a83c50f62175c98693d503a222ba0fac20b00c21cf42fc80bd045a1804064833303ea483c9348607003a1c72199c171267e37044098dc483eb1804117820b018e367410780610b4a1cf42fc80bd066607d434b86911162))) (q (q (ReplayFast.packedGroup 6 0x8b40c780c7058e0cfc082917b242a03e407b80a904990b1e5ee920f022e2c041e28b5a82730f1458041179ffa3d0a065d0bf03c23d2202ec05d06fa08bc03581aa80e714dc8b7405d802a08bc116805d1542063c1be832b067a2f4c370813d06fd017602e81f5022e01d403980c301960054254822f02fe04e40dc8847098d017600a84a9097a01741168015256a12d45e98aa080bb06cc00a84a900ba12ec116931d0186032c1be83b7261a0054254822f0bf201d40dc835f090e3b74163435f83ea1f0a163d0bf1ffe0c1c852405d86fa01720dbc10b0c09017602e85e9036e063c14991b326fe0d7a0dbc5e90bce38b41af405d802a12a40db818f052648548fc812502ee15441af8d8300b906de0d98015095208bc06580c3036e07d403a81b90f860d7c0538d8e836f030c065930d03660054254822f03ea0a4c03a81b911761f0c2a58021090e0d7c5c783791b1e12bc1d6854308620b1c0db435fa61a005423241b3802a12a4117873d071218042d281b3067e19a443d41b3871218041328015095208bc11685f9241e124436183230c92188c9cb84c306be0edc940840d0902175c0b88be91646110c58083db269a21b40a087950365110e3249323023a05c49ec934703a20cc2206c015095212f21afc4910c920e2400a84a90c464e5c26186010b260994117822d017a103424085d7268a05c40a092cf06be13049ad80f92046110c69144c180c60792248d2cf0712180439e8015095208bc24886910ede0caa248c0150952124425ec0c709770a4c0c78125012615420f2cb4f15422c845b281e5167d12ae0ee81d11e3912461c485a30e7a00540c7829309220e34232cd9d237d1036300822d018e2024455812487130054254873d0c0a17942f386430b4105460a8840d0711117632d8b4f16d22fb4526415196aa2c945538b43170e06c40a8440d8a2a2d3c5b4938f167d101e0d781c907df05c422e43d98a82152433a839487772dac5b48a4d16c22d7c3418b62876b161c4254389969e35445b2437f96d62d3c526880f16c506de5b68b7716a606dc916435f96de48b45a8407195962afc5748ae700e22b921a4d1af00321ec219bcffb03aa426a09cc1390945017e02f84ba86674bcc52142dd85da0bd2153cd83004d09364398804847f0b8c07282628413137c53341ef9e96078486241b7a5be136c3eb8be5197a206c23241ab865e0cac077c24f24f5032626c84d7148d01ee24091b3161d01be19e817e80c32af4255401d8046005c3734015803a005439e8605231601842e1849526a9005600e80c7045a01845e7822f0bf202f400a80c901de01ec7b687cb1eda3d7c878900d0aba01ba03dc015003a031c1168061179e17e405e807b035612dc0b0855705b90586107820b209103be39b86050e1634a2037c57900dd032600e8cc5002a032406080c700d608b40308bcf045e17e405e88a717a605840db87cb01de06ac25b823f157a25aa077c0ef0fe60b747af416183ea032406080c70e6e462c30285e7021607bc91d81358082159202ec0c90182117c3e18d32802b00741168061018203240fa805d179e031c00a806b045e17e405e88a71dba058202ec0851aae0224958854103dd0056178801d03ea01ac1168061179e08bc104801508be01741268349054e04ac00e80c7045a01845e7822f17a63b7409a424d803a3644257806126aa131a09ac22f026a1894261930e80bb00740fa801508be08bc02e807b069201ac1168061179e0a9c06385f90499017600e807b018e01ac1168061179e08bc2fc80bd0e6e18144538bd3047e042c3674015841201ec00e80c7045a01845e7822f0bf2017425e8333008600520f5c1eb065d005600a8d331b061302199c105049b02f476e823f998a06f44cd93390a262c5a104c01d03ea032406080c7045a01845e782090f85085e1af84c926c229ca104c12b020e2f4c91d8d9f147e2bac57780eb203e2b920fac7070e32181203dc01d01920304063806b045a01845e7822f03ce4cfc0428d5726624ac42a084cb072a1d0c0f7808900f611b432241ef80ba041c1c741b79aae152429c8541010a4ac4998933f115202140ce802707160e24007922905be159432782868357082c1078fe882c306f44cd90cb006215740fa413595de2b4c0f78a3e81df41ac10490f08147028c79a40d3a05e082c84e406b8e021f3a034c32b065e093c1774061803a08bc11685f91b3a06ac30280c7019204d403091271ee2481c82e8e8b0e32177405e80310aba078410481f521ba406c7d48bd5051a003c023801900b61c7403582550eb61d7c3b28847076e1ecc8b8880310c60b0c09e82d51c92101c206859b0b3e34c484090f907b228f439585310aea44741e8824d26ca448c069816080c3007406381350356181411692070bca36742fc80bd00c20ed403480ef066603bc025912f00621d241db923d17aa3db4812806b1726375a077cf811eee15743a483b7247a2f547b680ef1e4501a605e8069066641aa030c01d018e04d40d58605045a032406085e70bca367411785f9017a005410b8333240e33140308719017a445c10490f1036e2f5400780190e3a222442383b7027a1d24698912e836f012c7b690251c9206dc1db8590842f481c6628061017a3e047b58577042e082404383b11a623d7c1db8095047e) (ReplayFast.packedGroup 6 0x2f3a2a7c1dd1ef51536042853584424c12062c1dd018914ae0e88f0088671a4c34684328a53005450d4433886618543684233867608ca28acf4b0d8a3d3a289cf41041e3d3a288c0e104c1140e2a783e48683140c6264233868208c61198230838719a40e143a987520eb20e1c54503850d261a4838c8a07354460241c3838610ca21dc23124d608ea119c01504650d263608586868f183437641e380d644c40f18230866b1b6428740e181c20cd2116c22d0876115c1a442cf8e7e0d1a12ecaa116d216545b341c383860b3a072d37d0c3201be07280e100de097227ac7350d39137600b84f889b7181c42044cf899e11c2269c1a3169d11de23b836689a3150429c85aa899f4b9429544c9851621c414444c189b2135c53944bd8e121bfc34d44bba376106225acf3d186512be5a48a6c89232b8461b85951869121e276851908e71b041f7446f84f24d5a232d271110d118e39e876e80ff133c03f402582ce009222ecbbd166102ae8e780aa88a3114441341378ac604da218c4e70861112e395871687270f3c1c9423f8c4208fa1f7c1af07dd110e2688682887f0c145624431860a47da206c1db1b950f6e94c854c87b309dc13c8fb287770f141dc90b48753111c1d443ad875a112c29a417b806e05ea1d6d10d2222115c7e443a9889a21da1afcb0716160c54521434b9122066c14f4349887e20e488543378a8200648d7433581ca05fa184c8fd004d0bce2d1873d08e6118a163ca3f15e20c44569429d8e7a1a7206ac0d51eb508be2a485c111420d9a0d8cad3172a06c45e6422d969a20dc921843a836f29545d283111771035687680d521b106965b48b4f05622cfa0c6c6670bf5054628b8366815705445258b58813f129c0c7871d0ea246ba03ac041013d017638e91ae802b01d400a822f169e017400a830901560d2402e82f1031a4b3c117822d036e4afc16393d0831b02ac00a822d00ba1d0c98692cf0902124c117835f03461bec0c6872d149a06141a587d710362d7c59f8b61066a2d8a0c6cb2716f22df45a28b810362207419a40ab845e00545a7805d002a08bc11681a5053a164c300860307520cdc157834901561ad40c68b3505e62d2a055c2af05e21ba444d84c31aa22c94055837d8c2a4aa219bc3a9053a180c2c981a500ba0054117822d257e0d241788b65031a0d7c15d8a51058f093c5ff418d831a35442618336853b069402e82f1002a0d241d4837d055e0b1c14e437d86fa0d221d4c1a5002a0e265af8b6509122da2157c2b505762eda0d2c05d05e20054254873d071218042d285a306921b0c3118503108a226c00e82af073a16cc713932702822cbc0d283c51bed0e2600a805d05e20d241948309965e0c2452642af856a0abc594434980ba00540d1433785e21ba437586b50c4e1a1c52842c7858e3542185c5170c090b1e26181b98e6e06e214ecb350612293a0dcd1310dd106de3a181b683472dac1888a4c82a30c2c1848a5281570cfc0b881b11685017600a8aa100ba08bc116801502a2031c0c781b91916068c1af825722f604149349215001e02ac995824d076e159413281dd03cb4d5c7a941a3818e06e4645818f00ba08b400a85f91e8242740d181d31ff64cac35241b9818e06e20d1cf41212200cc2b083c523c21f8c8d48ac9236240bc238909482a3017400a84a9045a054430081e5031e0a7412b9269001e006405581a284af077412b429d83ca05442d185a50c021cf402e8015095208b42fc80bd1e8242740e98ffb241e2f3c30388b71b3a424c1a4902f0752425212bc1d11e25079600a822d045e018c0a88593259e49c42d285a703c905460a881b980ba06ca0a8c73d00ba08b40a88ff10c0906ce0d981df03ba3d720d9d09b03c23d020a8c33703be074480540c381f203dc0154075802a2a8202ec0151542017400a84a9018e322c03a8879031e030404a856480eb063c0638c8b00ea04148bd887308bd01d602e80c3018e322c301860100ea08bc11680c1065e0c9c91e850b0d6a16040a8824d247648a4083846f07b2355a0a8c0c1031e47e409291b30a0e0a72061c05d045e08b40c780c71a222f4c061832f098e1c445ea927b0e3a211c12c8d48818708bc1168fa9098e0cba054c4d3065d01d602e8075018e322c05485a50c021cf400a84a9045e21e443d8691242a04048a340a9a59e168c2d28601002a12a405491bf0c4610cc6ce839d0cce095c53040a9845e0cba03ac73d00ba08b4688818f00ea2f4c0548669220e1a7430c8d490e3a044203ac07501861cf400a84a9045e01ac302869d0d4617942f384a3002e06e2054c22d015104465ea860481531cf489888a280bb00540a881b300ba164c0c78aab045e2a7c39684a9018e0b1c08882b1153645ec51d80eb01f203dc0c280a90cb21d4c3ec812b274d044639683450fae222c34481110cb61ee454d42c7831e1204986807a82a3017400a84a902a24c8c9a2932b10f105460d98015095208bc16380c702a212ec43c827d06be466424c930f25fa13b426183ba82a3031c16381b300ba164c00a84a9045e05442a984bb10f2120413e845d0545054606382c700ba164c0d98015095208bc116920f031e12ec43c811501f203dc05480930aa218ac9b18151261e124c12b4151890205421afcee316ae0abc5a242c780ba06cc00a84a9045e)) (q (ReplayFast.packedGroup 6 0x1432232c50f027510c600a843a87670ecc28543bb8db20fb21d9c6dd0bca179c41a43898d1e009a1b0cc4714620fdc635431d949a0c145a340a3896e028a0dbc73d0dba118c372410f821e06da11ec18b047906de05b938c815702ac0db430990663e8c4188fb285e74cfc45a8412847316dc11c408b81160eca177c77718150b7658b90ca856f291418c8b1a855f40e48188fe7006e146a153d09b1e8242447fd80330a350a4e85890cb21561efc7a7424586d20d843db42439602077431241f3a67242aa069c31d041e034a04cc6b9013107ae2b1932d035906967a8827b1e09068e30a8296824f0a1c96d828a81eb35fc2c840ad855e2b4c55c82b715dd00368c3800c813f0eec85090aa80e7006c2ff4027813e009c0f9823b01ea07cc05691f9004e064c3a98073034a027c0f98127047604948fc80730952009c97c862d0dfe09140f5825d169e068c84d412780e612a401391d5024d01ce0398ef3004d07ce8ea802682ef2bb42e58af080bb0fbc02e407380e6009c8ea823104260b148fc8125048a469c37f873903d5027e293802680e7008c01391e923f2064c056875302ee0054039862d1dba027a0bbc5270475049e11891f902ee009c0c980ad02fe040c3a993a5024e091411341278e06469a04fc02723d211b4382909c80f71d0c9354073831e1a32014c0450ac9009e039807b0b8602b404f8243046207cc0938029031e009c6c180930b39090e092807300f61a8490a810108420a0c8a3409f824e08ec039807b0b8602b40bb91f924021d048da8127005206441da82ee80f701ec1188213058a049c11d818f0052009c04380930dda167203dc029154201ec6cc812502ee0644056813480f7064412182dd236a01ec0938029013e2c644848b1d004e0fec0498afa813f0494039809f0526007c2b9820b0c9d090e09382350dba064412185f5054d0b760ce824485270a0c329407b824e02b414982dd00f608ec56092150bc604145e883ea80f70a4c014819100f50b76149812700520b7411d818f00f701ec2188aa085bb049c014812501d647e40c8916b236a0d4490d871f0dfe0bb416e8029161e10c216ecaa715562aa45518a3b15362ab454e85010bbe061c32f84df23a6207a149c023048b04949158085031e009a121c029066d049e09282430bd200546c19144818b0bcc1f54073818a063c03980290612024c80240c5852601cc12280ad047608d40c8916b024e040c9d280c5044d0a4e0bb80ad024a0b74149818f0a0d0b7616e807302ee02b401491f9047608d40c8822105e60bbe1f58f6685bb01cc08391b5242a08ea0bbc16902ee049a122c0730b5d03a65558a9b055a2a62039c0ad005200543008073048a08c4113869b01d22b6c1f5833681d31804301823301d219cc8c48d7f096619aa122c0ad0c0247e411991b503220bcc1f582438052032e00a8336816b2bbc55f82ad157102b60b391cc813f00a45874073802a032a014c0290462027c09280730d422f4c10e92010b8608cc8fc80ad0476488c149915109b60bbc39a832b27a206ca056c09f00e62f4c90085c30466005439e8b3909b5027e0928029083a01cc11991f9015a16148f7809f04762ce439e93a509b6441c3cd824514b502b6119812500e600a41188041016a0054149818f015a031434440b5846208ec05a91810c02089a014c073046647e40c8916b0e8200a4900853317a500a60c880730052090c00a80c505b90bce2c1884a85bb107401380931b0646fa014c191024e040c8b593a502ea46d420e823323f22c041218015004e024c043802905ba3664382402980520f9c2bf884a85bb06841fa42438322049c081916b274a0494080817500e6108420e80cb228a021c8a382830f3612c42e2822705e608d2065d22b02490316258856b256d01ce06280cb095608c42328225043a1074119812523f2090c022838900e6161c11d806b2262131c0d582dd0365161e0928243008a12ac2328231083a08cc8fc858700e7027c3fa809300e5161e0228b3925b20732121c243020a485423280c5019604948a280870cd622e2157c2af181e0ae45d24243818a032c1c480c5095608c42328bd1044a08741218125008210748fc80150fea024c043840b17ba161c99c83bb0969090e23280c517a2032c59c81cd0b1a4b3412144ab818a46d412180ca88cb2f4c062c6a3095648d409285af08ca08c410e80150c0245140438d830cd635fc3d68243018a087a351c4ab0b5e005434d44ab8b5e0494300801508ca08c405a922b044d11968da822b08ca090c255469b96724e92346c093004d1a2628385e28d0f074478a468385720aac5a2467d8e6a136c2f1466387d602dc93446618bfa167a255c4ab11a1193e3f690628c7f2bb4506840115d5031606288b2817317d405c454f95c228341fe8aea8197032c0ef854e88632324107820b208902e605c8226866f28343be8aea840307a421841ff843a0dcc118816504020cdc0ff463d844e08c231cc0870f0918960e8820b1e1d183627c83d301390dce10e83728bff006409f871c8bdf0c7c11493308bc708c411d80ad044d00de01980371e0916a62b585a88bbb16f42e0839c8b7f03841314007827e001a2cac08707a51646766847c8b0f432c0f08f4e8a5b18fc296863885831f0416045758b961c8c35e45538456) (ReplayFast.packedGroup 6 0x260c2a180a71dea049a064c49917a6043c57b82b701921b2409e84f88877005405e81b309222f3c307430182564f0407b849909020bc41a7830117a628fc5778ae515d620643094301979e3ea42038301087507a60f4843e868b0d1411881f1002a3b740698ad4895306cc26f4345846207c411980c1031e4f04402812b01d600541788143031e4f041198115018204d414182f10d7208c410982c50aa207c4402812b049a03dc07580150646042c2ff86ef0e3e3b749d484af09520d120c2c6b90082067a0a1d3a9095e06140a1877b0faa4b7c6d5925b19cd137e00a80bd0c1d136e52a8b2f174a2ecc9248bac88c32f4c7b34431802a16ba046c08d05b2203409f8431065507be34b85ae83af11840f7413d827a0312085c0151b32042c2f1406786623e244c8804903ae1c6c03344b58466366433e42a58a6e0a92072d17b245203940544341a2f648a403780a881d31b6c07484f885bf201c1a04205811a038416f82048607023416f8ab50a21092e12583028953061495144918c8a043c7b3447f82ee2a8218ec01506390fa6914833b031e005411486e117a60c7680288fd10f10c0e15f8e9b1585031618e80c514e60c0c52b431d863a2daa068c5af09221934068420789920cba068d0a9219a42e47d780d1040d089e56d822701724d521a5d23107d20d2a23bc55908ed0956119825488ef19e431b4473877a3622234c20b207d0cf619e87a0838b07141ed44659e0e07847e0446183ba077c7bf4437a4e210da1d4c48107510c6e190831a811f023c3ce419f833e118221dc70908fd10de9ad86a488071354201443189e21bda00ec73500390f7e38a83de8857137c5bb41538bb628540a98a1682bb17840ae440d8a6a0d9a204cd9904750d1e1a380b887f7150c33692a087b30fec1ec87c687f709cc13882751f890f9e7a88f4308823d1a1f2c0e104b50f768bc83e70be20e32157c2af17690e6e029840885c71bb45e782e2816702cc1f5433d867a096a1a4c02b0166214a19ac739242507d603991ae819303240fa42db905e20ac26c84e519d103ee16d914d07fe0fec51540bba2fe159405d80fa8667146423b4301835e05c42a190b70df90bb69d584b507f64faa171c3e707ca02dc5ea40b381661ab216dca2118690abe50d840117650a9e5da8a1b07fe2ea2149c17f05c61442125c24b0ace157488c425f946231bc1fc8c46848711cc8d7422f845e13942718afc845f291c2708a4083eb0ccc583406f80de097a0f8d2e517a202e20e3c2731f7d05d66ee85d4803307241f786b5035e05c40e481c70dc20fbc00c801b0ee90316180831917f5019606280650e7a009c24b80152316090a078c31f0841031603280c5004e005411981f102ce05d444a84a4818b01940138691092e12542d285a30dba0cec2868479073618040c8833b002a03c430680c50c7107c630082311162089a0b4c1691db9078e53683f714c9032e39b926a8163084c20640078692006400d800680cb00540328041228a3b0c040802704662012032c0b100ca032c39b8430819701940928481002a0274058843b04621d0c5e98aa10f96032c92e81e315dd019603281910e8a497c9e0406580ca02c40fa80f1808200547619145004e02044024065802a027403281f1016201ac07841f1816248a49ad81f1094a0bc40c887c327824bf42768bd3147e2bbc5738ae515e2110c57441e3947e2bac51a8ae880cb0054058822f03c602c41e784a500ca0054121cbd3066d08be058922926b6129489883b70bf206443a2822b0f860ed4302920717a60a4c1578aa083e307c4058806b114e184476e41f1816207c2101c09f15c107c63089229002a17e404e83b7226207c49e882ed010a14d45e984c7058d07c67b482a683470cd409d41a1832645ea0b4c825114d05065698aef157e2bc451f83e315c903a6195827d10bd02c605880e6818b48a425280c4816302c41db8603234e064c00a81410162367c3018015029e05a497e81930c024d6c8bd81a303e2068410180e9048602d2101c085045e080a0d0c22b00c105a60588603234e064c00a816922f606820b4c3b7028304540b4889504ca05046458af8834302c46cf860324be13b400a814f08564bf4300935b03460cc40f88b5f175a068457241f18c06180414582890a1212a4131418189b23542073c015013902c6058860109b600540738169094a18f2073c0e7030102c607384db0c02060411880b1044d060600a922b278105a68a3814f80263972073c16902ce136c3018601004e08c43aa84810236089c0a780e7064e0cbc69f81f105b6142c8e492311142130c030846906620d02073c14f09b602b40b48027029e4afc300816709b608c4113841308ca00548c08013167212043aa81810c06164c1ee825f05c22f84453850f1136039c32d838d07d61eb42898f21109a482474792dc87bb046c0b4816320fa0f7490e84f9086e08b45d644658c06180409d86510b02142a0a7c60102ce136c1188227004e046c95f81690c06053c28041f18276143c16d81f0829f104c10d8465029d14060b38231044e046c95f816908260a2c14282e108c903a60748683176e0acc59444db804e064419d801509324f04083889489a7045444a44b381ba1b92236c46d09a50abe10582ae896310b419844ab878a3f0a254c8a105ae)))) (q (q (q (ReplayFast.packedGroup 6 0x50600381178076452a080c10120fe045c7cf9075051209cc55c411780ea3fe40e993231e7d04067cf803500ea3fe42b4836b0fd21e5483a81d1174d01e601d8dff20ea0b3476181011f3d01d608b821d205a084c6f58f3f211e41d40ee80310ac6082c2db81a90f161e4c8b487e710de07dc8428079028201d47cf82890829050601883cd23c241fa09cc11b027104fe105908e827b19a427a4117822e001c30b8230826b001c0a74117a0ea045c84681351e7e15746ff8bcf0462009c841834d009637c47cf8139800e134a09ad26f263a14dc082834a822f045c094c0070469045e93480151671043e2b083c502e9042e991907e820700ec761919310761872080d1450102152a05fc189017d03a6682826081cb11ac1da40e382ae052206dc59709790346003823a81934b5420640c58b6e07e2060c4550792083205ecb67142610045b240b598760fe451240778026006c03b40a9870611f204fc3d10dd5025637a8684812729c46078c63101e31c2047c579037d001e0638007004d023635085fb0cad01be21a92a880c30f6426d4007818e001a015c18509b2135c5294007831e00540608007267e0184283813500561254249843103fe043c230402b831e0304003933f00c204d440280db049a021429a81ff00de00ac2148205050e17bc046406f80c2001c99f80c1031e04d40ff824d03ce005424c92a708622f4c5778a3f15422b9457881770632139431784850f4e0842033c5570bfa12846df406180de001c0428535267e063c8bd80610452355c2138067092e175c1f440678a92150433a83670e8e1262030c007010a067443c853500c2102c00a8067000e02140ce855f0086018443c84cf031e45ec00a8431084a3b745e9820280df041c91d4061800e021429a819d0182063c090887900c100ae99f868f0d2a00ac1f64067892e0bb2030c1070206040499f808515b634cc740847500c207f41a385432416486498190710666126439a84fc80c302146ab92b10a820e2a015c2e505e5001e00a8067092e16bc06080670926063c0308115008209541198135254e001c1db86b901b6125c24080bd011e1b74015936300de08a497d874b0872121c0fa406f808e08c40e08edd00de331407140078466063c11382310e8e1d2c21c8006811f01840608233031e019c08a804104aa4a9c35c80db092e124c24080151b224d44274853b0a7e149497d802b0dfe1c0c118913d0bc6070476e814102860dfa037cb5f167e2d3c5b48a4d07c62daa030c067092e124c030813d00de1b7443c9229031e45ec1198015011e08a497d8d990e961b8426185c917a62bbc5768aa1155e2bc4565872902b9023e0c78121020645ec00a80bd04623b7410992e5011e024c2e480a71d9a2962049c233066a1ce408586d71081023e76e8265051210b419880d1189e0fc461d406f831e04840818233092603041138d331d0211d411883ab0be20f742a392fb10f20cca030c23300ce125c24980c1031e005405e8093250645ec9148061045247a497d86e123e22f4c05a8ab900de12c45724061a2f64a0c1188061044e4b9404780d304ba2d6c85483c52195023e914917b250603941a080a90a9210b41d88331011d024e0338497031e02f40498095254e194c090813d10f2471c20e806f11e1023e6168c0517ae3144158809e80df092c15f83c50df2423c1358fe480cf031492b80c10902063c00a8067008204540378677092a1a5c064826501ee023c19d8343045210846cc80f1049a201435c80f305e209f41db812b0c56487c88385ab241e14fc2a88047025202f4074811716022294120813907ce074478d8f248273133409f836c822f0a0c78187f107ce0b043c840e9817a045c09c80e8822f2bac5788315147d03a63438116811f063c06080c524ae019c03784950d2e03243488115008208cc1188255100a1ae4109822725ca0b142a8936323de07042eb823f011e0a1c07483d2827318a40ee80e3837a22940f940c9846604d2037c4310189019e06292570182063c00a917b0242040408180c9068608a49d282b70cee1a5c07982dd00ce0a24078826280cf063c9ad8121020e038c8bd80bd00de04e45d689910062019a09cc18f22f60afc18e813905f10b760c780150126025443c839707090ade0c793bf024104a62b481288193063c090810322f6031400a93a5046202e410980c885070d7c566812f148506165c484e5149d050e0de81e105b904fe1058f36824f40dc10590c6818b063c11980c5027e10841188127020a45ec883842903820612093c0c5027e108411884950182089c0118233031e049c08a81350d720ca444f9363044a11b4254413f818a08cc060818f027e45ec883827d026904fe0628495046603040c78015017a0adc08a813501ee093440282830d7204ac2d087d30602050c114874101e2101c34e813f17a6199456e83870c1d050e07582f1046207c40a143018466063c00a87350646042c37785ff09690ade09383e90461049e00a8126827b4a0c9a8853f10f1049e10981f101930b1443c82ec818b08cc060818f278212640208115026a1ae4064919917c219cc8de83db04fa07041188d9906a21c0c062843a819308cc060818f2782201408a86b9026a00541a282291b320c0401183510aa21c043818499002a10ec0648bcf0392) (ReplayFast.packedGroup 6 0x1247838deb00d902c61e280b080db3e1c0368fb702821f7c3f487eb22b61e5420c83d5000e3e840e88b2b0f2e1fc419b8213051a0aa48f481b0828300e48f08fc2816317f4183406d80920504783404980da3f040588d950fc21d34031846515f209947e1819d04163e44019800700923e1c10e83a1046a17e4108859f0d8619dc31885d9022d02c67e1819d04163e440368fc10ac20efc2e68fb90e5e11c40588f86833b01b40318465033901b6036818580c6009a036c06300da0b040c242d184162b220c2c36309563f0c57c93af041606147c842c584660df20c2c23304ca180c3008fa100ca0f641338373074206147cb829b099501b67e184ab0066478416093af04163e443f48765000e45d40368f86858307747d042bf88a6045a0cec19d1f850ade7c38fb7048e3e42158c00722e904fe09f8234816b0894934405b8466016a04dd2fd03263bcc05a9291098613b415b8a67013630846658cc30e5a0ac204dca67056e064c05a929109da130c6028c4b0e4e04c404d8b5e801b17a400686c6856f299c05a822b03264a4427684c31de64bf40038c53173228946288c4b16be060c390813106324e8420187790c3e1f143a5929517e50ac6098809b16f502d615092fd000e314c5338c4f016a326c625857516bd0a860038a2485270b343c8884f04e619ec22b86c50a5902263c8884f011105d62db817485070e047c2424d849a4f8a12eca0b002a2b3a12ac3ad08a20ea422a913884a7001c8c0424d841e11a2125caf115962b8c3698a3e848b19e423b85310b31090e1ba85371b35001600281ac848309fc6ac423f876e4a0c28e4229800e02720fec233027106be38781fc82e3001c915405780ae0f2a054c66f0151054636e81af02e21cdc0a842118aae0912102c56b0865070e19f81c283471b7c0d141758ac205d20fec621052507e61198894801b160c00641f589e6121a0f3c007140d076e5d98bab07ea0fdc29441cf808a45620e0c7290e4631c209fc13f046100ae526802b08562dea0dfc5fd0f9106560ca872b0e5a302a0cacc690e66303a0bcc20b2079045e0bc8117032a009a08bc1791fbe3f9408b8fe31f661a840ef867f0bfa2c720cec3c5275d05e67f281bf1fc617f40ce8fd102f23f341e2811703823c340248f8d0cd60b8c6f98fce837f35dc0bc8fcd1fca065478681bf03ce082c7c980850a6a083c7e2821b0bae0f1457c8117042a3ecc0fe8412837f3f940ce8fd10b6a05e47e683c5039e15846fc81bf1fc5073e0bc80391f9906fe7f281791f9a0f140ca81db1e1906767f281791f9a0f140ce8fe3037e4ebc7d98fe502f23f341e28af90416073a0cecfe502f23f341e281f5033a3c320fac1791f9a045c0e041db83ce4eba0dfc19503f10126024856103b64d620cecfe502f23f340f0819d275e082c3978f9282f3495c00381bf1e1a05e40df8f0d1fc607541cd8f8c837f07d40df8fe283eb3f8c102819d03ea3f92102cfe3022e078455441fd84ce0b4c0264117822e3c341088fcd00663f948f087e90f2a0f142b08205035207d40fe4211802a08447c9822780864602108c2051fca082c5504205822e07e678681e783ba3eca08bc015032a3f8c08b805500a63f3c7c681e703aa05e208bc1171f9e07e40f34117802a045a0f3cfcd007206547f180150bf215dc0f387b7076e0eba0f3c1951fc607540f342038ada48d20fec5611e1a21d43f4876500da3e320facd770416083c7c9805b1f8907060fa81951fc6001c0e081bf186907e601f877283ef175c01341f5876e3f940f381951fc617f40ea83071f9a031c0bcc1951fc6157495a83b705a23f3c1aa8577079a3f947e885b51b7e0f5c0bc8858839f0f641338f93112e01320cad3231f9a001c0ca81c1876e0ee40e08fd0832b05040ca83d526463f342b480391f9e4b94938836909763e320cad3231f9a06547f293231f9a393c7e781cf03cf37ac7c641cf9f6600e42b483690fbe456c0e893af15f21e5c105826507b2099c1468f93111a01320e0c03b01b106fe2fe8fe4833b3e340ed85791fca2044430876300d906561e28fe4831f0e341f541858d2e194202ccadb01720164113417d8e8a08ac1214177a4960a820b3c73d0d3d057606f914682af126c9c84155884208ea0a4c29d0475050e0038429220e122c0298437039e186403b8260827f1cec0ca83508237099424f83d8822b094c1fd40098012011c0fb8213235d042e2418411098a055480a40898c12383202dc21d073208c402b805b069a0222080c21d074207fc1b98427240e106c42292aa81af1cf4935409982ce49b203cc0070236045404c40758b5e48d4032404d809a423403a8ff903aa15e403c8f3f00da1d944318811211d01e600380751ff20134846857903aa157484785fd0b36218c3ca8078809b001c03a8ff902023cfc02481d3009a042c83f856901ae4d62085d32b0099040608580751ff204040e890748203013400380d71b2e1f7c8ad87eb007a01d47fc93af1af2420c6eb8b2b210a084c238813f2059035e1e183b921160e4c842404d80ea3fe47cf810102863cfc003932320fe15a422780d7211205f483a8289210607441398ba70af6013450d878b15f20fcc9c2414380ea3fe40e9804902860edc92b93dd20fd050e0a180751ff201240e993dd078a423a0a1d34520fd)) (q (ReplayFast.packedGroup 6 0x91601380758ad61a5c03a422d84163ec2084cfa305d22be410581091f1d07262b0836902af0edc94183c51f45031610581170ace075406283310612055c2468fa6818b045c7d1820b06ca1f8c8d481370d8a3eb40e480c51f4d07261e78b6c818b045c7d181091f1e082c2b381d507b2099403e815706ca1f7c3f191692352031409b82c30d860cb20abc6350662055c36a410987b2075413282d3082622342a482611a92004c08481c5230106fe2dc81e104160ef40df40d5845a091406a41c78392071c31d8406834b015c0d240698f5e01a2122d32108ce006c1228699093105de8cc838f0b1605da000d2ad00010c1e56d806c8607188c0d74301885a2f847d540918dda016404880c924160b641ef400584f2159c304848f093a21f4442880b0f2a001420f4123800e1b7408391b323fa048c02a919307490be610b81d685db1b741a442a5a4be126202bc27300ad068e6b780150d2e15ac08e813b0eaa01dc08185e70b020a942d381a30a16098c142427f8c3209fc32a41e383c62812172c3ef235d0b8634b922e85bb0a6c2c681cd003606aa12ac6dd0a2d088611092ec800300043c340d587520eb412a80d51fb90b563d6801515a908261048c6b14da139462642098982082462942cf861e0bba162c56b02ce12e2160c03103a606a20a8c1510b590afe22e8b371776173c5e442b78ad64dda037c06f0ca50aa689891c8853b001c2938504852f060c20141c38b82070a037c06f0e6e0b120eac1d5009b045c135804c83ab09b4378408383a2077c81240818102020c0ea4233846616fa03cc23300f1039611980e4819308cc064425984660c0a014c2330051092611983e4817708cc05d4247846612ca0d1c233034508161198204848b08cc30d4073846601ca109c2330bb9038611980e0842308cc45d41f784661b6a0eac2330945071e11986e0838b08cc22f41c384660fb20d7c2330bad06ae11983e0833b08cc372417f84661ae20b3c2330c29057e119861c82ab08cc3e141518466143a0a4c2330739050e1198366827b08cc0bf41398e8613b492f411f84661cdc359850e82071d5414b40e9800e18fa06ac455057d0186319811680af09d408b405189ea08cc00385fb00a21b7432386410a8a04a2028c3bb02a900ae015866900ae13d432391070c321b7421485fb092a2b6c0e18051084208c202bc2330dba00ac02884290cd21614030862309960072015c057220e00ac06a80a1826a3562030c05100bb1084068405780a210843348007029208cc06a8051084200ac0e28429220e015c240869923de12cc030405780a21084334800702ce08ea015c02b00a210843348007029210a402884210cd2001c36e91ef00ad00ae883825901aa195c29b856b00ba00ac028842101aa041421491070cd2001c11d926f0e7a2cec1118607023e06ba015c23300ba15ac29c853701aa014421080ab038a10a48838669000e1b7433b823b0e7a2cec30390710902125417084dd15b600ac06984db042e04e40e3405d80a2108421482250461015e231823a80a3035421480510e82015c02e860707de0894937848b22fe2f5202ec1910e82041421491070c4206bc111810280af08cc02881910e820414214910705aa21240bf83ef00ad014602881050852441c334805d04b221240d58845014247bc09e40a18b121b7437186470b6205442a280a102bd017606a832680a308cc06a81050852441c0ce86191a92014434a80e903221d4c111810310920172081c191220e33240a140e9a20e186406a800701d21a5c334800703560ecc11d40518cd201442fd85710355014611980d5220e067430c8d49000e1b7434981d50322040c8b580dd232601420ead107033a186406a800701d219a40ce8693085216148838619000e1b742b584b9072a08ea0cec669027a06743b5869f0e6a06aa09ec669027a1c340d5419d8852035408291070cd2001c34c81d501ba07dc0ce8225046907de11988570965075634c80d50852040c8f7823301aa441c003860705ae34143724103885216140829107032210dc02b8225035e181a06ac233020a441c00380d5084209f40818db881ab07dc21480d51bd6049206ac1d501a207dc14586970e7a1b74345864b061500ae01580d483ef19a4068873d220e03bc52d81fd0d3d0756119910704fe19a407780070dba08ec14e84790655071688386690e7e0d6c24b82490d3e0b3c12c86d0836f16340e241b1846607da0cec2330c0206da0a0c3c906d90366119810280db17a4972866280bf01247da805f24ae3f02033c3cd01b1017e0338fbf1f86158c0248fb50bfa0f1c0218d911f7216d402f885d23521744362928f022d017e02f8f07028236b42c984651f86082c7c885fd0ac636fc0ac806c8283164c02f84651f86019c7df83c70bfa158c3c7878d23521d341688dbf02b20ada036cfb7048e3e1a033c06700da3ee40248fb5000e1012036cfc30bfa164c02f84651e0e01247da80070b6a0ef43e4820b1f22010c71d406780920f447da405f80923ed403683d100923ed4003814100da0edc7e1856300923ed47df83cd1f7216d42fe819d022e1b142e888670e9a21ac42786eb007e008c0338fb700aa06c47de82430d6e017c1ec828b178d06c62248244833b01249978fb4828307541cd8f8680db012495a8fb48093) (ReplayFast.packedGroup 6 0x2460038174807b0464089803d000e05fc04b4073892615f2038c7350c921c4a026c1d504ea0132014d1e903321d1c00cc09125c900060b5800101ce46dc09c817323d2066400c831f00e605f2000d1e9045600a4192831f0002122c07c80f704fa49ec91886710aa614f48d08aa104962aba000c22b23d2009c24b8029063e0c945778493002a17e417880bb00e228fc0008a0f17322c2c566820115e9000611780df0c5e28445588ac716262b440c18339014a03fc097800080e347a40138481092600a418f813925f6130c03840df845e037c5048a1103d2097206fcaf103061c841348aca817700545268a07154a2ab454e818309ca1c84317826880530664115802700320194014848b092e2bbc55c8a3f157e0ab401980ed15c900a600a802926564fec05d4019a3d2066411587470032122c082917f17aa037c172417380ca05be92b8bd282db1bb45514169810a03220b1c00702c605b40fc922882bf4afc91a816882bb0f041cf415b8c3208ca0a9c5e905d9053e38082dc81cb1c24072413b82de04ea09fc55b1bf1020e041852e81cb1c0407240e38306038a03cc04100f104ee0b182588247093c14f411f867a0a6c0a7411d87460b8a088cd8f15b6019200cc019038d040e7ec85fd1fad03d69cf87fd088a0bfa079c1912781012613982710091037e3848849054609f412340bba60e02ea06ec56f0c32095204fcf43078a3d3a044d2690221008e0c48022807f1c8c14b40238e4e0a443fd401d800e4c5a005c0070046017c01f91630a6e4cbc99183d9013e19dc350801d00164374878909d0aee00d40ef8d7c801713a4005401d848612b46c7400b8046017c99783d905164c8c04f87d3007e458c29c8537003a155433b80dd011243b4005909881131b1422b8bc08017008c02f803526464cbc01f91630aaa027c33b80dd05160f640ef879f052602243c590e307364024180800b20ed037687a909f21e60b340ef878d0e9a0e6c5ce900e813f008c997828b07b24c8c5db87ff0103020496b404f87b22cba011c03f06e24cbc99183cd07a2027c0638023023a046408980dd0ffe1a849e1817f02de0b6c10890ed2132013c0ef833681bb04640af408981121ea2047c1a303dd002e3d9915b051e07648be800b011d02f602f827320dd02d600380bc814f041c091847c80fb1a5c09d81030b8e047c2d7406f8d2e4d1409d85830b02029c97e8982808f011c1db825703ba06cc7af806f00fa02d42b5815a816b495c7a985851ec209d476b836d02a6017c2208f5b09a203cc7ab80df02b901f6051821d084e481c1d081b1042901be0ee8f5f04ae06cc92b801500de3d8413a813f01462ce42e9406f8366180430181dd1ebe011c1db825724ae3d4c01c8585004615ac16285b300de01f408080a280df0994037404784ae07740d99257016a037413380471e7503767af813f014603d42e9801523e902d60ee82570366495c7b08275016a3d7c06e8015027e48ac051413f9ea60f140f240dd816a03747a940f5814608740ff813f057d037626880f30b5e03741d080a281bb19dc7af8f6101ea0a1c06e81731eae05747ad8453028105ce01c82c882bb08dc3c59171037610bc7aa849b077e4d941d08f2881eb19dc7b0815d088203d20aec03923b2182407ac15d1ead02d61458f5f1ea60f145d4407da2e607aa023c5850ad6008c30c84b9008e01bc2f292b6808f011c140805f006a09942c2856b0046186425c85b31ebe01f42fc80b503d607fc05140b5876e0f141b78f5280fb158c01a856b0046186425c85a9056e084c0a48f59096e1aec0d693910f2613fc7ab40478502017c01a82650b0a15ac011861909721c442f281cb0b7a02d42dd8f5f056e03d479484b7008e0d5c7aa8563085a01f40d68e531ead054e0a08453088e3d8409d8f58827b4b8c6364053882e04f200fc01f217e054c02990a482a7087c0c283751e91014e0c28f490ab6470486085fd1b2e02c43f18fff2352014c16883992069007e0c28f49003e4c8c852401f830a3d24003821f02e63a8c11d823525ca47540a98eeb003d05d603b875682e717e40c28f49007243042b083630fba001c8f087e323520b44775903480df16140cd820500dd05460d7815082b3300c1f98a1e82af28bc5188a2b143e1da4502414f82860b5c0ce410f806a083c13b937880cf010c03340c5829e4604398403380663e8c92b8fb102ae3ebc7d885570bfa00cc7d180c50a7215bc08b810f079a0f447d38fad0b6a1b142e888670e9a05641d08f8f037e3c14063839a82b33ebc7d885570bfa3e141418158821f00cc9418fa2818b00cc9a88fa280673ec41e2810f018a17f47d785f90ac23c1443a87e90f2a0d8c0198fa1041e11bc16081171f0a15ac1708026821f03141e285f9000e08d46cb87df0fd645c401d8d791f4a043c7d38dd707ae3e14239821d1f1d043e04392d6818b3ec40ba8f8f018a0f1401c81731e0a043c9d785b303a60e847c2417382ea05cc7c740c586c63ec40628faf041e3e84019816b1e0905d611680391f6204261e28174818b3ec47d183c50bfa155c0588d971f0a1f8c8d482d11f1e1cbc7d384fb041e016c7d0403382123e3c1308fa300663ec40e4820b0fd21e5411b83c5018904261308fa30066016c7c281d31f623e8c0e487e90f2a0f14084426180c6))) (q (q (ReplayFast.packedGroup 6 0x5e03a8f60802b005c39b8015013a2ce41e8801b24d636cc04480648037005400b809d09e20f3c2798b3909861b746d9801b0bd608ac37687ad05de078c69e830d026207b40bc81948037005400b809d07a2005459c8db324d2019200bc0e700360aa400d86eb23921b74311816b0e6e1bbc0138481002e0c9492b800d00d20c2404d82de802f006c8e486eb0d6a05ac39b86ef24ae019400b806d0aa60c9a00dc06b00421b6400a801b0e6e05140328b3905c9008603a81b8803701d406540178c720f4a009c0131de6004c62786dd18ce0104003801b181a4c5c0108c6f0e6a29bc0c0848109063164083818d01521c4c268801680430104633801b181a46543ec87d10f02210c003931701f628b462784d7047a12042418c5914de008401280488037319c0038a2d0026313c210806700960bc462c8a6f09b201c4637823d003620fc5fb877b01e20122038cc67189e29bc26c80130096316402087671b322fdc5b3802b176a2f6c8a087bd052901066338013189e29bc020804b18b201c45da8d9901e231bc00d8bf680e3004c57682ab00562f6a025c191092a012a033c1910026313c240848318b2012e33380a68083319c6278a6f09b2001c516818b181a1ccc07d9317004248b432c848109061f6462c87d1004a2ed415a8aec804b1b7400984ad004a103c03885ed18de2b749cf8c60804330340108a6e802701046368067002602045da401394de012c0038a2d030647a4178834318da313c6cc874b18de004c5fb862f012d012e6278c6d14de319c244806701162ed46cc8c6f0c5e03345fb81650095022e636806701030ae4576406794de31b4627806718de0204633844b107e1dec1898d9906422ed417e8bf68103019c63791b70451019e5378c6d189e1c8431784e500ce47a41788007145a060c1348bf7063e2ed4076819b0065019e6368c4f0c5e29bc6338489030e226418b80cd1d12196c5da8bf701de2f6a025cbdb05662bb2024c14d176901060b98c0c8063031c0404009a1e200c4004803b000e46040b04031806200f40044031a136002400590d100924d5c1e290f0801343c402080070012089c0b0400980823644004864500ce2bb400381e707f205b411a40098082158c0338f5d0062001c0d98aed22ea41240b085b703521e2c8b4917100121d3c1ff83f9000e362404c4009809600242c790da80cf43c40338041a1a20f140d9804080cf43c4003808b036605842a6808500ce1814089874304621bb419b408b800e43c404580930133019c86f4093a1e217e47ae85b503661f22045c067047d01069d78af902c20214132808b0082426c133827520f243cc0cf813b22a204340e2922a8117017c139909a80ef126c0ae406b802a0362034c015228a165404e406382d6009a029c6dd167212fa016c75d04fd00861868b66803704bc18284e50e4a120c01640138382004c3908c0f000231b2009cc11000231ba006c0ad0dba3b740068c0f0026057c11885370ada005400d81930a4e124c52e8c050222301c9728159180204e49538c09182211b4221401b8bd614dc2b6856b002a287c36e8c0b05de0ff497286ed180204441d183a705ce19cc061828b034603546024013802a003450f8c0f1dba02b403580ef17d608c403d80cb0026302c17a8c110d561a9c6024013a6ba2a82007c06d0b5d003676e800d000e1b7405681b100a601a463492dd07fa17a461b8013001e006c17380b70166316c92a837918c6042c6284013800e4b742f480630026008403b80f7034e09440db84a52332063a031c00725ba17a4634815301f2018c04583eb09320262045cadb071a162c453406380c62fe4345810517c219cc08e82e318c60e44628842f098a11ec9398481105220f480a4069801a001c0298edd015a0aec5758337027a018c034919917c20b9c128815301f20474574803b024a28fc52f91a280d32b9c034835d15b6019445391e300d501a60318acb0d8e0e8c5748c1515c9018e08280ef237a048c183806a80a703fc15d863e801b001c0068edd015a06c402982bb15e228fc1638dab0fb21e043b6806915c2139c071814b017e03ac0314069947e36ac3ea8851013613941ac82190d522b2c57480ef237a093c27680bb0309014e0c48c71014a29c439386590fb21f543c087d110a2014c61b809b09ca01a407a8c6280d3001c09c8c9b25cd014e63887270312029432c87d90f0229c41ff84e707e6108c6369311188a024c0a58bf90e86462c09586bf01d6093c03a806905d5003676e8739000e0414291819324be4bf427781b101fa30dc1ff83f318da31148c5800d257e022c02940fd8e5a0aec5708a3f15d203f455041b1941a0aec51741ad86c20b3c3d640bd817a09c413b8032834707dc27c41a1800e2ce20cec1d11e4903260fd80c8833704d48a34045808a4572089c7450225061628f85210e02467204ac09506b105f613982671f39024600384090121023e003807680eb05ac03e406f80de023c03a407d804e0914037d28f00de004c03e41798c4606c20a4c6dd0c4605220bad1c50359005e00b923e80c7018c0d04173800e1e2209ec54f002a401208ccae3141a0fe45764115a46a483c39e811504aa181a089c5350c09003600693fa81ff04f451740df82f2433a05dc7010cd20a92052cc0f062229c204bc4e504d1) (ReplayFast.packedGroup 6 0xe4552402d87b20a2c011c02d0026008c7798bb68047024c01683ff0e5219dc00b804925d22ea40048baf193619745d88023174a47542408a55175a187c6d8807f105a4e644458036809319dc97483ff1752326c5d88023032e2e92011c01700120d0c0558a5509aa187c01140378bfa1a02010c49723a9005e97e829d1de6005c010801307fe017a010c73924be13bc2618073006e005c240805b00260ffc01080490c6603b402c4037806e005c1ff82a0802f064c39c852509de016c779807300ba0054616806b002e2ea40308c3680d749846168013002e30c4617841102050196006928307a24bec00d83cd00c901a60b3867480cf00242e58012801300340338c6b01ea0024014c1970051019e009840100e10196376800e80b73664006401794c630b40768ba88003000400b40598002019a029c00101cd013e000847e80270004009404780020242021c00101b500de0008c4e806b0004067402f800202d2016c0010165008600080ac803b0004158401b8002007200ac0010b5d003e0008128801b00040684009800202ba003c0e9000301ac000400383c20022000c0010e7a3bcc00180d7231602a45e981a10111000e0008ef3004e125439e85a50b4607f4037869124ae019418384a702420644001860103b6054400d83d880071694001870b0bd60452001c015014a17ca000c001046200340d0802703fa00540108065043a000c03d8075274a081c26480d3009d000e00082310042019410e800d002a000c55080a901a607c4972832f065646f402c4003800208c40108065043a17ac01381fd001a00cc1148481002a001c1e7820900ca00cc001802f076e17e48538127218e075c81b82d5047201d406a800e800f0edc37683d3017e033407180d905aa130c17d81f301a61f5c3ec87d5065e222c3c08851000e031413293a1012a04b40bd4021800208c42f58135034208a400a80431b2213a40618153040601ec89880a900a60be2000c00d045204d40d080150e8a08ac000808900ca010c06384e902a6036405482d500722c043628126801b08a409a81a1001a1d14115800101120194021815302de02a200fc17717a1005e5b38b5d07f201b2002c08315dd000e00b8f43000a010c001400582e20012001c033002e3d0c03480030a2a00d2001c0171e863d3c00185b50041000e0018005003e005c7a18f4f1e9a17f40168557006e174443687950f5200d69478f50805b016c5e9401f802e495c7a14005800a007c0194005802e3d0c0de8f4f1e4e16dc0018037006a001403e856f1e9a17f40f5826b16ce3ce406e802c800b00d40758f4f0ac63c9c03480371ea2069428a8046800702047a880171e863d3c03c8f450b6a01a47a5800b0d9600dc087820f04f213ac019800526d221947a3800322e2073c03b82ca81033d3c03c8f4500d23d2c0058081021e00ca040c0171ae23d0a03cc0171b223d0a034c01709d23d0a01bc0171e863d3c1de80219b223d1200bcf4f002e007e0fe8026802f0d8c010820f037a002c02d8021037a083c005821b0a9a0214013809f00663d0c2b0835300ca3c44034807d035e3d440d2801f231e08343ef8017042a1e6479c40219e8600dc0198561010200847a583c908aa39040a087e304ca09dc13591a900163ce402d8f27159217e409480d1044603c41a680e080433d0c01080791ea1008603e80691e86026c03e8f4d004204040de402182022c44010401f9e863d4422c844d006607f400f408180d201f47a88f43006601e61e28ed680d33c447a680b11e85019e00980ad07fe012403380690822116c40a881710521e0c4498147011604cc040405d80f20a72028c03b25c20234028805c811b108401d87ef0d621abc05b80d080a30304263403b80ea03ec01d838900a100ee01d806f0132131c04640998c8e190412a808d807601bc3478050807703f403a86490c82191c04692010c8e026401d91a504a621a207ec0750b8503ee320864704aa052426340f98e22053a07bc11b0099001621e800481eb0004094409d83860272078c34f01df089408f40e783e20072003c00703c5038e00381ac80a7001c02940db800e03fa06cc00706c1033e0038118819b001c96e40cb800e1eea063c007044d031600381568187001c06240c18dba0c0a05fc00705dd02ee0039314816f1b7406d40b3800e0aba057c00704bd02b600382a68153001c19b40a78dba140a052c6dd08c5027636e86428137001c37940998dba17da04bc0071d85024e0038a1a8117001c50e4081800e287a038c007146101b60038a1280d3001c5144067800e289a02fc007145d01260038a04808f082c0ba8136808b07742954041882616f4179403997a601d4790819d1ea100960be882080370c9c35a832e8017006c7a98f5f078a002c7a040178f66033c137860b036a2cb2005c00b002e011c00d8f5304ea2be200dd2570017002c0128f411ebe13a47ad8171003500967af8f530072002c00485fd01620f148f08f130fd21f843f1821d0f2a1d348d48d570b6602bc36181b31e8219849ed82f70cee09942ec8f6080170024794800b1ea600e47af80a30bfa0422005cf5f028a002479485b70bfa12dc1bd8f610366002c6fe402180720f1409f400b84ca002c13d826d00be011479d401b8012017c1398047052603047b081451ea5)) (q (ReplayFast.packedGroup 4 0x9340698229076e028c43a87e90eb2008c132813504c60a340ee82bc8047000c050401d850a02f40114011804a0034007801d0012000c1128223005a0d3c1a6803301f2050c07081ab053213dc0bf8011045202ec1e940118022025a019c289009a008a012c087234a08a4006800f079e4bec39780090916014a009c09b014e006a005c0090322000c01884a522f6056c142816302aa0d3c005822100820274034400b83220024018917b03420734007806f17a602e401a400983fa00f4013400380c607f4007800b0452000c92e80630062009400481330dda0f3c97d8217005e3c7c00e86cc801708a400186ed079e4bec003400988420052001c03500c6000c0d093b7242200c45e9400380c600c4012813325ca00d400080090026000c065831907f22992001c00b0036008400a8002804b018c09a81a1006200cc01b8025001e00e4972803480730d3c1a6831f064200e405c8377071500e616c80e502d10096007831f0642008c01c804f004900e618f80f0806f0c7c1908063006200cc0378627004604d41788bd3003a003c078802510be019c5b58b6300da004c01f8a4c80670c7c011832101ee00dc019805704f6037a019c057006500de526831f0046003c1908135069e013407780370066045c0228aad0c6a2a9201bc0ed04f6) (q (ReplayFast.packedGroup 3 0x140068003006a001c05c86ed25ca47543a3819923d2482c00c846b019100160b580050cee00540018bd2800b00240068021002e019c001801500090026021800b001a0144192803b063600441a6802b001200cc2528248802300ec04780470056096c019400b80ce003c00d800725ca002c0018b0080170034001805500964c7c04140038452004400e800d069e000c01181fd00ca00941e986e3026a0684018832d0482002c00782250dda059c00f80130c9603ca005c01d001a000c0328011004a0f4c371832d004607d400540239bd6009a00ec00d00062bfc008800d0012007430c8deb00ea019466280030686) (ReplayFast.packedGroup 0 0x3000a00340008029001d00160178003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30415 : (runProg 6 (evenMask 217) (s30415,get4 s30415 0) p30415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h78 h82 h84 h86 h88 h92 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R Z7340 u92 92),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),Z4726,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2050 40),(R (R Z5708 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2892 88),Z6448,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3847,(R Z7603 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1324,(R Z5170 u78 78),Z1324,Z1324⟩,⟨Z2242,Z5802,Z2242,Z2242⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4222 u84 84),Z7745,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1508,(R Z5289 u84 84),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5978,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6732,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5410 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6244,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z6881 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,Z7389,(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R (R Z4859 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,(R Z5737 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6480 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z3880,(R Z7644 u92 92),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R Z1389 u92 92),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2304,Z5828,Z2304,Z2304⟩,⟨(R Z3121 u92 92),Z6619,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R Z4286 u86 86) u106 106),Z7786,(R (R u76 Z612 76) u92 92)⟩,⟨Z1530,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1530,Z1530⟩,⟨(R Z2502 u104 104),Z6016,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3265 63),Z6776,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u18 Z875 18),(R (R Z4572 u36 36) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1897,(R Z5514 u106 106),Z1897,Z1897⟩,⟨(R Z2673 u36 36),Z6280,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,(R Z7107 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3760,Z7435,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1247,(R (R Z5064 u78 78) u84 84),Z1247,Z1247⟩,⟨Z2144,(R (R Z5764 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2992,Z6514,Z2992,Z2992⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4038,(R (R Z7680 u92 92) u118 118),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1420 u12 12),(R Z5238 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2347,(R Z5844 u106 106),Z2347,Z2347⟩,⟨Z3175,Z6669,Z3175,Z3175⟩⟩,⟨⟨Z683,Z4360,Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5345 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6123 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6818 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z960,(R Z4624 u106 106),Z960,Z960⟩,⟨Z1932,(R Z5571 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z6314,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,Z7125,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R Z7466 u118 118),Z139⟩,⟨Z1286,(R Z5146 u78 78),Z1286,Z1286⟩,⟨Z2211,(R (R Z5780 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u63 Z3037 63),Z6548,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4174 u78 78),(R Z7710 u118 118),(R u65 Z446 65)⟩,⟨Z1491,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1491,Z1491⟩,⟨Z2365,Z5863,Z2365,Z2365⟩,⟨Z3219,Z6692,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z741 15),Z4458,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6151,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,Z6838,Z3355,Z3355⟩⟩,⟨⟨(R u18 Z986 18),Z4676,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2019,Z5623,Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6406,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7169,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3696,Z7349,(R u1 Z8 1)⟩,⟨(R u18 Z1081 18),(R Z4769 u84 84),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 Z2054 40),(R (R Z5712 u36 36) u100 100),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u49 Z2920 49),(R Z6455 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7626,(R u65 Z232 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5177 u78 78) u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2254,Z5813,Z2254,Z2254⟩,⟨Z3096,Z6592,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R Z4246 u84 84),Z7755,(R u79 Z550 79)⟩,⟨Z1512,(R (R Z5296 u84 84) u106 106),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5990,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4538,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5414 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6254,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z7413,(R u65 Z32 65)⟩,⟨(R u88 Z1216 88),(R (R Z4863 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),Z5749,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R (R Z6487 u92 92) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),(R Z7649 u92 92),(R u79 Z328 79)⟩,⟨Z1395,(R (R Z5205 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2327,Z5832,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z6624 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4296 u86 86),Z7804,(R (R u76 Z617 76) u92 92)⟩,⟨(R Z1549 u78 78),(R Z5327 u86 86),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u49 Z2509 49),(R Z6024 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6782,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z4580 u36 36) u100 100),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1905,(R (R Z5542 u36 36) u100 100),Z1905,Z1905⟩,⟨(R Z2695 u84 84),(R Z6287 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3536,(R Z7112 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7441,(R u1 Z91 1)⟩,⟨(R Z1259 u17 17),(R (R Z5075 u78 78) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2148,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2148,Z2148⟩,⟨Z3004,Z6524,Z3004,Z3004⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4134 u78 78),(R Z7684 u92 92),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1456,(R Z5247 u84 84),Z1456,Z1456⟩,⟨Z2351,(R Z5849 u106 106),Z2351,Z2351⟩,⟨Z3196,Z6674,Z3196,Z3196⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4384 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1630 u24 24),(R (R Z5356 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z6824 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z965 u84 84),Z4634,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1941,Z5585,Z1941,Z1941⟩,⟨Z2767,Z6327,Z2767,Z2767⟩,⟨Z3593,Z7132,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3813,(R Z7484 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1293 18),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2218,(R (R Z5784 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6555,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4182 u78 78),(R Z7725 u118 118),(R u65 Z452 65)⟩,⟨Z1495,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1495,Z1495⟩,⟨Z2369,Z5871,Z2369,Z2369⟩,⟨(R Z3227 u118 118),Z6698,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4470,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6156,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3365,Z6845,Z3365,Z3365⟩⟩,⟨⟨Z1025,Z4694,Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z5640,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,Z7296,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7353,(R u65 Z20 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4783 u84 84),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2084,(R (R Z5716 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6464 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7633 u92 92),(R u65 Z239 65)⟩,⟨Z1355,(R Z5186 u78 78),Z1355,Z1355⟩,⟨Z2274,(R Z5819 u106 106),Z2274,Z2274⟩,⟨Z3105,Z6599,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z557 79),(R Z4262 u86 86),Z7762,(R u79 Z557 79)⟩,⟨Z1516,(R Z5301 u84 84),Z1516,Z1516⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6767 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4556 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,(R Z5436 u106 106),Z1871,Z1871⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3493,Z7071,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3741,(R Z7424 u92 92),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4867 u36 36) u100 100),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,(R (R Z5756 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2978,(R Z6492 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4012 u36 36) u100 100),(R (R Z7658 u92 92) u118 118),(R u79 Z340 79)⟩,⟨Z1401,(R Z5221 u84 84),Z1401,Z1401⟩,⟨Z2331,Z5836,Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z6655,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4304 u86 86),(R Z7817 u118 118),(R u15 Z622 15)⟩,⟨Z1553,(R Z5331 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6106,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z6788,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z922,Z4590,Z922,Z922⟩,⟨Z1920,(R (R Z5546 u36 36) u100 100),Z1920,Z1920⟩,⟨(R (R Z2699 u84 84) u100 100),Z6292,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3542,(R (R Z7116 u92 92) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,Z7449,(R u65 Z116 65)⟩,⟨Z1264,(R (R Z5086 u78 78) u86 86),Z1264,Z1264⟩,⟨Z2152,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2152,Z2152⟩,⟨Z3013,Z6532,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4150 u36 36) u78 78) u100 100),Z7694,(R u1 Z415 1)⟩,⟨Z1471,(R Z5257 u84 84),Z1471,Z1471⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨Z3201,Z6679,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1655 u92 92),(R Z5364 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z6828 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u18 Z972 18),Z4646,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u70 Z1968 70),Z5606,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2774,Z6339,Z2774,Z2774⟩,⟨Z3613,Z7151,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3826,(R Z7573 u92 92),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1299 18),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2229,(R (R Z5788 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6562 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4198 u84 84),(R Z7730 u118 118),(R Z482 u12 12)⟩,⟨Z1500,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1500,Z1500⟩,⟨Z2382,Z5931,Z2382,Z2382⟩,⟨(R u63 Z3233 63),(R Z6703 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4484,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5393 u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6162 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3408,(R Z6854 u118 118),Z3408,Z3408⟩⟩,⟨⟨Z1037,Z4706,Z1037,Z1037⟩,⟨(R u40 Z2033 40),(R (R Z5664 u36 36) u100 100),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2849 127),Z6430,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3647,Z7304,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,Z7361,(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z4796 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z5726,Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6474 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3875,(R Z7639 u92 92),(R (R u70 Z295 70) u78 78)⟩,⟨Z1381,(R (R Z5194 u84 84) u86 86),Z1381,Z1381⟩,⟨(R (R Z2289 u100 100) u106 106),Z5824,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3114,Z6611,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7767,(R u76 Z602 76)⟩,⟨Z1520,(R Z5308 u84 84),Z1520,Z1520⟩,⟨Z2492,Z6007,Z2492,Z2492⟩,⟨(R u127 Z3261 127),Z6771,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1892,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1892,Z1892⟩,⟨Z2669,Z6272,Z2669,Z2669⟩,⟨Z3500,Z7097,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3747,(R Z7431 u92 92),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4893,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2140,(R (R Z5760 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2988,Z6500,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z346 79),Z4028,(R Z7675 u92 92),(R u79 Z346 79)⟩,⟨Z1409,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1409,Z1409⟩,⟨Z2342,(R Z5840 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6663,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4332 u36 36) u100 100),Z7845,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z6806 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z935,Z4606,Z935,Z935⟩,⟨(R u40 Z1925 40),(R (R Z5550 u36 36) u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2719 49),Z6306,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7453,(R u65 Z127 65)⟩,⟨Z1274,(R Z5134 u78 78),Z1274,Z1274⟩,⟨Z2156,(R (R Z5776 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z3017 u106 106),Z6539,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4162 u78 78) u106 106),Z7701,(R u65 Z434 65)⟩,⟨Z1481,(R Z5262 u84 84),Z1481,Z1481⟩,⟨Z2361,Z5859,Z2361,Z2361⟩,⟨Z3210,Z6686,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z734 15),Z4440,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z6834,Z3328,Z3328⟩⟩,⟨⟨Z979,(R Z4658 u106 106),Z979,Z979⟩,⟨(R u40 Z1981 40),(R (R Z5611 u36 36) u100 100),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2778,Z6347,Z2778,Z2778⟩,⟨Z3618,(R Z7161 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3831,Z7585,Z194⟩,⟨(R u18 Z1306 18),(R Z5160 u78 78),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2237,Z5795,Z2237,Z2237⟩,⟨Z3085,Z6567,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z499 76),(R Z4206 u84 84),(R Z7739 u118 118),(R u76 Z499 76)⟩,⟨Z1504,(R Z5282 u84 84),Z1504,Z1504⟩,⟨(R (R Z2397 u78 78) u106 106),Z5958,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u63 Z3242 63),Z6708,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4500,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5401 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6167,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z6873,Z3451,Z3451⟩⟩,⟨⟨(R Z1048 u17 17),Z4716,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u40 Z2040 40),(R (R Z5670 u36 36) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2859,Z6440,Z2859,Z2859⟩,⟨Z3663,Z7331,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R (R Z7341 u92 92) u118 118),(R u1 Z4 1)⟩,⟨(R Z1072 u86 86),Z4728,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z5709 u36 36) u100 100),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u88 Z2903 88),(R Z6450 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3848,Z7604,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1333,(R (R Z5173 u78 78) u106 106),Z1333,Z1333⟩,⟨Z2243,Z5805,Z2243,Z2243⟩,⟨Z3093,Z6584,Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4234 u84 84),(R Z7746 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1509,(R Z5291 u84 84),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5980,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6735,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4514 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5411 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2623 113),(R Z6246 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z6883 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,Z7392,(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),(R (R Z4860 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,Z5738,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6482 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7646 u92 92),Z300⟩,⟨(R Z1390 u92 92),(R (R Z5200 u84 84) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,Z5829,Z2318,Z2318⟩,⟨(R Z3122 u92 92),Z6620,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4288 u86 86) u106 106),(R Z7792 u118 118),(R (R u76 Z614 76) u92 92)⟩,⟨Z1533,(R (R Z5320 u86 86) u106 106),Z1533,Z1533⟩,⟨Z2503,Z6020,Z2503,Z2503⟩,⟨(R u63 Z3266 63),(R Z6777 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u18 Z877 18),(R (R Z4574 u36 36) u100 100),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1899,(R Z5525 u106 106),Z1899,Z1899⟩,⟨Z2678,Z6282,Z2678,Z2678⟩,⟨Z3527,(R Z7108 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3762,Z7436,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1248,(R (R (R Z5066 u78 78) u84 84) u106 106),Z1248,Z1248⟩,⟨Z2145,(R (R Z5765 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2995,Z6516,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z385 88),Z4046,(R Z7681 u92 92),(R u88 Z385 88)⟩,⟨Z1447,(R (R Z5240 u84 84) u106 106),Z1447,Z1447⟩,⟨Z2348,(R Z5846 u106 106),Z2348,Z2348⟩,⟨Z3177,Z6670,Z3177,Z3177⟩⟩,⟨⟨(R Z692 u6 6),Z4368,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1606,(R Z5348 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R Z6124 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z6819 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z961,Z4628,Z961,Z961⟩,⟨(R u40 Z1935 40),Z5572,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2745 113),Z6316,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3587,(R Z7126 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7480,Z141⟩,⟨Z1287,(R (R (R Z5148 u36 36) u78 78) u100 100),Z1287,Z1287⟩,⟨Z2212,(R (R Z5781 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z6550,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4176 u78 78),Z7719,(R u65 Z447 65)⟩,⟨Z1492,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1492,Z1492⟩,⟨Z2366,Z5864,Z2366,Z2366⟩,⟨Z3222,(R Z6694 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),Z4460,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6152,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,Z6839,Z3357,Z3357⟩⟩,⟨⟨Z990,Z4680,Z990,Z990⟩,⟨Z2022,Z5626,Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6408,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,Z7171,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,Z7350,(R u1 Z9 1)⟩,⟨(R u18 Z1083 18),(R Z4772 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z5713 u36 36) u100 100),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u49 Z2921 49),(R Z6456 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7629,(R u65 Z233 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5178 u78 78),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2263 u36 36),Z5815,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,(R Z6593 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),Z7758,(R u79 Z551 79)⟩,⟨Z1513,(R (R Z5297 u84 84) u106 106),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5991,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4542,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z5418,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6255,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z7062,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7417,(R u65 Z34 65)⟩,⟨(R u88 Z1217 88),(R (R Z4864 u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),(R (R Z5753 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,(R (R Z6488 u92 92) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4004,(R (R Z7650 u92 92) u118 118),(R u79 Z331 79)⟩,⟨Z1396,(R (R Z5206 u84 84) u86 86),Z1396,Z1396⟩,⟨Z2328,Z5833,Z2328,Z2328⟩,⟨(R u63 Z3128 63),Z6627,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R Z4298 u86 86),Z7807,Z618⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5328 u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 Z2510 49),Z6026,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),Z6783,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4582 u36 36) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1911,(R (R Z5543 u36 36) u100 100),Z1911,Z1911⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6288 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3538,(R Z7113 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7442 u118 118),(R u1 Z92 1)⟩,⟨(R Z1260 u17 17),(R (R Z5077 u78 78) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2149,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2149,Z2149⟩,⟨Z3006,(R Z6526 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z396 88),(R Z4138 u78 78),(R (R Z7685 u92 92) u118 118),(R u88 Z396 88)⟩,⟨Z1464,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1464,Z1464⟩,⟨Z2352,(R Z5852 u106 106),Z2352,Z2352⟩,⟨Z3197,Z6675,Z3197,Z3197⟩⟩,⟨⟨(R Z696 u6 6),Z4392,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1631 u24 24),(R Z5359 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z6825 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z966 u84 84),Z4636,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,(R Z5591 u106 106),Z1955,Z1955⟩,⟨Z2768,Z6334,Z2768,Z2768⟩,⟨Z3594,Z7133,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3814,(R Z7486 u118 118),(R Z164 u36 36)⟩,⟨(R u18 Z1296 18),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2223,(R (R Z5785 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6556,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4186 u78 78),Z7726,Z459⟩,⟨Z1496,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1496,Z1496⟩,⟨Z2370,Z5875,Z2370,Z2370⟩,⟨(R Z3228 u118 118),Z6699,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4474 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6158,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R Z6846 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z1027,Z4696,Z1027,Z1027⟩,⟨(R Z2028 u104 104),(R (R Z5653 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,Z7297,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7354,(R u65 Z21 65)⟩,⟨Z1129,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1129,Z1129⟩,⟨Z2086,Z5719,Z2086,Z2086⟩,⟨(R u113 Z2940 113),(R Z6470 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3868,(R Z7634 u92 92),(R u70 Z277 70)⟩,⟨Z1356,(R Z5188 u78 78),Z1356,Z1356⟩,⟨(R u76 Z2275 76),(R Z5820 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,Z6600,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z593 76),(R Z4266 u86 86),(R Z7764 u118 118),(R u76 Z593 76)⟩,⟨Z1517,(R Z5302 u84 84),Z1517,Z1517⟩,⟨(R u40 Z2465 40),Z5999,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3258 127),Z6768,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4558 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1873,(R Z5447 u106 106),Z1873,Z1873⟩,⟨Z2647,Z6262,Z2647,Z2647⟩,⟨Z3495,Z7081,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R Z7426 u92 92),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4883 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2137,(R (R Z5757 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2981,Z6494,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R Z7662 u92 92),(R u79 Z341 79)⟩,⟨Z1403,(R Z5222 u84 84),Z1403,Z1403⟩,⟨Z2338,Z5837,Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z6656,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4310 u86 86),Z7833,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5333 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6108,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6790,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z925,(R Z4596 u106 106),Z925,Z925⟩,⟨Z1922,(R (R Z5547 u36 36) u100 100),Z1922,Z1922⟩,⟨Z2700,Z6298,Z2700,Z2700⟩,⟨Z3553,(R Z7117 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,Z7450,(R u65 Z117 65)⟩,⟨Z1265,(R (R Z5087 u78 78) u86 86),Z1265,Z1265⟩,⟨Z2153,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2153,Z2153⟩,⟨(R Z3014 u106 106),Z6534,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4152 u36 36) u78 78) u100 100),(R Z7695 u118 118),(R u1 Z420 1)⟩,⟨Z1478,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1478,Z1478⟩,⟨Z2357,Z5856,Z2357,Z2357⟩,⟨Z3202,Z6680,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z730 15),Z4426,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5366 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6138,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z6829,Z3325,Z3325⟩⟩,⟨⟨(R u18 Z973 18),Z4648,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5608 u36 36) u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2775,Z6340,Z2775,Z2775⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3827,(R (R Z7576 u92 92) u118 118),(R u76 Z172 76)⟩,⟨(R u18 Z1302 18),(R (R (R Z5156 u36 36) u78 78) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2230,(R Z5789 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6563 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4200 u84 84),Z7731,(R Z483 u12 12)⟩,⟨Z1501,(R Z5277 u84 84),Z1501,Z1501⟩,⟨Z2388,Z5943,Z2388,Z2388⟩,⟨(R u63 Z3235 63),(R Z6704 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4486 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u100 100),(R Z5394 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2594,(R Z6163 u118 118),Z2594,Z2594⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩,⟨⟨Z1038,Z4708,Z1038,Z1038⟩,⟨(R u40 Z2034 40),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2850 127),Z6434,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,(R Z7305 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7368 u118 118),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R (R Z4816 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,Z5730,Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6476 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3876,(R Z7640 u92 92),(R (R u70 Z296 70) u86 86)⟩,⟨Z1382,(R (R Z5195 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2295,Z5825,Z2295,Z2295⟩,⟨Z3118,Z6612,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z604 76),(R Z4278 u86 86),(R Z7768 u118 118),(R u76 Z604 76)⟩,⟨Z1522,(R Z5309 u84 84),Z1522,Z1522⟩,⟨Z2493,Z6008,Z2493,Z2493⟩,⟨(R u127 Z3262 127),Z6773,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4566 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5469 u36 36) u100 100),Z1893,Z1893⟩,⟨(R Z2670 u36 36),Z6274,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,Z7101,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R (R Z7432 u92 92) u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5057 u78 78) u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2141,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2141,Z2141⟩,⟨Z2989,Z6510,Z2989,Z2989⟩⟩,⟨⟨Z349,Z4032,(R Z7677 u92 92),Z349⟩,⟨Z1412,(R Z5235 u84 84),Z1412,Z1412⟩,⟨Z2343,(R Z5841 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6664,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4336,(R Z7846 u118 118),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6118,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z6807,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z939 u17 17),Z4608,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u40 Z1926 40),Z5556,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2738 113),Z6310,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,Z7122,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7458,(R u65 Z128 65)⟩,⟨Z1282,(R Z5136 u78 78),Z1282,Z1282⟩,⟨Z2159,(R (R Z5777 u36 36) u100 100),Z2159,Z2159⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4164 u78 78) u106 106),Z7702,(R u65 Z437 65)⟩,⟨Z1482,(R Z5263 u84 84),Z1482,Z1482⟩,⟨Z2362,Z5860,Z2362,Z2362⟩,⟨Z3213,Z6687,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z737 15),Z4450,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z6835,Z3351,Z3351⟩⟩,⟨⟨Z980,(R Z4660 u106 106),Z980,Z980⟩,⟨(R u40 Z1984 40),(R (R Z5614 u36 36) u100 100),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2779,Z6348,Z2779,Z2779⟩,⟨Z3619,Z7162,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3832,(R Z7586 u118 118),(R u1 Z211 1)⟩,⟨(R u18 Z1308 18),(R Z5161 u78 78),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2238,(R Z5796 u106 106),Z2238,Z2238⟩,⟨Z3086,Z6568,Z3086,Z3086⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4210 u84 84),Z7740,(R (R Z510 u78 78) u106 106)⟩,⟨Z1505,(R Z5283 u84 84),Z1505,Z1505⟩,⟨(R (R Z2399 u78 78) u106 106),Z5966,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u63 Z3244 63),(R Z6710 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4502,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R (R Z5402 u86 86) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩,⟨⟨Z1063,Z4718,Z1063,Z1063⟩,⟨(R u40 Z2044 40),(R (R Z5671 u36 36) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2870,(R Z6442 u118 118),Z2870,Z2870⟩,⟨Z3665,(R Z7332 u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R Z7342 u92 92),(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z4758 u36 36) u78 78) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6452 u92 92),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3849,Z7611,(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5174 u78 78) u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2245,Z5806,Z2245,Z2245⟩,⟨Z3094,Z6587,Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4238 u84 84),Z7747,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,(R (R Z5293 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6736 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4516 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5412 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R Z6248 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R Z7056 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R Z7395 u118 118),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z5740,Z2122,Z2122⟩,⟨Z2961,(R Z6484 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7647 u92 92),(R u15 Z308 15)⟩,⟨(R Z1392 u92 92),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,Z5830,Z2319,Z2319⟩,⟨(R Z3123 u92 92),(R Z6622 u118 118),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4290 u86 86),Z7793,(R (R u76 Z615 76) u92 92)⟩,⟨Z1539,(R Z5323 u86 86),Z1539,Z1539⟩,⟨(R Z2504 u104 104),(R Z6022 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3267 63),Z6778,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u18 Z878 18),(R (R Z4576 u36 36) u100 100),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1900,(R (R Z5532 u36 36) u100 100),Z1900,Z1900⟩,⟨Z2684,Z6284,Z2684,Z2684⟩,⟨Z3528,(R Z7109 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7439,(R u65 Z70 65)⟩,⟨(R Z1256 u17 17),(R (R Z5069 u78 78) u84 84),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2146,(R (R Z5766 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2998,Z6520,Z2998,Z2998⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4122 u78 78) u84 84),(R Z7682 u92 92),(R u70 Z390 70)⟩,⟨Z1452,(R Z5245 u84 84),Z1452,Z1452⟩,⟨Z2349,(R Z5847 u106 106),Z2349,Z2349⟩,⟨Z3194,Z6671,Z3194,Z3194⟩⟩,⟨⟨(R Z693 u6 6),Z4372,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1628 u24 24),(R Z5350 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),Z6126,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z6821 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z963,Z4630,Z963,Z963⟩,⟨(R u40 Z1936 40),Z5577,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2750 u118 118),Z6318,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3589,Z7127,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z147,Z3810,(R Z7481 u118 118),Z147⟩,⟨Z1288,(R (R (R Z5149 u36 36) u78 78) u100 100),Z1288,Z1288⟩,⟨Z2214,(R (R Z5782 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z6551,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4178 u78 78),Z7722,(R u65 Z449 65)⟩,⟨Z1493,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1493,Z1493⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨(R Z3224 u118 118),(R Z6695 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4466,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u36 36),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2549 49),Z6154,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,Z6840,Z3359,Z3359⟩⟩,⟨⟨(R Z995 u24 24),Z4684,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5637 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R Z7172 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3699,(R Z7351 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨Z1085,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1085,Z1085⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z5714 u36 36) u100 100),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u49 Z2927 49),(R Z6460 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7631,(R u65 Z237 65)⟩,⟨Z1341,(R Z5180 u78 78),Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5817 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3099,(R Z6595 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),(R Z4252 u84 84),Z7759,(R u79 Z555 79)⟩,⟨Z1514,(R Z5298 u84 84),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5992,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6747,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4550,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),Z5419,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6256,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7067,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7422,Z35⟩,⟨(R u88 Z1218 88),(R (R Z4865 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2972,(R Z6490 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z334 79),Z4006,(R Z7651 u92 92),(R u79 Z334 79)⟩,⟨Z1398,(R (R Z5207 u84 84) u86 86),Z1398,Z1398⟩,⟨Z2329,Z5834,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4300 u86 86),Z7814,(R u15 Z619 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5329 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u49 Z2511 49),Z6027,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z6784,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z4584 u36 36) u100 100),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1912,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u100 100),Z6290,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3539,(R Z7114 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,Z7444,(R u1 Z104 1)⟩,⟨(R Z1261 u17 17),(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2150,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2150,Z2150⟩,⟨Z3009,(R Z6527 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z406,(R Z4142 u78 78),(R Z7686 u92 92),Z406⟩,⟨Z1465,(R (R Z5251 u84 84) u106 106),Z1465,Z1465⟩,⟨Z2353,Z5853,Z2353,Z2353⟩,⟨Z3198,Z6676,Z3198,Z3198⟩⟩,⟨⟨(R Z697 u6 6),Z4400,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u88 Z1646 88),(R Z5361 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z6826 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z967 u84 84),Z4638,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u70 Z1957 70),(R (R Z5598 u36 36) u100 100),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2769,Z6335,Z2769,Z2769⟩,⟨Z3595,Z7136,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3817,Z7487,(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1297 18),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2224,(R (R Z5786 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u127 Z3057 127),Z6559,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,(R Z4188 u78 78),Z7727,Z478⟩,⟨Z1497,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1497,Z1497⟩,⟨Z2376,Z5915,Z2376,Z2376⟩,⟨(R Z3229 u118 118),Z6700,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4476 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1737,(R (R Z5383 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2570 113),Z6159,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z6847,Z3397,Z3397⟩⟩,⟨⟨Z1031,Z4698,Z1031,Z1031⟩,⟨Z2029,Z5659,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6418,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,Z7298,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7356,(R u65 Z22 65)⟩,⟨Z1141,(R Z4791 u86 86),Z1141,Z1141⟩,⟨Z2089,Z5723,Z2089,Z2089⟩,⟨(R u113 Z2943 113),(R Z6471 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3873,(R Z7635 u92 92),(R u70 Z286 70)⟩,⟨Z1364,(R Z5189 u78 78),Z1364,Z1364⟩,⟨(R u76 Z2278 76),(R Z5822 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3109,Z6607,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z595 76),(R Z4270 u86 86),Z7765,(R u76 Z595 76)⟩,⟨Z1518,(R Z5303 u84 84),Z1518,Z1518⟩,⟨(R u40 Z2469 40),Z6000,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3259 127),Z6769,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4560 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1886,(R (R Z5454 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2665,Z6264,Z2665,Z2665⟩,⟨Z3496,(R Z7095 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3745,(R Z7429 u92 92),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4886 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2138,(R (R Z5758 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2984,Z6495,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),Z4020,(R (R Z7665 u92 92) u118 118),(R u79 Z343 79)⟩,⟨Z1405,(R Z5223 u84 84),Z1405,Z1405⟩,⟨Z2340,(R Z5838 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z6659,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4316,Z7836,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5336 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6110,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3291 127),(R Z6791 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z926,Z4600,Z926,Z926⟩,⟨Z1923,(R (R Z5548 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6302 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,Z7118,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R Z7451 u118 118),(R u65 Z118 65)⟩,⟨Z1267,(R (R (R Z5105 u36 36) u78 78) u100 100),Z1267,Z1267⟩,⟨Z2154,(R (R Z5774 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z3015 u106 106),Z6535,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4158 u78 78),Z7696,(R u1 Z426 1)⟩,⟨Z1479,(R Z5259 u84 84),Z1479,Z1479⟩,⟨Z2358,Z5857,Z2358,Z2358⟩,⟨Z3203,(R Z6683 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4432 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6139,Z2541,Z2541⟩,⟨Z3326,Z6831,Z3326,Z3326⟩⟩,⟨⟨(R u18 Z974 18),(R Z4654 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1977,(R (R Z5609 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2776,(R Z6343 u118 118),Z2776,Z2776⟩,⟨Z3615,Z7159,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3829,(R Z7577 u92 92),(R u76 Z178 76)⟩,⟨(R u18 Z1303 18),(R (R Z5158 u78 78) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2235,Z5792,Z2235,Z2235⟩,⟨Z3068,(R Z6564 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z485 u12 12),(R Z4202 u84 84),(R Z7732 u118 118),(R Z485 u12 12)⟩,⟨Z1502,(R (R Z5278 u84 84) u106 106),Z1502,Z1502⟩,⟨(R Z2395 u106 106),(R Z5947 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3237 63),Z6706,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4496,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5396 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2596 49),(R Z6164 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z6860,Z3418,Z3418⟩⟩,⟨⟨(R Z1045 u17 17),Z4710,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u40 Z2038 40),(R (R Z5668 u36 36) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,(R Z7320 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7375 u118 118),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R (R Z4839 u36 36) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2105,Z5731,Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6478 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z3878,(R (R Z7641 u92 92) u118 118),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨Z1383,(R (R Z5196 u84 84) u86 86),Z1383,Z1383⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨(R Z3119 u92 92),Z6615,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4280 u86 86),(R Z7774 u118 118),(R u76 Z606 76)⟩,⟨Z1525,(R Z5310 u84 84),Z1525,Z1525⟩,⟨Z2496,Z6011,Z2496,Z2496⟩,⟨(R u127 Z3263 127),Z6774,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4568 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,Z5509,Z1894,Z1894⟩,⟨(R Z2671 u36 36),Z6276,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3510,(R Z7105 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7433 u92 92),(R u65 Z63 65)⟩,⟨Z1235,(R (R Z5062 u78 78) u84 84),Z1235,Z1235⟩,⟨Z2142,(R (R Z5762 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2990,Z6511,Z2990,Z2990⟩⟩,⟨⟨Z353,Z4034,(R Z7678 u92 92),Z353⟩,⟨(R Z1415 u12 12),(R Z5236 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2344,(R Z5842 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6667 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4340,(R Z7848 u118 118),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6812,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z940 u17 17),Z4610,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z1927 40),Z5558,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7123,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R Z7459 u118 118),(R u65 Z129 65)⟩,⟨Z1283,(R (R (R Z5138 u36 36) u78 78) u100 100),Z1283,Z1283⟩,⟨Z2191,(R (R Z5778 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z6546,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4170 u78 78),(R Z7703 u118 118),(R u65 Z440 65)⟩,⟨Z1483,(R Z5266 u84 84),Z1483,Z1483⟩,⟨Z2363,Z5861,Z2363,Z2363⟩,⟨Z3215,Z6690,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z738 15),Z4454,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6148,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,Z6836,Z3352,Z3352⟩⟩,⟨⟨(R u18 Z984 18),(R Z4664 u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2015,(R (R Z5615 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2806,(R Z6402 u92 92),Z2806,Z2806⟩,⟨Z3620,Z7163,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3842,Z7587,(R u1 Z213 1)⟩,⟨Z1320,(R (R Z5165 u78 78) u106 106),Z1320,Z1320⟩,⟨Z2240,(R Z5797 u106 106),Z2240,Z2240⟩,⟨Z3087,Z6571,Z3087,Z3087⟩⟩,⟨⟨Z512,(R (R (R Z4214 u36 36) u84 84) u100 100),Z7742,Z512⟩,⟨Z1506,(R Z5284 u84 84),Z1506,Z1506⟩,⟨(R (R Z2400 u78 78) u106 106),Z5968,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u63 Z3247 63),(R Z6711 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4504,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5406 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,Z6234,Z2619,Z2619⟩,⟨Z3454,(R Z6876 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1064,Z4720,Z1064,Z1064⟩,⟨(R u40 Z2045 40),(R Z5691 u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2871 40),(R Z6444 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3670,(R Z7333 u92 92),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,Z7347,(R u1 Z7 1)⟩,⟨Z1075,(R (R Z4768 u84 84) u86 86),Z1075,Z1075⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5711 u36 36) u100 100),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2912,(R Z6454 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3854,Z7622,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5176 u78 78) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2248,Z5807,Z2248,Z2248⟩,⟨Z3095,Z6588,Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4242 u84 84),Z7754,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1511,(R (R Z5294 u84 84) u106 106),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5984 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4522,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R Z5413 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6250,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z7057,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z7412,(R u65 Z31 65)⟩,⟨Z1181,(R (R Z4862 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2125,Z5743,Z2125,Z2125⟩,⟨Z2965,(R (R Z6486 u92 92) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R Z7648 u92 92),(R u15 Z320 15)⟩,⟨Z1393,(R (R Z5204 u84 84) u86 86),Z1393,Z1393⟩,⟨Z2326,Z5831,Z2326,Z2326⟩,⟨Z3124,(R Z6623 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4294 u86 86),(R Z7794 u118 118),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5325 u86 86),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R Z2505 u104 104),(R Z6023 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3268 63),(R Z6781 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R Z4578 u36 36) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1901,(R Z5535 u106 106),Z1901,Z1901⟩,⟨(R Z2694 u100 100),(R Z6286 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3534,(R Z7110 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z7440,Z88⟩,⟨(R Z1257 u17 17),(R (R Z5072 u78 78) u84 84),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2147,(R (R Z5767 u36 36) u100 100),Z2147,Z2147⟩,⟨Z3002,Z6522,Z3002,Z3002⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4126 u78 78) u86 86),(R (R Z7683 u92 92) u118 118),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1454,(R Z5246 u84 84),Z1454,Z1454⟩,⟨Z2350,(R Z5848 u106 106),Z2350,Z2350⟩,⟨Z3195,Z6672,Z3195,Z3195⟩⟩,⟨⟨Z694,Z4374,Z694,Z694⟩,⟨Z1629,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6128,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z6823 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4632,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1938 40),Z5580,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2757,Z6319,Z2757,Z2757⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3811,Z7482,(R Z162 u12 12)⟩,⟨(R u18 Z1290 18),(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2217,(R (R Z5783 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6552,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u78 78),Z7724,(R u65 Z450 65)⟩,⟨Z1494,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1494,Z1494⟩,⟨Z2368,Z5870,Z2368,Z2368⟩,⟨(R Z3225 u118 118),(R Z6696 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6155,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3361,Z6842,Z3361,Z3361⟩⟩,⟨⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5638,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R Z7295 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7352,(R u65 Z19 65)⟩,⟨(R u18 Z1094 18),(R (R Z4777 u84 84) u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2083,(R (R Z5715 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6462 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R Z7632 u118 118),(R u65 Z238 65)⟩,⟨Z1343,(R Z5183 u78 78),Z1343,Z1343⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5818 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3100,(R Z6596 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z556 79),(R Z4258 u86 86),(R Z7761 u118 118),(R u79 Z556 79)⟩,⟨Z1515,(R Z5299 u84 84),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5995,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4554 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,(R Z5424 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6258,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7070 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7423 u92 92),(R u1 Z37 1)⟩,⟨(R u88 Z1228 88),(R (R Z4866 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R (R Z5755 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,(R Z6491 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4010 u36 36) u100 100),(R Z7655 u92 92),(R u79 Z335 79)⟩,⟨Z1399,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1399,Z1399⟩,⟨Z2330,Z5835,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6654,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u86 86),(R Z7815 u118 118),(R u15 Z621 15)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R (R Z5330 u36 36) u86 86) u100 100),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u49 Z2514 49),Z6028,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z6785,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R (R Z4588 u36 36) u100 100),Z917,Z917⟩,⟨Z1919,(R (R Z5545 u36 36) u100 100),Z1919,Z1919⟩,⟨(R (R Z2698 u84 84) u100 100),Z6291,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3540,(R Z7115 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,Z7448,(R u65 Z115 65)⟩,⟨Z1262,(R (R Z5084 u78 78) u86 86),Z1262,Z1262⟩,⟨Z2151,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2151,Z2151⟩,⟨(R Z3012 u106 106),Z6530,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4146 u78 78),(R (R Z7687 u92 92) u118 118),(R u1 Z414 1)⟩,⟨Z1470,(R Z5255 u84 84),Z1470,Z1470⟩,⟨Z2354,Z5854,Z2354,Z2354⟩,⟨Z3200,Z6678,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4418,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2537 113),Z6134,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R (R Z6827 u92 92) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z969,Z4640,Z969,Z969⟩,⟨(R u70 Z1959 70),Z5599,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2773,Z6336,Z2773,Z2773⟩,⟨Z3602,Z7144,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3823,(R Z7567 u92 92),(R (R Z166 u12 12) u36 36)⟩,⟨Z1298,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1298,Z1298⟩,⟨Z2225,(R (R Z5787 u36 36) u100 100),Z2225,Z2225⟩,⟨(R u127 Z3061 127),Z6560,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4190 u84 84) u86 86),(R Z7728 u118 118),(R Z480 u12 12)⟩,⟨Z1499,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2377,Z5923,Z2377,Z2377⟩,⟨(R u63 Z3232 63),(R Z6702 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4482,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5386 u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),Z6160,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3405,Z6851,Z3405,Z3405⟩⟩,⟨⟨Z1032,Z4700,Z1032,Z1032⟩,⟨(R u40 Z2032 40),Z5661,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2847 127),Z6428,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3645,Z7299,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R Z7360 u118 118),(R u65 Z23 65)⟩,⟨Z1142,(R Z4795 u86 86),Z1142,Z1142⟩,⟨Z2095,(R Z5725 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6472 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z3874,(R Z7638 u92 92),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1366,(R Z5192 u78 78),Z1366,Z1366⟩,⟨(R u76 Z2287 76),Z5823,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3111,Z6608,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7766 u118 118),(R u76 Z600 76)⟩,⟨Z1519,(R Z5307 u84 84),Z1519,Z1519⟩,⟨Z2477,Z6006,Z2477,Z2477⟩,⟨(R u127 Z3260 127),Z6770,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1887,(R (R Z5464 u36 36) u100 100),Z1887,Z1887⟩,⟨(R Z2668 u36 36),Z6270,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7096,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R Z7430 u92 92),(R u1 Z44 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4892,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2139,(R (R Z5759 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2986,Z6496,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),(R Z4024 u106 106),(R Z7673 u92 92),(R u79 Z344 79)⟩,⟨Z1407,(R Z5224 u84 84),Z1407,Z1407⟩,⟨Z2341,(R Z5839 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z6660,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4330 u36 36) u100 100),Z7839,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5337 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6111,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z6792,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,Z4604,Z934,Z934⟩,⟨Z1924,(R (R Z5549 u36 36) u100 100),Z1924,Z1924⟩,⟨(R u49 Z2707 49),(R Z6304 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,Z7119,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,Z7452,(R u65 Z126 65)⟩,⟨Z1273,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1273,Z1273⟩,⟨Z2155,(R (R Z5775 u36 36) u100 100),Z2155,Z2155⟩,⟨(R Z3016 u106 106),Z6536,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z429,(R Z4160 u78 78),Z7697,Z429⟩,⟨Z1480,(R (R Z5261 u84 84) u106 106),Z1480,Z1480⟩,⟨Z2360,Z5858,Z2360,Z2360⟩,⟨Z3209,(R Z6684 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4436,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),Z6140,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z6833,Z3327,Z3327⟩⟩,⟨⟨Z978,(R Z4656 u106 106),Z978,Z978⟩,⟨(R u40 Z1978 40),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2777,Z6346,Z2777,Z2777⟩,⟨Z3616,Z7160,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3830,Z7584,(R (R Z190 u84 84) u100 100)⟩,⟨(R u18 Z1305 18),(R Z5159 u78 78),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2236,Z5794,Z2236,Z2236⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z488 76),(R Z4204 u84 84),Z7737,(R u76 Z488 76)⟩,⟨Z1503,(R Z5281 u84 84),Z1503,Z1503⟩,⟨(R (R Z2396 u78 78) u106 106),Z5951,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u63 Z3239 63),Z6707,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4498,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),(R (R Z5399 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),Z6166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z6861 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z1046 u17 17),Z4712,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u40 Z2039 40),(R (R Z5669 u36 36) u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2855,Z6438,Z2855,Z2855⟩,⟨Z3661,Z7321,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,Z7387,(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),(R (R Z4849 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R Z5736 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6479 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z3879,(R Z7642 u92 92),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R Z1388 u92 92),(R (R Z5197 u84 84) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2303,Z5827,Z2303,Z2303⟩,⟨(R Z3120 u92 92),Z6616,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4282 u86 86),Z7783,(R u76 Z609 76)⟩,⟨Z1527,(R Z5314 u86 86),Z1527,Z1527⟩,⟨(R Z2501 u104 104),Z6015,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3264,Z6775,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4570 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,Z5510,Z1896,Z1896⟩,⟨(R Z2672 u36 36),Z6278,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3517,Z7106,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7434,(R u65 Z65 65)⟩,⟨Z1236,(R (R (R (R Z5063 u36 36) u78 78) u84 84) u100 100),Z1236,Z1236⟩,⟨Z2143,(R (R Z5763 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2991,Z6512,Z2991,Z2991⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4036,(R Z7679 u92 92),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1418 u12 12),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2345,(R Z5843 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6668 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4356,(R Z7852 u118 118),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6122 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),Z6817,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z941 u17 17),Z4620,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1930,Z5562,Z1930,Z1930⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7124,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,Z7465,(R u65 Z130 65)⟩,⟨Z1285,(R Z5144 u78 78),Z1285,Z1285⟩,⟨Z2210,(R (R Z5779 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u63 Z3025 63),Z6547,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4172 u78 78),Z7709,(R u65 Z441 65)⟩,⟨Z1490,(R Z5267 u84 84),Z1490,Z1490⟩,⟨Z2364,Z5862,Z2364,Z2364⟩,⟨Z3216,Z6691,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z739 15),Z4456,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6150,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z6837 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u18 Z985 18),(R Z4672 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2016,Z5619,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R Z6404 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7166,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3843,Z7596,(R Z218 u6 6)⟩,⟨Z1321,(R Z5166 u78 78),Z1321,Z1321⟩,⟨Z2241,(R Z5798 u106 106),Z2241,Z2241⟩,⟨Z3091,Z6572,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7744,(R u15 Z531 15)⟩,⟨Z1507,(R Z5288 u84 84),Z1507,Z1507⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6712 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5408 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),Z6242,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z6878,Z3455,Z3455⟩⟩,⟨⟨(R Z1070 u86 86),Z4724,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2046 40),Z5704,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2881 u24 24),Z6446,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3689,(R Z7338 u92 92),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30415 ok30415)
