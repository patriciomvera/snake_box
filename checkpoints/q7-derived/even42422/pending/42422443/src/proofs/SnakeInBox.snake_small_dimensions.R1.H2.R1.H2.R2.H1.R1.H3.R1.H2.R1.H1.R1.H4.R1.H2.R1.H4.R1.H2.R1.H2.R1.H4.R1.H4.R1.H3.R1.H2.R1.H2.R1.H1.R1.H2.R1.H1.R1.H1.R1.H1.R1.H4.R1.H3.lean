import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s20880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767320) (lf 90117) (lf 90117)) (node (lf 3020201997) (lf 1004396184519131144) (lf 3020201997) (lf 3020201997)) (node (lf 1826911) (lf 115454895603724) (lf 1826911) (lf 1826911)) (lf 3490079)) (node (node (lf 24740957921293) (lf 9150539909450900865052) (lf 24740957921293) (lf 24740957921293)) (node (lf 105565532897448) (lf 122609640030244) (lf 105565532897448) (lf 105565532897448)) (node (lf 16846250155) (lf 101161244229668) (lf 16846250155) (lf 16846250155)) (lf 3178845)) (node (node (lf 31337759285257) (lf 7084387488397454164012) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 122609640030282) (lf 581699) (lf 581699)) (node (lf 1135041812513980628) (lf 1098979471933538360) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 927848736896958504)) (node (node (lf 10805813393) (lf 8855274924974350483510) (lf 10805813393) (lf 10805813393)) (node (lf 64327135158341) (lf 74772965261320) (lf 64327135158341) (lf 64327135158341)) (lf 16980549821) (lf 7600833256674315042832))) (node (node (node (lf 1335443) (lf 1135012667535654936) (lf 1335443) (lf 1335443)) (node (lf 7583670313) (lf 122605478772748) (lf 7583670313) (lf 7583670313)) (node (lf 106994141370981130044981282) (lf 6936741465019331723284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326251)) (node (node (lf 1187857) (lf 7895981175048344272936) (lf 1187857) (lf 1187857)) (node (lf 846779546229620890) (lf 122606955561002) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1957999) (lf 134148203773988) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 14698111123) (lf 9150548925446248644652) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 14967046236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9150697582724241866934) (lf 103361073086524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 14631329882)) (node (node (lf 10847144904496058220550) (lf 8855392024062220468288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1761367) (lf 846758097832804364) (lf 1761367) (lf 1761367)) (lf 2056415) (lf 8855274904083629555728))) (node (node (node (lf 4765048839) (lf 9297915703657241051164) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 6376095756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876069) (lf 945837291111743508) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 12013723795) (lf 9150404808059149271080) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 122610043519032) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852679219) (lf 134148203970596) (lf 7852679219) (lf 7852679219)) (lf 3391869)) (node (node (lf 846764701413228692) (lf 105565599039546) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12322920488879339913230) (lf 74773770108936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303956054201) (lf 108857825771590) (lf 141303956054201) (lf 141303956054201)) (lf 963883583041880142)) (node (node (lf 3825541157) (lf 1080977167783559246) (lf 3825541157) (lf 3825541157)) (node (lf 9076798002144061472918) (lf 828755793682972684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249050873) (lf 819740897712504856))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (node (lf 1515577) (lf 122605479215124) (lf 1515577) (lf 1515577)) (node (lf 1108016365720617126) (lf 1098959680724336660) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342667)) (node (node (lf 116558232961156) (lf 100067101294636) (lf 116558232961156) (lf 116558232961156)) (node (lf 516155) (lf 14967046212) (lf 516155) (lf 516155)) (node (lf 68727597867093) (lf 846777891995222072) (lf 68727597867093) (lf 68727597867093)) (lf 94568939094040)) (node (node (lf 1269903) (lf 119860995244116) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222074355730) (lf 765686710423339016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315707) (lf 774698303697911824)) (node (node (lf 10994736873683535806474) (lf 1135026961187078234) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122060489244826) (lf 945859281344233484) (lf 122060489244826) (lf 122060489244826)) (lf 3244301) (lf 1134999473395925016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12617883818) (lf 74773166587912) (lf 12617883818) (lf 12617883818)) (node (lf 778319) (lf 134154915053580) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 9887652997285959254020) (lf 9150566931048665137180) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 136352328261800) (lf 14966128676) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980467885) (lf 891816085010481188) (lf 16980467885) (lf 16980467885)) (lf 3375457)) (node (node (lf 10330428900450345598984) (lf 8043645201829859950636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 14966030410) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 103360267583548) (lf 8121147479) (lf 8121147479)) (lf 878307491996762156)) (node (node (lf 319523) (lf 981884780768084022) (lf 319523) (lf 319523)) (node (lf 51132995510293) (lf 891787499989942280) (lf 51132995510293) (lf 51132995510293)) (lf 1007735) (lf 8855211853688846254096))) (node (node (node (lf 1409359877) (lf 1135026961187029016) (lf 1409359877) (lf 1409359877)) (node (lf 4362412049) (lf 93464864047116) (lf 4362412049) (lf 4362412049)) (node (lf 1876163) (lf 828743700263141396) (lf 1876163) (lf 1876163)) (lf 3195187)) (node (node (lf 10805715081) (lf 9150359772062875484200) (lf 10805715081) (lf 10805715081)) (node (lf 1126002723126591642) (lf 122607492431922) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040943823) (lf 108858631045156) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 1116987273641721900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294601) (lf 14966128732) (lf 4765294601) (lf 4765294601)) (node (lf 66528306077753) (lf 1098987168514752580) (lf 66528306077753) (lf 66528306077753)) (lf 16644333688)) (node (node (lf 15503532199) (lf 8855419045659984740416) (lf 15503532199) (lf 15503532199)) (node (lf 119311441748167) (lf 91262015537164) (lf 119311441748167) (lf 119311441748167)) (lf 1153058960071049438) (lf 8855301925681393827856))) (node (node (node (lf 13355786375) (lf 7822194192156302082076) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 134148203995148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 1098959680724041748) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 14161436819) (lf 864783493874843688) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021021) (lf 122608163520572) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846332147) (lf 91266444984358) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 103364831715476) (lf 136351925076026) (lf 103364831715476) (lf 103364831715476)) (node (lf 1974479) (lf 666607517815701512) (lf 1974479) (lf 1974479)) (node (lf 1153058410315055288) (lf 14496268362) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 116561319559252)) (node (node (lf 57727112224777) (lf 9150566961834990714964) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564376788) (lf 97861098684428) (lf 14564376788) (lf 14564376788)) (lf 17249018049) (lf 85768349646872))) (node (node (node (lf 756683911430455428) (lf 8855256896282189807644) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772715033) (lf 122605479362580) (lf 31339772715033) (lf 31339772715033)) (node (lf 66528037642281) (lf 118758396182564) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 1677910035) (lf 116559775957036) (lf 1677910035) (lf 1677910035)) (node (lf 8657575997) (lf 14966128708) (lf 8657575997) (lf 8657575997)) (node (lf 13724936103172250566740) (lf 101161244327992) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107215269134360)) (node (node (lf 1826959) (lf 131955757547606) (lf 1826959) (lf 1826959)) (node (lf 133604958691475) (lf 7305739390291907379208) (lf 133604958691475) (lf 133604958691475)) (lf 2072701) (lf 7822122127965194256400)) (node (node (lf 15772000427) (lf 1135039055815114848) (lf 15772000427) (lf 15772000427)) (node (lf 68725987057755) (lf 108856349327372) (lf 68725987057755) (lf 68725987057755)) (lf 3178773) (lf 927836086473162776)))) (node (node (node (node (lf 1335429) (lf 1116992771199516696) (lf 1335429) (lf 1335429)) (node (lf 16040386703) (lf 122604673908744) (lf 16040386703) (lf 16040386703)) (node (lf 1585337444088922204) (lf 846758097832935444) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162407)) (node (node (lf 5301723147) (lf 1134992876326617116) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550600218) (lf 1004403883113906214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072817) (lf 103360267517988) (lf 2072817) (lf 2072817)) (lf 3490145)) (node (node (lf 3959660571) (lf 9298023798844391161900) (lf 3959660571) (lf 3959660571)) (node (lf 6912860231) (lf 118761349439570) (lf 6912860231) (lf 6912860231)) (node (lf 16712130791) (lf 891816087292264508) (lf 16712130791) (lf 16712130791)) (lf 963877534184423468)) (node (node (lf 1400995) (lf 9150666024534118629430) (lf 1400995) (lf 1400995)) (node (lf 119311307530389) (lf 945830694713180168) (lf 119311307530389) (lf 119311307530389)) (lf 909407) (lf 102264245534736))) (node (node (node (lf 4630618117) (lf 6346436651858344083484) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474045837328) (lf 6375899148) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1892547) (lf 828743702276407316) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 5570207763) (lf 105564391079976) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 118759201955890) (lf 68723839311931) (lf 68723839311931)) (node (lf 1958095) (lf 118761349333028) (lf 1958095) (lf 1958095)) (lf 3252619)) (node (node (lf 33537050976269) (lf 9298276000423524368428) (lf 33537050976269) (lf 33537050976269)) (node (lf 180326886834184) (lf 134155384815720) (lf 180326886834184) (lf 180326886834184)) (node (lf 13872528070710259417144) (lf 115454895603780) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878307492667850806)) (node (node (lf 1384489) (lf 1135012667535917120) (lf 1384489) (lf 1384489)) (node (lf 119311441649815) (lf 4563697676) (lf 119311441649815) (lf 119311441649815)) (lf 8658067553) (lf 981863890047156240))) (node (node (node (lf 13355901063) (lf 9150359765465805717532) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 1004396185324437524) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 972892978165727252) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 46731190542357) (lf 954855486422417448) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100905906333) (lf 103360469106748) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577880243) (lf 891806189405896746) (lf 16577880243) (lf 16577880243)) (lf 107212047581200)) (node (node (lf 221199) (lf 117660629778496) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 846751500763168776) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 1098997070428012626) (lf 8389615707) (lf 8389615707)) (lf 119857706958938)) (node (node (lf 89464347826474012186542088) (lf 1135023662652194900) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16644776148) (lf 891813885987192844) (lf 16644776148) (lf 16644776148)) (lf 3187075) (lf 819747494782369816))) (node (node (node (lf 1138699) (lf 8043645193033766928412) (lf 1138699) (lf 1138699)) (node (lf 66524816023593) (lf 122607492284452) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925227) (lf 93464662720548) (lf 1925227) (lf 1925227)) (lf 3342675)) (node (node (lf 5838659603) (lf 131952938975276) (lf 5838659603) (lf 5838659603)) (node (lf 141300197728417) (lf 122608834658374) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104933028069) (lf 891813888269008952) (lf 139104933028069) (lf 139104933028069)) (lf 878296495806578716)) (node (node (lf 2214830097) (lf 136354072559706) (lf 2214830097) (lf 2214830097)) (node (lf 8043744303020015894674) (lf 7305757404690416893960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020102025499227619388) (lf 6346436645261274316816)) (node (node (lf 1417261) (lf 122607492390962) (lf 1417261) (lf 1417261)) (node (lf 68725718605853) (lf 6979878924) (lf 68725718605853) (lf 68725718605853)) (lf 3375385) (lf 94564442800152)))) (node (node (node (node (lf 1335431) (lf 963875879145439256) (lf 1335431) (lf 1335431)) (node (lf 15973269646) (lf 122604674056200) (lf 15973269646) (lf 15973269646)) (node (lf 1585337444088922144) (lf 81370840072212) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3309863)) (node (node (lf 1187983) (lf 94569274638376) (lf 1187983) (lf 1187983)) (node (lf 138001394393259) (lf 122610043371558) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980418733) (lf 115454224400420) (lf 16980418733) (lf 16980418733)) (lf 3260771)) (node (node (lf 10537361547) (lf 8855392013067104190508) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 122609640210514) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880247) (lf 945859282015502396) (lf 16577880247) (lf 16577880247)) (lf 13087801408)) (node (node (lf 10773348921001831055364) (lf 1080966172667281466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118761551708308) (lf 1098953083654471688) (lf 118761551708308) (lf 118761551708308)) (lf 2105583) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 8043537106642709839900) (lf 10000343173) (lf 10000343173)) (node (lf 11289920815357025861650) (lf 6375948300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990851) (lf 846758098772656148) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 101161445654584) (lf 68723839311917) (lf 68723839311917)) (node (lf 1974511) (lf 14496268324) (lf 1974511) (lf 1974511)) (lf 3506553)) (node (node (lf 85837127663781805736280084) (lf 12214599734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519691862294538) (lf 74771354189832) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905775325369) (lf 134154915053636) (lf 136905775325369) (lf 136905775325369)) (lf 1116999922186387510)) (node (node (lf 2751782921) (lf 8043735292514105196622) (lf 2751782921) (lf 2751782921)) (node (lf 135804116066455) (lf 6174310412) (lf 135804116066455) (lf 135804116066455)) (lf 8658034753) (lf 9298239956233342550032))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107986675685277862) (lf 81370236354580) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040911015) (lf 118757188763668) (lf 16040911015) (lf 16040911015)) (lf 3162443)) (node (node (lf 117108525670533) (lf 1116985074618466344) (lf 117108525670533) (lf 117108525670533)) (node (lf 9298023808194401632412) (lf 14965882948) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9224480056519836713138) (lf 846777889579302968) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927848735286345744)) (node (node (lf 1319063) (lf 138551351017536) (lf 1319063) (lf 1319063)) (node (lf 102158438020456222141603906) (lf 74773770305544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599019) (lf 134154915053672) (lf 16980599019) (lf 16980599019)) (lf 138551552344160)) (node (node (lf 11342758024) (lf 1080981565830070358) (lf 11342758024) (lf 11342758024)) (node (lf 104576584825608357357961242) (lf 1098979471933243404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3285391) (lf 981877083783626776))) (node (node (node (lf 5033517067) (lf 9298023790048298139676) (lf 5033517067) (lf 5033517067)) (node (lf 106115288719529) (lf 14965833764) (lf 106115288719529) (lf 106115288719529)) (node (lf 1958123) (lf 846777889042399268) (lf 1958123) (lf 1958123)) (lf 3359067)) (node (node (lf 12282159239) (lf 7600878308063751618604) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620096901280) (lf 122608834805830) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9298276040563618513108) (lf 118759604584504) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1080971123422527516)) (node (node (lf 4362346521) (lf 16912449632) (lf 4362346521) (lf 4362346521)) (node (lf 1744981) (lf 846751502910849032) (lf 1744981) (lf 1744981)) (lf 16980599029) (lf 8855193839290336739344)) (node (node (lf 33538124898341) (lf 74773166325768) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725718556701) (lf 108858631045132) (lf 68725718556701) (lf 68725718556701)) (lf 3391773) (lf 12214255640))))) (node (node (node (node (node (lf 90119) (lf 14630469656) (lf 90119) (lf 90119)) (node (lf 4094009357) (lf 1004400582565707784) (lf 4094009357) (lf 4094009357)) (node (lf 794719) (lf 115455700910092) (lf 794719) (lf 794719)) (lf 3522847)) (node (node (lf 9887580933094851559428) (lf 9298113862040845713436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136352328261814) (lf 14967046180) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980517099) (lf 101162049536036) (lf 16980517099) (lf 16980517099)) (lf 3244381)) (node (node (lf 10330320810210796666888) (lf 7600923344060025405484) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 14496292938) (lf 614467) (lf 614467)) (node (lf 1135043461982748884) (lf 891816085010546748) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 963877533915988008)) (node (node (lf 12953329821) (lf 864791190456238134) (lf 12953329821) (lf 12953329821)) (node (lf 46734814781461) (lf 1098953083654275080) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606975676) (lf 7822194185559232315408))) (node (node (node (lf 1597587) (lf 1080980466318344216) (lf 1597587) (lf 1597587)) (node (lf 4362444817) (lf 6375637004) (lf 4362444817) (lf 4362444817)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 1140957193) (lf 8043555127638289121320) (lf 1140957193) (lf 1140957193)) (node (lf 1126003273486450858) (lf 122610043404330) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7584211023) (lf 945864778902454308) (lf 7584211023) (lf 7584211023)) (lf 3408241)) (node (node (lf 12550627467) (lf 981879283209945132) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 14967046248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2039929) (lf 1098981670956892220) (lf 2039929) (lf 2039929)) (lf 1597536)) (node (node (lf 88859811120682653817520134) (lf 963875879816708160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12617996332616565440534) (lf 81368424022028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2023663) (lf 9150422809263519252496))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 14966030348) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 118757188468756) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 14161207443) (lf 7084387486198430908456) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 122607895380024) (lf 139101174472891) (lf 139101174472891)) (node (lf 8255332403) (lf 134148204068900) (lf 8255332403) (lf 8255332403)) (lf 3416479)) (node (node (lf 87971467575444) (lf 116560715481146) (lf 87971467575444) (lf 87971467575444)) (node (lf 16040714439) (lf 1098953083653816328) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284696) (lf 118760544108614) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 981901273039798307)) (node (node (lf 2751766537) (lf 8043744303011894837332) (lf 2751766537) (lf 2751766537)) (node (lf 9076798001593970114710) (lf 846770192460890124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050865) (lf 837755296490422296))) (node (node (node (lf 92918464454789) (lf 136349911810076) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737953558569) (lf 1004418175557320724) (lf 35737953558569) (lf 35737953558569)) (node (lf 7584161895) (lf 828753594659684388) (lf 7584161895) (lf 7584161895)) (lf 3359055)) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516151) (lf 6376095812) (lf 516151) (lf 516151)) (node (lf 112434676557187077582389332) (lf 891813885987291192) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107213926793240)) (node (node (lf 1826971) (lf 14227865684) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 6936777487219280986120) (lf 120410953392339) (lf 120410953392339)) (lf 16846250203) (lf 9663873040)) (node (node (lf 90068884532266470469812234) (lf 9298239996915272777818) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1126021967331868826) (lf 118759872757772) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293453) (lf 11543085080)))) (node (node (node (node (lf 1106053) (lf 16912449560) (lf 1106053) (lf 1106053)) (node (lf 11476983951) (lf 122604673859592) (lf 11476983951) (lf 11476983951)) (node (lf 1827035) (lf 6980075532) (lf 1827035) (lf 1827035)) (lf 3260709)) (node (node (lf 9887652997286160605188) (lf 9298140883638609985564) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1531963) (lf 134148203995172) (lf 1531963) (lf 1531963)) (node (lf 1925293) (lf 103359059558436) (lf 1925293) (lf 1925293)) (lf 3408225)) (node (node (lf 10330428900450345582600) (lf 864785692898099244) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953940565910645915652) (lf 14966128714) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121147447) (lf 103361072889916) (lf 8121147447) (lf 8121147447)) (lf 927836092177694764)) (node (node (lf 352291) (lf 9298140897932261146678) (lf 352291) (lf 352291)) (node (lf 64327672045589) (lf 9002902895471056437256) (lf 64327672045589) (lf 64327672045589)) (lf 1007727) (lf 9150359758868735950864))) (node (node (node (lf 2483101701) (lf 136347495694360) (lf 2483101701) (lf 2483101701)) (node (lf 7583834153) (lf 97862910623756) (lf 7583834153) (lf 7583834153)) (node (lf 1876131) (lf 7748461254658811691028) (lf 1876131) (lf 1876131)) (lf 3277107)) (node (node (lf 87970662170760) (lf 9297933724652820332584) (lf 87970662170760) (lf 87970662170760)) (node (lf 1548349) (lf 1004411580500721714) (lf 1548349) (lf 1548349)) (node (lf 1958123) (lf 1098987168514752548) (lf 1958123) (lf 1958123)) (lf 3539313)) (node (node (lf 1286173) (lf 1135001672419639340) (lf 1286173) (lf 1286173)) (node (lf 7047012361) (lf 134148203995228) (lf 7047012361) (lf 7047012361)) (node (lf 13872528070710259515496) (lf 14496120900) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 16643981379)) (node (node (lf 12282290311) (lf 9298140903429819285568) (lf 12282290311) (lf 12282290311)) (node (lf 135804250415315) (lf 93461307228172) (lf 135804250415315) (lf 135804250415315)) (lf 2105473) (lf 9150449830861283524624))) (node (node (node (lf 11208351879) (lf 8043555121041219354652) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730988573316399126) (lf 134155384815628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852564517) (lf 972886381095862292) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 1220629) (lf 8855301938875533361192) (lf 1220629) (lf 1220629)) (node (lf 106115557073053) (lf 103360468959292) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443662547) (lf 91266445033510) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 270359) (lf 138550948364346) (lf 270359) (lf 270359)) (node (lf 1695889) (lf 9002677715489687502856) (lf 1695889) (lf 1695889)) (node (lf 1153058410180837560) (lf 6980075594) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1080980471888609364)) (node (node (lf 3825541129) (lf 9298140914424935563348) (lf 3825541129) (lf 3825541129)) (node (lf 136354006221012) (lf 97863514603532) (lf 136354006221012) (lf 136354006221012)) (lf 17248952513) (lf 1134992876326060056))) (node (node (node (lf 92368171745412) (lf 837755299040804892) (lf 92368171745412) (lf 92368171745412)) (node (lf 66524279136297) (lf 122605479460884) (lf 66524279136297) (lf 66524279136297)) (node (lf 7584161833) (lf 91266444738596) (lf 7584161833) (lf 7584161833)) (lf 3227987)) (node (node (lf 1677910023) (lf 117659287601196) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288241696) (lf 134148203995204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104933028083) (lf 101162049634360) (lf 139104933028083) (lf 139104933028083)) (lf 131954482479128)) (node (node (lf 999887088542466190) (lf 136353804124246) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 133605361377491) (lf 972878683709046792) (lf 133605361377491) (lf 133605361377491)) (lf 70926889558109) (lf 702640713149677584)) (node (node (lf 12550758539) (lf 1135043453861691488) (lf 12550758539) (lf 12550758539)) (node (lf 53332555816989) (lf 115454224400396) (lf 53332555816989) (lf 53332555816989)) (lf 3277077) (lf 954857684640038936)))) (node (node (node (node (lf 1597573) (lf 864793387331960856) (lf 1597573) (lf 1597573)) (node (lf 11409866894) (lf 1004418174752014344) (lf 11409866894) (lf 11409866894)) (node (lf 1585320401457348640) (lf 81368424153108) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211559)) (node (node (lf 5301723143) (lf 9150666010240467468316) (lf 5301723143) (lf 5301723143)) (node (lf 103916399648939) (lf 122606687125542) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980517037) (lf 103361072824356) (lf 16980517037) (lf 16980517037)) (lf 3514795)) (node (node (lf 6107144219) (lf 927836087681400876) (lf 6107144219) (lf 6107144219)) (node (lf 5302181895) (lf 122610043732050) (lf 5302181895) (lf 5302181895)) (node (lf 16712130775) (lf 118759872872508) (lf 16712130775) (lf 16712130775)) (lf 1080971124496269356)) (node (node (lf 1466531) (lf 864793389479493690) (lf 1466531) (lf 1466531)) (node (lf 134704470319253) (lf 118756383358984) (lf 134704470319253) (lf 134704470319253)) (lf 115457138689183988937637950) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (node (lf 1369155863667081232) (lf 14965833740) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1892515) (lf 9002839851673342902292) (lf 1892515) (lf 1892515)) (lf 3178809)) (node (node (lf 5570224147) (lf 116559507521576) (lf 5570224147) (lf 5570224147)) (node (lf 33539064438813) (lf 122610043469874) (lf 33539064438813) (lf 33539064438813)) (node (lf 1974385) (lf 115454895603748) (lf 1974385) (lf 1974385)) (lf 3375481)) (node (node (lf 51129237020685) (lf 102266795671606) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519692063694914) (lf 666607512983797768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13872528070710125199416) (lf 1098993765584617540) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 927848737836482614)) (node (node (lf 2751782949) (lf 9150666030031676768320) (lf 2751782949) (lf 2751782949)) (node (lf 135804250415255) (lf 108856349065228) (lf 135804250415255) (lf 135804250415255)) (lf 8658067521) (lf 1080943082923098128))) (node (node (node (lf 13356032135) (lf 9297933718055750565916) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 1004400583371014164) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274535) (lf 945837291782946836) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 10182981044251920580612) (lf 9298113868637915480104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864795044787617948) (lf 108858027065412) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16846315731) (lf 93465468239914) (lf 16846315731) (lf 16846315731)) (lf 878294295977984016)) (node (node (lf 188431) (lf 12885688384) (lf 188431) (lf 188431)) (node (lf 50033618231379) (lf 74771354386440) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 1098993765584699474) (lf 8389615675) (lf 8389615675)) (lf 1080983770423492698)) (node (node (lf 101716168335497) (lf 9298239993616737894484) (lf 101716168335497) (lf 101716168335497)) (node (lf 1794139) (lf 118759604289548) (lf 1794139) (lf 1794139)) (lf 3219847) (lf 864783491727163416))) (node (node (node (lf 2885787659) (lf 864776896805077020) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023577) (lf 122607894986788) (lf 66524816023577) (lf 66524816023577)) (node (lf 8255266891) (lf 97861098684452) (lf 8255266891) (lf 8255266891)) (lf 3359063)) (node (node (lf 5838921751) (lf 136350985551916) (lf 5838921751) (lf 5838921751)) (node (lf 141300197695649) (lf 1004418178912763974) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104933028053) (lf 118759604437048) (lf 139104933028053) (lf 139104933028053)) (lf 13087506460)) (node (node (lf 4362346525) (lf 138553095848026) (lf 4362346525) (lf 4362346525)) (node (lf 8929188018558074372242) (lf 846751501702889480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 114852675792889672658288700) (lf 92368640737296)) (node (node (lf 3020251173) (lf 14966128703) (lf 3020251173) (lf 3020251173)) (node (lf 68725987057749) (lf 134148203773964) (lf 68725987057749) (lf 68725987057749)) (lf 3424537) (lf 1080958476085461016)))) (node (node (node (node (lf 1597575) (lf 105559559241752) (lf 1597575) (lf 1597575)) (node (lf 130853293572238) (lf 1098953083654496264) (lf 130853293572238) (lf 130853293572238)) (node (lf 876645) (lf 1098959680723779604) (lf 876645) (lf 876645)) (lf 3424553)) (node (node (lf 1171595) (lf 6715389554328785485864) (lf 1171595) (lf 1171595)) (node (lf 102816351084699) (lf 122606687322150) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876141) (lf 14496071716) (lf 1876141) (lf 1876141)) (lf 3342691)) (node (node (lf 12550643867) (lf 9150539918246993887276) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 1098993765584724050) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781975) (lf 945859282820808764) (lf 16577781975) (lf 16577781975)) (lf 13826023502)) (node (node (lf 10773348923200854310916) (lf 1135009369001033786) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1098997070630109332) (lf 1098953083654569992) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2105567) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 756690505747988508) (lf 1105927) (lf 1105927)) (node (lf 837769598262853778) (lf 115455096930316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990819) (lf 972880883537641492) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 122607895085112) (lf 68723839311901) (lf 68723839311901)) (node (lf 2105585) (lf 14496366628) (lf 2105585) (lf 2105585)) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 131953610063926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 891787497707765768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303956283609) (lf 6980075588) (lf 141303956283609) (lf 141303956283609)) (lf 1080971125838446656)) (node (node (lf 7046766631) (lf 954876377143345230) (lf 7046766631) (lf 7046766631)) (node (lf 9076798002144061571270) (lf 6979616780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8657969249) (lf 9298275985030361579536))) (node (node (node (lf 1677860873) (lf 116558702215196) (lf 1677860873) (lf 1677860873)) (node (lf 1107986675685277846) (lf 122605479165972) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577781959) (lf 1098997066267262996) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 85771907383428) (lf 1134999473396383784) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135011022429847708) (lf 115455096930372) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2007157) (lf 7305757431078695960632) (lf 2007157) (lf 2007157)) (lf 954870333050617872)) (node (node (lf 1319055) (lf 13825212494) (lf 1319055) (lf 1319055)) (node (lf 102157552558725185994768402) (lf 747672311913824264) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599003) (lf 134148204068956) (lf 16980599003) (lf 16980599003)) (lf 1117024662070427760)) (node (node (lf 101166412513416) (lf 9150666042126304673878) (lf 101166412513416) (lf 101166412513416)) (node (lf 104576584825608357357895706) (lf 103358656905228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163) (lf 92365419511832))) (node (node (node (lf 11476787339) (lf 8043735265026314502172) (lf 11476787339) (lf 11476787339)) (node (lf 136902151184567) (lf 122608834625572) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056427) (lf 101159633616932) (lf 2056427) (lf 2056427)) (lf 3391835)) (node (node (lf 14429642887) (lf 7822239236948668891180) (lf 14429642887) (lf 14429642887)) (node (lf 140750441906336) (lf 1098987168514957382) (lf 140750441906336) (lf 140750441906336)) (node (lf 1135043461982863588) (lf 118759604682808) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 774711505823563816)) (node (node (lf 6509830169) (lf 136355548954736) (lf 6509830169) (lf 6509830169)) (node (lf 51132995625029) (lf 846751503716155400) (lf 51132995625029) (lf 51132995625029)) (lf 16980598973) (lf 94567664025616)) (node (node (lf 24741897609229) (lf 122604673597448) (lf 24741897609229) (lf 24741897609229)) (node (lf 12839492374438441861204) (lf 1098987168514752524) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3522845) (lf 12482723864))))) (node (node (node (node (node (lf 155655) (lf 786456) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 1004403881100640264) (lf 33538124849165) (lf 33538124849165)) (node (lf 778331) (lf 14496268300) (lf 778331) (lf 778331)) (lf 3178789)) (node (node (lf 9887652990688889487364) (lf 981870487116922908) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136351858475176) (lf 6376095780) (lf 136351858475176) (lf 136351858475176)) (node (lf 1974507) (lf 1098979471933243428) (lf 1974507) (lf 1974507)) (lf 3277149)) (node (node (lf 10330428900450345598996) (lf 7822284272944942678060) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 680003) (lf 14967046218) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 945859281344299068) (lf 2023543) (lf 2023543)) (lf 1080971124227833896)) (node (node (lf 12953329809) (lf 8855301946572114755638) (lf 12953329809) (lf 12953329809)) (node (lf 64327135158293) (lf 891787497976676360) (lf 64327135158293) (lf 64327135158293)) (lf 1056887) (lf 7895981161854204739600))) (node (node (node (lf 7158066364012550996100) (lf 119853210615832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834157) (lf 14965571596) (lf 7583834157) (lf 7583834157)) (node (lf 1925349) (lf 828743699860488212) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 10035172900632860393480) (lf 774711501327269928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1126003273486450842) (lf 93464864456746) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449960527) (lf 118760543928356) (lf 7449960527) (lf 7449960527)) (lf 3441009)) (node (node (lf 14698111115) (lf 9298140892434703007788) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 134154915053663) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528440393785) (lf 118760543928388) (lf 66528440393785) (lf 66528440393785)) (lf 16107724912)) (node (node (lf 12282306727) (lf 9150548936441364922432) (lf 12282306727) (lf 12282306727)) (node (lf 12618104422856248672278) (lf 118757188075532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023647) (lf 7822284257551779889168))) (node (node (node (lf 10134560903) (lf 6715389547731715719196) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 6980100108) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 81370035027988) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 12013756563) (lf 8855274917277769089064) (lf 12013756563) (lf 12013756563)) (node (lf 103916399599773) (lf 1099000916973879352) (lf 103916399599773) (lf 103916399599773)) (node (lf 7718199347) (lf 972878685722312742) (lf 7718199347) (lf 7718199347)) (lf 3506557)) (node (node (lf 103364831715482) (lf 12483035194) (lf 103364831715482) (lf 103364831715482)) (node (lf 13893165199) (lf 6789068426640514777096) (lf 13893165199) (lf 13893165199)) (node (lf 1153058410315284664) (lf 118760544206918) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981901280086278228)) (node (node (lf 7046766629) (lf 963886874932985940) (lf 7046766629) (lf 7046766629)) (node (lf 136903762043093) (lf 93464662720524) (lf 136903762043093) (lf 136903762043093)) (lf 17249050817) (lf 864776894657298456))) (node (node (node (lf 756683911430455428) (lf 138548935098396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737953558553) (lf 122610043224084) (lf 35737953558553) (lf 35737953558553)) (node (lf 8121032805) (lf 91264028819492) (lf 8121032805) (lf 8121032805)) (lf 3440975)) (node (node (lf 116558702747780) (lf 105564659515436) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 14966030404) (lf 1581121) (lf 1581121)) (node (lf 13724918087124272316500) (lf 945857082321043512) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1597464)) (node (node (lf 1237135) (lf 131955623329876) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 6936804508817045258248) (lf 133605092925651) (lf 133605092925651)) (lf 16846119099) (lf 864770297587499024)) (node (node (lf 12550774955) (lf 9298276025712291807322) (lf 12550774955) (lf 12550774955)) (node (lf 137453853434010) (lf 103360267517964) (lf 137453853434010) (lf 137453853434010)) (lf 3326221) (lf 819749693805658136)))) (node (node (node (node (lf 1138821) (lf 864791188308672536) (lf 1138821) (lf 1138821)) (node (lf 16040419495) (lf 1004411577682149384) (lf 16040419495) (lf 16040419495)) (node (lf 1827031) (lf 134148203970572) (lf 1827031) (lf 1827031)) (lf 3309861)) (node (node (lf 1171471) (lf 1080949679992864796) (lf 1171471) (lf 1171471)) (node (lf 67624059232307) (lf 134155384815652) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980517093) (lf 945859281344233508) (lf 16980517093) (lf 16980517093)) (lf 3440993)) (node (node (lf 1269787) (lf 8855301941074556616748) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 134148203995210) (lf 1630279) (lf 1630279)) (node (lf 7986667575) (lf 972886383780216892) (lf 7986667575) (lf 7986667575)) (lf 927848737165393964)) (node (node (lf 417827) (lf 1080963973644025910) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 118756383211528) (lf 64327135043605) (lf 64327135043605)) (lf 1007711) (lf 9297933711458680799248))) (node (node (node (lf 1409392645) (lf 138546787385368) (lf 1409392645) (lf 1409392645)) (node (lf 7583637521) (lf 101161445556236) (lf 7583637521) (lf 7583637521)) (node (lf 1925351) (lf 972878684514353172) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (node (lf 35738222026797) (lf 122607492481074) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911055) (lf 14496120868) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 51129237069845) (lf 9150666019036560490540) (lf 51129237069845) (lf 51129237069845)) (node (lf 7046995977) (lf 134155384815708) (lf 7046995977) (lf 7046995977)) (node (lf 13872528070710259515448) (lf 6174621764) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 16644595832)) (node (node (lf 15503646887) (lf 1080969471202164800) (lf 15503646887) (lf 15503646887)) (node (lf 119311441748119) (lf 101158828146700) (lf 119311441748119) (lf 119311441748119)) (lf 8658067577) (lf 8855391997673941401616))) (node (node (node (lf 13355835527) (lf 774704904257503260) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 81370236092436) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 9002902902068126203924) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 15944596496403) (lf 9150449844055423057960) (lf 15944596496403) (lf 15944596496403)) (node (lf 139101174472877) (lf 122608163569724) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443662515) (lf 118758396723238) (lf 16443662515) (lf 16443662515)) (lf 3441023)) (node (node (lf 270351) (lf 113262583201856) (lf 270351) (lf 270351)) (node (lf 1974417) (lf 747672307484622856) (lf 1974417) (lf 1974417)) (node (lf 8389615731) (lf 118761349414994) (lf 8389615731) (lf 8389615731)) (lf 1135023667417153620)) (node (node (lf 7046897705) (lf 1080980466318442580) (lf 7046897705) (lf 7046897705)) (node (lf 136354006221012) (lf 846777889042399244) (lf 136354006221012) (lf 136354006221012)) (lf 1157563659344281792) (lf 774711497837576216))) (node (node (node (lf 92368641532038) (lf 8855274910680699322396) (lf 92368641532038) (lf 92368641532038)) (node (lf 66524279136281) (lf 1099000914557960212) (lf 66524279136281) (lf 66524279136281)) (node (lf 8121032745) (lf 828755793682972708) (lf 8121032745) (lf 8121032745)) (lf 3277139)) (node (node (lf 3691192343) (lf 119858310889516) (lf 3691192343) (lf 3691192343)) (node (lf 106115557171361) (lf 134155384815684) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905641320661) (lf 1098979471933341752) (lf 136905641320661) (lf 136905641320661)) (lf 136352529055768)) (node (node (lf 1318945) (lf 14630518874) (lf 1318945) (lf 1318945)) (node (lf 133605092909203) (lf 828737105206640648) (lf 133605092909203) (lf 133605092909203)) (lf 68727329235005) (lf 8855139796094808195088)) (node (node (lf 15772115115) (lf 9298276037806919712880) (lf 15772115115) (lf 15772115115)) (node (lf 68725718605909) (lf 14496071692) (lf 68725718605909) (lf 68725718605909)) (lf 3293461) (lf 963864884028997656)))) (node (node (node (node (lf 1138823) (lf 1135009369000722456) (lf 1138823) (lf 1138823)) (node (lf 15973302438) (lf 122610043125768) (lf 15973302438) (lf 15973302438)) (node (lf 12987084341976450695200) (lf 891794094777729044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227943)) (node (node (lf 9731956875) (lf 9298239962830412316700) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648923) (lf 122606687174694) (lf 103916399648923) (lf 103916399648923)) (node (lf 1974445) (lf 1098981670956531748) (lf 1974445) (lf 1974445)) (lf 3539297)) (node (node (lf 6107389979) (lf 8043735273822407524396) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 115455097012306) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712130743) (lf 103361072939068) (lf 16712130743) (lf 16712130743)) (lf 13087719478)) (node (node (lf 10773096719422698307588) (lf 8855301948771138011194) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 134704738771093) (lf 118756383457288) (lf 134704738771093) (lf 134704738771093)) (lf 2105595) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 7084306414808068325404) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 108858027065356) (lf 1466419) (lf 1466419)) (node (lf 1990891) (lf 846758098370002964) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 5570256915) (lf 117659019165736) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860061) (lf 122607492726834) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211049) (lf 115455700910116) (lf 7584211049) (lf 7584211049)) (lf 3424633)) (node (node (lf 51131384569877) (lf 105565330604086) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175256455500754599946) (lf 74769206706184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775554777) (lf 14496268356) (lf 136905775554777) (lf 136905775554777)) (lf 981891933365026870)) (node (node (lf 57727112241189) (lf 9298239982621621616704) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211661586583) (lf 115454224138252) (lf 118211661586583) (lf 118211661586583)) (lf 8658034801) (lf 1116971880478933008))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 846758100181942292) (lf 135801968418983) (lf 135801968418983)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 10182981046450943836164) (lf 981877084186689576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1135012671898730668) (lf 122608834625604) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16846315699) (lf 891806191687614506) (lf 16846315699) (lf 16846315699)) (lf 13087408144)) (node (node (lf 86441664369572614215221262) (lf 131954281152576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026216531) (lf 891787497707962376) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 14496366684) (lf 8255135803) (lf 8255135803)) (lf 131954482479200)) (node (node (lf 101166412513416) (lf 9298276022413756923988) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133398278219) (lf 101161244229644) (lf 51133398278219) (lf 51133398278219)) (lf 3252619) (lf 927833887449874456))) (node (node (node (lf 5033271307) (lf 8855301932278463594524) (lf 5033271307) (lf 5033271307)) (node (lf 66524279021593) (lf 122608163455012) (lf 66524279021593) (lf 66524279021593)) (node (lf 7181262891) (lf 891810587452260388) (lf 7181262891) (lf 7181262891)) (lf 3408215)) (node (node (lf 12282159251) (lf 138550008840236) (lf 12282159251) (lf 12282159251)) (node (lf 106115490054304) (lf 122610043633734) (lf 106115490054304) (lf 106115490054304)) (node (lf 136905641205973) (lf 972892980581646392) (lf 136905641205973) (lf 136905641205973)) (lf 954870333855924252)) (node (node (lf 6509830173) (lf 16107044960) (lf 6509830173) (lf 6509830173)) (node (lf 8929206032956583854226) (lf 7748479262460251439112) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025499227422780) (lf 7084306408210998558736)) (node (node (lf 4094009387) (lf 122604673400840) (lf 4094009387) (lf 4094009387)) (node (lf 53332555767837) (lf 118760543928332) (lf 53332555767837) (lf 53332555767837)) (lf 3473689) (lf 1116987273641295896)))) (node (node (node (node (lf 1204363) (lf 1080969471201902616) (lf 1204363) (lf 1204363)) (node (lf 4362444841) (lf 1099000913752653832) (lf 4362444841) (lf 4362444841)) (node (lf 876647) (lf 9002758786880050085908) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 1171591) (lf 7084324435803647606824) (lf 1171591) (lf 1171591)) (node (lf 138001260109995) (lf 122606687420454) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072749) (lf 6174572580) (lf 2072749) (lf 2072749)) (lf 3211625)) (node (node (lf 14698127515) (lf 9298113870836938735660) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 1099000918718709842) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781943) (lf 118759873019964) (lf 16577781943) (lf 16577781943)) (lf 14228676692)) (node (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 134154714497172) (lf 81366276538380) (lf 134154714497172) (lf 134154714497172)) (lf 2056439) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 8855193845887406506012) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322978) (lf 14496292876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1597603) (lf 846758099980615700) (lf 1597603) (lf 1597603)) (lf 3408193)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 1004411580903374904) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990771) (lf 134154915053604) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 103914386186389) (lf 136351656640566) (lf 103914386186389) (lf 103914386186389)) (node (lf 1695823) (lf 118756382703624) (lf 1695823) (lf 1695823)) (node (lf 141303956283577) (lf 134148203970628) (lf 141303956283577) (lf 141303956283577)) (lf 1116999922857476160)) (node (node (lf 57728185999399) (lf 963883576398102606) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191327264458147414166) (lf 134148203511820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8657969217) (lf 774704900767711256))) (node (node (node (lf 2751602697) (lf 119857237147676) (lf 2751602697) (lf 2751602697)) (node (lf 1107986675685179542) (lf 1004411578487455764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577781927) (lf 81370840530964) (lf 16577781927) (lf 16577781927)) (lf 3260747)) (node (node (lf 954848892909928580) (lf 9150666016837537234984) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1135012671898615964) (lf 122609640030276) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 68727597867123) (lf 972880885953560632) (lf 68727597867123) (lf 68727597867123)) (lf 963877532305375248)) (node (node (lf 1826977) (lf 136353267253326) (lf 1826977) (lf 1826977)) (node (lf 102158438002440724053245970) (lf 765686708007419912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980598971) (lf 1135043458626453624)) (node (node (lf 12349415560) (lf 1080983764853325914) (lf 12349415560) (lf 12349415560)) (node (lf 138003407855771) (lf 891816085010481164) (lf 138003407855771) (lf 138003407855771)) (lf 3326211) (lf 1080956277062172696))) (node (node (node (lf 11476885643) (lf 954848889352650780) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297257) (lf 6375948324) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925291) (lf 891813885987192868) (lf 1925291) (lf 1925291)) (lf 3440987)) (node (node (lf 14429905047) (lf 7896026213243641315372) (lf 14429905047) (lf 14429905047)) (node (lf 140750441873568) (lf 1099000917913403462) (lf 140750441873568) (lf 140750441873568)) (node (lf 1135043461982863572) (lf 1098997068683182136) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878296496611885096)) (node (node (lf 6509830161) (lf 138554572243056) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 74771757301768) (lf 64327672045651) (lf 64327672045651)) (lf 17249050869) (lf 6715389541134645952528)) (node (node (lf 33538124898317) (lf 1004393985495842824) (lf 33538124898317) (lf 33538124898317)) (node (lf 12839366271999406669852) (lf 6979928076) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3359007) (lf 12885426200))))) (node (node (node (node (node (lf 155659) (lf 16107044888) (lf 155659) (lf 155659)) (node (lf 12684992683) (lf 1004406080123928584) (lf 12684992683) (lf 12684992683)) (node (lf 778327) (lf 14496366604) (lf 778327) (lf 778327)) (lf 3195173)) (node (node (lf 9887652997286160605194) (lf 8855419025868775440412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1116998273120780456) (lf 14966030372) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072811) (lf 103358656905252) (lf 2072811) (lf 2072811)) (lf 3318163)) (node (node (lf 10330428896601853558792) (lf 7896071249239915102252) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 6376095818) (lf 1630403) (lf 1630403)) (node (lf 8121147495) (lf 118759872823356) (lf 8121147495) (lf 8121147495)) (lf 13087637548)) (node (node (lf 303139) (lf 9150449851752004452406) (lf 303139) (lf 303139)) (node (lf 64327672045637) (lf 972886380290555912) (lf 64327672045637) (lf 64327672045637)) (lf 1056863) (lf 774698307187736592))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 7583670289) (lf 122606686879756) (lf 7583670289) (lf 7583670289)) (node (lf 1990885) (lf 7305739396888977145876) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 9731956873) (lf 8855211866882985787432) (lf 9731956873) (lf 9731956873)) (node (lf 1126003273486385306) (lf 1099000916034355242) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1974511) (lf 108857825738788) (lf 1974511) (lf 1974511)) (lf 3457393)) (node (node (lf 14698373275) (lf 1080958476085887020) (lf 14698373275) (lf 14698373275)) (node (lf 7047012421) (lf 134155385634932) (lf 7047012421) (lf 7047012421)) (node (lf 70926621122665) (lf 108857825738820) (lf 70926621122665) (lf 70926621122665)) (lf 16643981347)) (node (node (lf 11342766215) (lf 981890278326222912) (lf 11342766215) (lf 11342766215)) (node (lf 12618104422856248573974) (lf 1098959680723648524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1958111) (lf 864770299735310352))) (node (node (node (lf 11208302727) (lf 7084324429206577840156) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 14966128652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 81370840334356) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 14161240211) (lf 8043645199630836695080) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 103360468910140) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577896691) (lf 828753597881057318) (lf 16577896691) (lf 16577896691)) (lf 3539325)) (node (node (lf 103364630364308) (lf 131953878499386) (lf 103364630364308) (lf 103364630364308)) (node (lf 1071978770998018190) (lf 6936642379230459625480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1121531563521802424) (lf 1098987168515031110) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116554675683363)) (node (node (lf 57728185999397) (lf 981901273442500692) (lf 57728185999397) (lf 57728185999397)) (node (lf 136354006221012) (lf 846774590507466764) (lf 136354006221012) (lf 136354006221012)) (lf 17249018097) (lf 981870486713761816))) (node (node (node (lf 79174032212100) (lf 819740900531290140) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524816023607) (lf 81370236551188) (lf 66524816023607) (lf 66524816023607)) (node (lf 8121098345) (lf 91264431472676) (lf 8121098345) (lf 8121098345)) (lf 3490127)) (node (node (lf 1237015) (lf 113261241024556) (lf 1237015) (lf 1237015)) (node (lf 4362575929) (lf 6980100164) (lf 4362575929) (lf 4362575929)) (node (lf 13724936101522781798484) (lf 118759604387896) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107214597963800)) (node (node (lf 1826967) (lf 138552693194836) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 828737102790721544) (lf 133605361361107) (lf 133605361361107)) (lf 9298289549712696230074) (lf 85771570872336)) (node (node (lf 11611234443) (lf 1117024657037197408) (lf 11611234443) (lf 11611234443)) (node (lf 53332555817045) (lf 103361072824332) (lf 53332555817045) (lf 53332555817045)) (lf 3457297) (lf 864785690750451736)))) (node (node (node (node (lf 1204357) (lf 1080963973643681816) (lf 1204357) (lf 1204357)) (node (lf 16040419471) (lf 74773166637064) (lf 16040419471) (lf 16040419471)) (node (lf 1827023) (lf 828743699055018004) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 5301739535) (lf 1116978477548699676) (lf 5301739535) (lf 5301739535)) (node (lf 94902964506261946789871642) (lf 1004400584578973734) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1974501) (lf 118759872757796) (lf 1974501) (lf 1974501)) (lf 3473761)) (node (node (lf 1946378259) (lf 9150449846254446313516) (lf 1946378259) (lf 1946378259)) (node (lf 5839118407) (lf 134155384815690) (lf 5839118407) (lf 5839118407)) (node (lf 16712130803) (lf 891816086486958140) (lf 16712130803) (lf 16712130803)) (lf 954870334929666092)) (node (node (lf 1368227) (lf 1135007169977778230) (lf 1368227) (lf 1368227)) (node (lf 134704738771155) (lf 74773770616840) (lf 134704738771155) (lf 134704738771155)) (lf 974959) (lf 100065222246416))) (node (node (node (lf 2483134469) (lf 1117024657037197336) (lf 2483134469) (lf 2483134469)) (node (lf 7583834129) (lf 103360468844556) (lf 7583834129) (lf 7583834129)) (node (lf 1990887) (lf 828743701471100948) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 3422724115) (lf 102265856147496) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 1004418177570586674) (lf 35738222026781) (lf 35738222026781)) (node (lf 1958119) (lf 6979928100) (lf 1958119) (lf 1958119)) (lf 3277173)) (node (node (lf 51129237069837) (lf 9298239971626505338924) (lf 51129237069837) (lf 51129237069837)) (node (lf 180326886850568) (lf 134148204068959) (lf 180326886850568) (lf 180326886850568)) (node (lf 13872496543863466164280) (lf 118761349333060) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 16913031292)) (node (node (lf 8486322021408760414342) (lf 1116998268757999680) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 135804250415303) (lf 103358119837708) (lf 135804250415303) (lf 135804250415303)) (lf 8658067569) (lf 963849491537641488))) (node (node (node (lf 11208417415) (lf 8855211860285916020764) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 122605478903828) (lf 101717107859607) (lf 101717107859607)) (node (lf 2007269) (lf 1098959680724090900) (lf 2007269) (lf 2007269)) (lf 3293509)) (node (node (lf 46730922074131) (lf 9298023796645367906344) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472861) (lf 1004418178241675324) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577880275) (lf 846770194608521258) (lf 16577880275) (lf 16577880275)) (lf 3473791)) (node (node (lf 221207) (lf 116561118134336) (lf 221207) (lf 221207)) (node (lf 16107815056) (lf 828737101985251336) (lf 16107815056) (lf 16107815056)) (node (lf 8389615723) (lf 118761349513298) (lf 8389615723) (lf 8389615723)) (lf 1080981571400237142)) (node (node (lf 7046766601) (lf 1117009263874277460) (lf 7046766601) (lf 7046766601)) (node (lf 16644776150) (lf 101159633616908) (lf 16644776150) (lf 16644776150)) (lf 3162371) (lf 11274616856))) (node (node (node (lf 92368641532036) (lf 9150422815860589019164) (lf 92368641532036) (lf 92368641532036)) (node (lf 35737953443865) (lf 122606686879780) (lf 35737953443865) (lf 35737953443865)) (node (lf 108807751488355205487820840) (lf 846770192460890148) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293523)) (node (node (lf 5838675991) (lf 11543511084) (lf 5838675991) (lf 5838675991)) (node (lf 141300197728441) (lf 108858027098182) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104664576213) (lf 972886383511781432) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344088)) (node (node (lf 2214830105) (lf 131956025983066) (lf 2214830105) (lf 2214830105)) (node (lf 8929206034056162730178) (lf 846751501300236296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 14020102025499227619420) (lf 9150287701274697891856)) (node (node (lf 8633913990596238000266) (lf 14965792804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398294557) (lf 6174572556) (lf 51133398294557) (lf 51133398294557)) (lf 3326229) (lf 981879282806915096)))) (node (node (node (node (lf 1204359) (lf 927847081589604376) (lf 1204359) (lf 1204359)) (node (lf 15973302414) (lf 74773166784520) (lf 15973302414) (lf 15973302414)) (node (lf 12987084341976450695200) (lf 945837291111481364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260711)) (node (node (lf 9731956871) (lf 9298275991627431346204) (lf 9731956871) (lf 9731956871)) (node (lf 103916399583387) (lf 1004418176765280294) (lf 103916399583387) (lf 103916399583387)) (node (lf 2072805) (lf 108856349327396) (lf 2072805) (lf 2072805)) (lf 3162467)) (node (node (lf 10537361555) (lf 954857685445673004) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 122609640112210) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880279) (lf 972892980850081852) (lf 16577880279) (lf 16577880279)) (lf 13087752250)) (node (node (lf 88255274378863047984037892) (lf 9150449853951027707962) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134154915848402) (lf 1098997065461956616) (lf 134154915848402) (lf 134154915848402)) (lf 2105591) (lf 9664462864))) (node (node (node (lf 4630814725) (lf 7822176177757792567324) (lf 4630814725) (lf 4630814725)) (node (lf 11289920813158002606098) (lf 122608834625548) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925315) (lf 7305757411287486660628) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 5570453523) (lf 11275075624) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 1099000916571226162) (lf 35738221912093) (lf 35738221912093)) (node (lf 1657395039200723048) (lf 1098993765584617508) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3449251)) (node (node (lf 51131384569869) (lf 116560447045686) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328513094792527882) (lf 846751500762972168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905775554745) (lf 14496366660) (lf 136905775554745) (lf 136905775554745)) (lf 1080971125167358006)) (node (node (lf 3825541159) (lf 9298276011418640646208) (lf 3825541159) (lf 3825541159)) (node (lf 135804116164759) (lf 14495809548) (lf 135804116164759) (lf 135804116164759)) (lf 8658034785) (lf 9150666003643397701648))) (node (node (node (lf 1677795335) (lf 102265050841116) (lf 1677795335) (lf 1677795335)) (node (lf 828762948696850582) (lf 1004406080929234964) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040911047) (lf 118757188665364) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 117108525670547) (lf 1080956277062631464) (lf 117108525670547) (lf 117108525670547)) (node (lf 1135012671898730652) (lf 6375948356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16309182643) (lf 846774593460338738) (lf 16309182643) (lf 16309182643)) (lf 878301992559493136)) (node (node (lf 1319067) (lf 136352327729216) (lf 1319067) (lf 1319067)) (node (lf 50033618214931) (lf 118756382900232) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599027) (lf 134154915053660) (lf 16980599027) (lf 16980599027)) (lf 136352529055840)) (node (node (lf 12349415590) (lf 981902372954128470) (lf 12349415590) (lf 12349415590)) (node (lf 67626206978131) (lf 101162049536012) (lf 67626206978131) (lf 67626206978131)) (lf 3260675) (lf 963862685005709336))) (node (node (node (lf 2885804043) (lf 9150449837458353291292) (lf 2885804043) (lf 2885804043)) (node (lf 11511308769138242289688) (lf 6375899172) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 13355992209000575352874) (lf 97863514603556) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3424599)) (node (node (lf 14429642899) (lf 7084369473998944649260) (lf 14429642899) (lf 14429642899)) (node (lf 140750441906360) (lf 108858027245638) (lf 140750441906360) (lf 140750441906360)) (node (lf 139104664461525) (lf 9002956965054864048184) (lf 139104664461525) (lf 139104664461525)) (lf 107212853477404)) (node (node (lf 2214797329) (lf 16643981408) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 972880882732335112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025498824769596) (lf 756683908678221840)) (node (node (lf 3020251149) (lf 1004384089891045384) (lf 3020251149) (lf 3020251149)) (node (lf 68725987057693) (lf 108857825738764) (lf 68725987057693) (lf 68725987057693)) (lf 3490073) (lf 1135001672419213336)))) (node (node (node (node (lf 1597579) (lf 1116998268757737496) (lf 1597579) (lf 1597579)) (node (lf 3020234769) (lf 81370235961356) (lf 3020234769) (lf 3020234769)) (node (lf 942187) (lf 6789167512429386874900) (lf 942187) (lf 942187)) (lf 3309867)) (node (node (lf 1695887) (lf 7822194198753371848744) (lf 1695887) (lf 1695887)) (node (lf 138001260044443) (lf 1099000915765919782) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135039063198040236) (lf 6979878948) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3506539)) (node (node (lf 12550627475) (lf 963864884700430380) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 14496292956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577650871) (lf 118759873118268) (lf 16577650871) (lf 16577650871)) (lf 14362894422)) (node (node (lf 10847144912192706764834) (lf 9298276008120105762874) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 134154915848340) (lf 828743699054886924) (lf 134154915848340) (lf 134154915848340)) (lf 2056431) (lf 7084369458605781860368))) (node (node (node (lf 2617368583) (lf 9150341751067296202780) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 14967046156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929278100447367282850) (lf 846758100785922068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 14161191059) (lf 7084369471799921393704) (lf 14161191059) (lf 14161191059)) (node (lf 106115557187757) (lf 101161445703736) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852679251) (lf 6980075556) (lf 7852679251) (lf 7852679251)) (lf 3375485)) (node (node (lf 103914654638229) (lf 138550679928886) (lf 103914654638229) (lf 103914654638229)) (node (lf 12322920488879339945998) (lf 74772964802568) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641107641) (lf 134148204068932) (lf 136905641107641) (lf 136905641107641)) (lf 954876383787122766)) (node (node (lf 57727112241161) (lf 981897974907617358) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061571222) (lf 91266444738572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8657838145) (lf 10469212184))) (node (node (node (lf 2751668233) (lf 10469769244) (lf 2751668233) (lf 2751668233)) (node (lf 1107986125593821334) (lf 81370236403732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15503777959) (lf 1098959680724238356) (lf 15503777959) (lf 15503777959)) (lf 3293515)) (node (node (lf 116558702747794) (lf 9298239969427482083368) (lf 116558702747794) (lf 116558702747794)) (node (lf 532543) (lf 14496292932) (lf 532543) (lf 532543)) (node (lf 68727597867109) (lf 846777891189915704) (lf 68727597867109) (lf 68727597867109)) (lf 107213658325016)) (node (node (lf 1269911) (lf 117661971955796) (lf 1269911) (lf 1269911)) (node (lf 102158438020455122562727954) (lf 7305676339897124077576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315739) (lf 756683904919994384)) (node (node (lf 1400875) (lf 1117012562409160794) (lf 1400875) (lf 1400875)) (node (lf 137453853434066) (lf 103359059558412) (lf 137453853434066) (lf 137453853434066)) (lf 3178765) (lf 1116985074618007576))) (node (node (node (lf 93468824289419) (lf 8855392004271011168284) (lf 93468824289419) (lf 93468824289419)) (node (lf 136902151184553) (lf 14965882916) (lf 136902151184553) (lf 136902151184553)) (node (lf 16040943787) (lf 118759604289572) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 963870385950048390) (lf 9150404810258172526636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 115455096930378) (lf 565315) (lf 565315)) (node (lf 1117027414004498644) (lf 101162049830968) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13087604776)) (node (node (lf 6510092321) (lf 138555109113976) (lf 6510092321) (lf 6510092321)) (node (lf 51132995624981) (lf 118756383162376) (lf 51132995624981) (lf 51132995624981)) (lf 17249050813) (lf 7084324422609508073488)) (node (node (lf 4094009381) (lf 765686709819359240) (lf 4094009381) (lf 4094009381)) (node (lf 12839492372788973043740) (lf 118761349333004) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3440927) (lf 13825064984))))))
set_option maxRecDepth 524288 in
private def p20880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8635486a68caf1aa432b46778d6e19da32ac6b70ca91a7e36186c08cf71b0c33d46378d8618da34bc6cb0d2d177636585dc8cf31b2c33c46638d96198a31ac6cb0c6918b6365862c8d371a8435746858d421a12341c6b10d05196e358865a8c4b1ac431245e18d621782301c6bb0c05173e35d85ce8cd31aec33445938d9e164a34cc6cd0b251a5e364859288ef1a7c23b44218d321082301c6970841180634d842082ab18040aa45ff8c0605522fec5ff02a917762fe81548013177400445d78bae00222e7c5cf00110a3e170828e85230b8414843d9880a0f621d2c40707490e8e20383a2874f101c1d3434188120d0219ac30306690ce6181833886670c0c199435f860a0d7a6f9c4030829104620184108827100c2094d3d82fe34f26eac18f1ba937761848ddc9be305f420b4dbb88ea36ea6d4c4d71b51364617f8d909b47102c6d14347881e0d1a1efc40b07bd35b60c98d6c835f063c0d741ef832207ba11dc193047508fe0c9823e86ef0c241bb437186120dc2191c30706450f0e20683c2878310341e043bf881a0efa11ec193047909060c98240864b0c1c1924321860e0c8218ec30706390c7e183831e86eb0c241ba43bb881a0eea1dec40d07790f8e20583e287c3102c1f043e588160f926f1c3071bc50dbe184836e9b67060c6d94d8b881a362a6f7c6ad09c937b60828deb8d1a17ce35b85f29bd306bc22c82169bcf05a42d44de5885e13ea30dc6b70c3518be35b862e891b079415044838906123421f42118b5208440b54de380a6117c1924de1813a026c0124d3d880616fc20a47a9843e08843d44d319a620e141c08c429a6331441c68d2e8ceb0e1469843538b6e101c69e83530cf219ec36586c30d1219d420a814b0749377e2db83f5117e05d46a9c695027217ee32285fa9a7b04542aa835307b110662018418969334dc62c83891aa92cfe34686b58d6e1ad245fc40302ea0fd420a47d1967e22fc3e982670fa122fe139826d117d2cfe13a826b04e22032599cd3d167e04d409b8b32967f2d240988b3e9a7b2d1c59b813316f1204662f8d3d0706354a3efc8110fbd233608c814091832f845d0838317b5188631d8620902320441378265118120464668269130d1f7e40887df04c6207a6eec0bf06e90196009801b00c9376e6e98dd49bb332c41bd8c9a9baf10341e54dd5808e06ba1b7c40b081a0dba6e9c45d08b216a26e8c1e5054508de0c6823686e70c2405f83729a330e0c68c4dcf8aba0a9217cc5c505f1373618483729b9700e403540f984ba03e40354dc98aba0a9a6e3c11b028937160c182f49b8708546e0c4af095610fa0f1c18b00e6078a692cdc11a6e0cac6924dc1865a0ca46a24dbf9b7e370449a827312793706132826d12ad36fe40487f904ce1ff26dec4c9099a0aa26ddc18b00f2078a6dcc4fd09960e62327c6870c9d17b634385ec9733113c2c084fa97230bfc0998d911b2a19442f7c63b0bdd2e065c88b9907022e026dbc42d085e159a6dac425084e159a6b9c45f1ae536ce1678db18b8a0bea2d9c5b305d5105e20185bb082d36be0c282fa9b5b155c2e085a89b570c1c207840d0649078603c81e08c4f1aec3134da981920dda123c2e3048d369e183804d013e0c922fcc40d1aee009408b816a8ab31b0c2fc45578ab2155c21f4d73831e35ca6d2c5c904f60bf26d1c55f06ce0f8a6d0c6410d231a4c3484d9f881615942d44d9d8132366e0c280aa8293131c21f851109fd051e0a38157029136561c680af01a93316223819880d333ec03485d116d5152e2ae85a88a8f152c2cb85468ce719cc36585f08ba30cb4673406999ce01a42e84611838a07cc0cb45d18ba2339a2edc1c518fd174663f803705fe061c2278cfd0882174401c8c2d0bb636422e8cc7f006e061c2e8844f19fa11042158429004a18442edc64f0bb618346ca461185fe36441858c2d070202fc67a45d18ba231fc0178bd28ba3011c66285d10c2136661938ce69b2f0a5c0b546118312110463f81b50331174663f803b009233bc30285d10c22011c662818908a206d40d04d95838a06622ecc5d90d5e139a2eac51f01fa096a034cd971b2a2f4c63f820117a6192c2ea85e1088201c403480849b2f00dc63f4d959b2a113c67e4d9585fe1104185838719f1196632c86bb0c8d01a632785db0c1a31fc0508015001a065c0d8806901462daa6c9c015001a019a6c8c449006a0e341854d8f870a02c406a4d8d8896066a6c5c51f01fa0efa6c4c0d50bd7182c35085ea9b0f03bc28481091b0b14c46c1c5f70d261ae26c0c15b02b208642d1825c81cb129c10c40df85c603b428582490a6218b436586b280df039400780de80db01bc005806c9acf036c05dc0bb017205aa35ec40f09620d1a34ec1931acd19b635d86588ca71744329461d8d76187232fc5d90cd9174e2e9869c8c57176431546298cb61ac433546138c261af4314461f8c3e176c32f4d7f8d7618426bec0bf0722038a6bdc68f0bcf1aa42f34d798302050a6bbc0f701f600926bac0f901ea00926b9c053035d35c61608d6f83060bea6b6c0bd047d35ae03080630049140e0f3821689fb140c21384fc9ad3339c1bd8cf49acf02f4266823e9acb05640af81449ac7056c0b08144970f0c9c1968b869ac309341414197830e065a6afc59502360a926aec17f05d5) (ReplayFast.packedGroup 6 0x334087818105f6165c1a5895d094637d41a0896b061a051c6b283c107860e441e8458b821e25dc2dd872d0e52162c4ab822b044a22ec479815108321a54321835d057612744bf458b821e25dc2dd80cd0f3625fc1fb86c90d1a18bc345869f127a23cc2c58688927b03340c282fb0b321e6c4bf82f504420af445d85750132162449e82188b1718d4066879b12fe061417d85990b2a162c04c8463042e25240ef8657856a195a2c5c10d0226162a6d8c0ed02111e6e0c28db08acb1064147cdeb0215043e3cd810f019a15946f7828f12ad15964bb879b021e03344bd822f0b7608b44ab88bb0aca37126fec5170b5137c62b082a509a313442d44def830635762e582fa92e3060c6e3493d84c206740d2893d101203b412447a98b320862366c11b0f5117d606683e90d9a05122f3c5cf0c0a066a097c2b51c0d043e431810f0f36179c45d821f025d179e4bd879b10c6043c11688ba88c707942ca8599054e0584363410f92ee1e6c0878957045e25ec147c223025f1254479410f880605c40668809021e25fc2e282f704c209e449e82e301da0a3c4bd834912ba016c04781090be217d42f985dd0bce1a34052812f08250a3e49e80ed0b761532087c28f1012056c0ab8171019a0fdc2d88df30d1a17cc087897b0b960bdc02d826104f2118c084410f819a043c15e82b512e223ca087c0cd044e23cc087897192921ea60f2872b8d8e1c9e2cf82a6821f0fdc2a9810e8d5b044432bc55305210a3e06682fb05ea16ac2b240cd851e0d3406646338d3e18f2315c6570d1d03363cd8977019a255c11188f3092a0a3a2acc1a504ba059407240cd851e03346ae82cf0b96060c17e897f04c209e440485b10ab117de33b83a68b170f944b8428f92f6033414782cf12ae0b4411288f2851f25fc4bb897b051e162c4ab817f0b76092c4ab8d5d05561cb439485b3044a0544479458b8b76033416089490aa6060415580991b3a0154404817b08321a3434585f30d3e15d41f48971081604740b5814301ce032c08145778d8a1a44208428f92f61e6c147822f12ad0a3e06682cb051d1596404826104f2156649e80ed0a9b05f402d8421883237ac084410f8b761ea46f840cd92ee03344bd834d084103366ae810f11e608944ab80cd0842061417e8279127a098440485bb0a9a218a2a7c213043212ac0f7454d81da05d420c868d0be60424249c0551b39033608788f3019a1714112895688c703b449e44218f360334210849112f51086087828f844e23ca087c0cd0926043c4bb4151813209846df8151034a018c0ea427785d617dc084415184c236fc0d282130432079c2d18d7504b9043e0878863019a0b34163894912f6255c2de811102e63574155809908321a2434a86350c8605441ae424b8c821a4420c415184c236fc0d282130432077c2d1828f046a0962087c97b019a0b344ab822f0f3503364bf886312ee37bc47982dd05b603344bd8809021e381209cc56507c5043e1fb85b1010205d41558df30d161a3c2ac85e70276054402d80a4819b0aac1fb82270f36061414585b102ea37cc346868b0d1e17cc31785590d3e1a842ba85770b12162c2a785510a9a12dc4b8840b024e02640b580e708860b940ba872b0e4e118c30184210c661ab431584e5019a08642cc82fd04c220240688104819b35740d882ab033a069449e824b049208e413b80cd021e04e26f7cdfd12f6218c4bf897707ee05d46f782d712ae16c46ae82ab1be61a5432185b3094e07946fb82149c130c3c28680f3074d381e2a983f70b621ea26fec86312fe25dc1fb81751bde0b5c1558957045e1e6c2d88d5d1be61a5432185b303ca02641098df7834a36fa6f7c3f70b6237f26f4c0990d8f079410b45fb8bf61b1a6aecd5d117637a46fb879a9abb35744ab8def117608a4702c34d0f35380e073816a9bff1ea46f94d5d92ee25fc2d888bb1bfe1e6c0be821f11e60b2c43183f71ab937fe1a68dee87b7044c1f8855107b537be45d897b1bde25ec45d8dff12fd3806093856507c937fe2d78221045623cc4ab82cb10c625dc1fb8dfd82ea35766ae8df29bf7026410b4df79bee22ea6fcc0991b2937de1a68def12f537d6251830f068137a6114821f1bd137be11582211bd3255c16688f28bef17dc3204ddb861e0cba6cac4a7042d363625882169abb1a2c34f82ab057e2524662c5530ae92e4632f864c8fbf19a46f747d181b2050a3d4c5750d9f1a7c34546018c421802366c11d12e11b2e021804502d51b262d886c387ee37ca360c4a704291aee31c86948d6f032426b824081c7002c00b80e28d63063c6f443538a120d4a357c18f1bb510562db841481bf09b406f46a9843a1ea2353c7d10fbd16ce16f85b28d2700d45c841e188ea0782343c0331b19199e0c38cc48c8b00d46ca4611888e18420cac18703290cee181833a84930b8c12441a38312068a0cfc189033d06860c481a0866f0c0c19b424b85c6092a0ccc1870331066e0c3819a8473063411c435d85be3572175c2df05d50c2e17f830a862f0c141ae430186020c5a1acc30506b10d86182836086b70c141ad43db880a0f6a19fc409067d17fe32285fe8c87191432146398c8a18e2318c6450c61055634981548c771a4c33345f78d2617da004c63b0011183e31d860e8bcb18ec2f245e38d0e178a337c6870cdd)) (q (ReplayFast.packedGroup 6 0x19442f786470c4e0bfc08a89f3081a102c2f88b19061236a455a818d09822ca45918e7d14d6191405784e502de04b411b85fd07ee139a2fec40d0802102c20789d7137e03cc71680910cee17f273ec3911d5917c62f88b28958703bc0bd85b11bda37ca2f8cb3108920c2c3238669097e0d7c05880b5000e04541ac80ef0c9a1a6c32885e513e6166c20085a50816103c73e89c713722c8c0bd8dd70a461514271826107ee041456185f09cfb2cc41a8839708920c2c25f864d0d3638fe2068a37946e1392561c5dd148e023c0414093871a0e040498a6a93a310342078ea091070804544482d8816220c4e583eb13a120262668240900710341e440939d5a2c62048c0910126173a3f7c6b50a610456594811510591ef620685231d691496206840b1d490456523849d022a2a2459485250f7a0fac10087f08f7b102c10087ee8a4b08043de4291806e39f208aca891012291c16882cf05920aac29282610816201440187fb0ffa1f8c08a85550b7e05fc0fd829105d520262d0859b1d6e160a2c9c3951645149675b85a10b3638fc2c185a50a8a2cc45618b2913e6202429288050b6e1004205840f10061ffc1f587bf059212443fd88070aaa128c2c94e3f965220b62058e3e8f8f1f1c416882507ee20a2416c3eb07e220b275bcb29081a102c402880307d20f9c405880109e63ad61e78b229d6712441a749a385fa268a758c40d07922c8a4fac9f5148d3abe023806a9d5b10342058ea89d57132c1b74ea9817e0dc2753c651026a17bc06a4ea5861236a2751c40d146f148c1e74a27946e378c5134ea180920c7a4fac40d081e0c9c51b832d063e01244fa4e1d91060fa443d481385760ad440944c38986154c11c47c9831e075a20ac40307e6138420a8b3f0a591f1e3e38e1d0f913a7e2e385488a97170c2a54e9d883e0d7a74dc20503353a662ad83de9d2f01d40424e9587a23a4c2e385a89d270f4428983c89d23114c01e81a09cc7072425f80b71cc6398270fc51f1c3d1896017802b1671185631286149d1f2e441854e8d8c1a193c745c037089a0c2a744c44b0982066411b86270c093a1605b8e849d0f113403bc03700ed3a16262835e9d07113c28040779ca6066a01fc18900ee00fc0044e7b806e39ea740cb91062d39fe3278d909cfb394c0cb4e7b9ca6066273cc3830615394e729860c9cef01d41ea83389ceb0e3c2a44e7381460212738c04712b936ee2658dcc8c0311d43008dba9cdf09b413988f69b07360c0824e399c7222b2736c529011939ae1ca85489cd310d427d4e67899602fc1c98dcc9ccb01cc0424e638cde0c5a730c02b0ccd0cde23a83369cbf112c0cc466f8cde18322f5c033020217aa72ec52307a1394603a8e509cb70ea472cc0490645395e03c84750671395603a80889ca7193c1854e518c1a178c0444e4f899613e20cac1950bc20212726c90f04ca23fa4a5c2af1295182600e80e08bc317843044e4b8262392642c8857056221922f5c0d30bd6199a723c03301a617ac0cc4e4587520dca721c4c5016e0c5a720c0bf01c138fe402880307d2202a71ec69b0c1538ee2658ddc9c7338e413182690ff938e63e78265116138d621783211c6938de0c8818f042938d61b683c289a313542684503804a37842814e33842e08640f481a9087d37260c081448273049c09c45738b6215ca04bc17b00b6159204ac095012e0092163c2c71b9138c616582fa9c5f0614715c27f1c5538b607785090749164e25b86a10b25234e1fb88d29c57172417e4b4f969e073c0e18c82969f2db40e28b4e9c531a3434786b50d4214c42c784b68c63106471286310d29389e1f883ef13a1388e4f4882d1c46263a708c26d1c21389613680ed0a160922711c46701bd2e9609a813717493886425892507d6214a425c3e907ee212a70fc0fd078538761f487ca9c3715444664e1982f6042270bc5090a5938561878d449c2703b407788fc9c2303b47034117822e0502063c0c7018605aa707c0ef1c0d38361b183ba9b8f05146e3811903dd382e006801500d5381e2db842182f61082702c11b02d537fe08e83e49bd7016c6d846658b7615441f485748c7b03cc3324637827e02ea148c2910c6e18f26c6c11b1b9d359604e81ab043125fe1b183be92f7113c27d48bb896222ea4bbc48103dd25ae2a8857492bb00e4033495787e605ec2b946cf81fa0f022b9cdf30d9e15ca4a4c377073923ce27d839c919b16c46ff48bf86120f8245dc09f0431199628682468bf7005c06d45f78bee199209dc5fb0275218e0d282150426168c0b2825c8e5b117c029832282a30afc0a8472b83ca1ca604f8d8c8cf702142f286508caf12c41a745f980721b2c01245f588b60c8a147c17501a20a3c45f44ff884a10d427f458b8cee1a32231c67b0d15054623181e505f6055c0ad872a821f167c363408d821e0d340464111822e04646b5410b8222195a066c11702320092046c977011a05ec404408d821e25ec4bb85bb019a1cb4394858b10c6060404689570456089445d88f3013202ac02a806100c620240a884190d1a17cc084810b01de032c4b588cd0bf10236087858b10c606044bb85bb1b6625fc2fa8df30d121a3c33186a1011924f60e98218811b0334087818105f616646e2834b12ba128c4bb85bb127a0234055821903a622ec23584b6927b) (q (ReplayFast.packedGroup 6 0xbfe0e98dd483c714fc1ca8dd6831b27d45194189800a2882078c32715c102d644a89e307d627a2048c02f088e08040c6408388fa07ba01dca6f1bc629ea002c03f000a296c01d8a5d13a20cb44fb403b864e296a004cb270a522b02002c091001200fc0f18e7d00760bfc2228031000a020c5808b0f06f612fc1858647016a180c0c38a7e816b1034207845308a22a546f18af0810700fc22280b5065a020a05ac03106f639dc32c830a810700fc73e8082800b024400481e3007600fc73e8005065a020e50989d1064e2bca002c0910012078c01d803f000a17c400480050122078c01d803f13a20c9c5784005812200240f1803b006200fc222837b0616191c3348d7f083e10742cd840d02ba058c2d2847507aa164c1af8005015a020c5538ab7151a0cb450e8039079e15141aa80db153e05140da81a30526090c11d4083883e002404881e300760dec018803f088a0c2c323866907aa0d7c05680750b2611d4326869b0ca21794238808301e23a8c271856d065a280c5038a01016a0a4c103800d03dd03c603a8039016b036c09582010111020e20f80090122078c01d837b006200fc222830b0c8e19a41ea835f016a0d6407880ad0cda01d419a864d0d0a1a6c32885e50802062401c8ea309c615ac06d812b01060ff4047817d08321a244f785dc8313002404881e3007600fc19689fa807700ec56c40939526378c56a403b95da39f456e837d097e00fc22180750b36169418a854500762b54195845114160d54549818900820cfc554847301250cfe1aa8a93031200e403a815d02c602f406d812b028a0cfc11d83d708e700bc53c433f86060cfa1ebc24304fa01b40508a79010606d42ef8d7f03450cfe1458293154229e40fd8600807739f456e83d500ea10340ae81630816103c6f1831d063e2a4c217800b0076005c02481891416009c0df8093155209046b680db04fa05141628293114629e40fd8aa081270c0c2c980b70125078e57085a50012166c2a18091007e1114018833f061619443078b2703c614a456083d7150606d433343ff872e03821ebc03f06ae2a641aa832b14290d5e206840f1532378c57a43558072074c757433f870e2c9a182c40d081e2a7c6f18afc83c72c9c01884450b42166c20583870616193434d81e3072e27244e783e907d6138c4ea8881097a130425f85830592130c55741e3870e1114206840b017e0ddc25e84e48123024458b8e7d164102460048091007e2cb41828ae508860de418586490ba619442f2833f0a46078c1968a1883c72c245728075081e078c259834f014202141008a8683c7078c237832703622be40248dca867f00240488351072e0c5620683ce860b00c457241e3881a103c22984511536378c57c400983c600fc004809190062c82004c009012208de1bd80b390062b82048ceab081a0f245894009812201d4755800907aa2b742228031061619442f280b3011204ac09b83f1159e1604416415588fa127a004c09100ea3aac0048add088a00c418586510bca08dc04480b384022a02004c09102ba058c20580b300120514564813710f50026205840d13861d0c20789b9089e01d4181858114f21404017842f099a2aa42c980b70ce2002401d83151b562b52059c40f081626e44e3844f012201d426d815d02c6100422280310616191c328864d0cda19a42f286851cee164c20f847306be02cc05a823710f60ffc04181450ad216c4047817d055615c428086c5099a27c40aa42378816271c0958137046e0fdc4168581040229d2048ceab16022c2456c844500620dec18586470cd2113c0488e85155a133428085810bae04dc566409196123aac580837b006211141858647060a103420783d70bde27144dd874706aa0d5c04885fd15e2114418a86030b9e1294039833f0c7611da2fec40d081e0c7c02485f1865a28422f7cb0907d20fac4b385d782ba058c24e8581028a2b3453f8205109108de2058237138e24541fb849d139508de20583f507f2248c24e89e083c700fc0ae816306f2078c5348a61028601d42eb8a5b088a00c418586470ca217943078089026e295c11b820714a2184452745d783c60804527459387aa3a1211bc5810cd219b41bc82db046e298c1ea8e771d0a11d4529829314a108de1c78a6483c70e54590803f06f20e4c1ca823715462c1423a859315ba0f5473b86610cba188432f8e851552139c14581e303f629e22c9c475088a00c418586470ca219b43078e770c222a02273c4cd098702f4120423787260de401f815d02c6102c11b8a79150e2a0453f844500620c2c1ea86470cd23a1453884cd017a0904149814514ea04dc42e4237872a0de401f8447005e0804570830b0ca2183c0c6c1c5032d00fe52388831d6200fc11b818d15d22a242268a4700623ac41bc830b15d2291c01886510bca022403a8b0a846f164c535418d948e04cc594412d8d6a1a6201fc03f15d1024e32f85d6807f2cc401f8379012500fe01f8037151100fe59884490616193434d803f097e1ef42724115967e14c201fc12d16621124185864d0d36191c3138651022a27cc206840108162c641848da9156a00fc5358e7d164500fe26085ef08920bfc32280af09ce13940b78113098608e411b83f107b20ad4076867d0cfe18bc31c85ff1c4a00fc356412d96621124185864d0d36) (ReplayFast.packedGroup 6 0x1284347c5bb0d1e1062564c5bf08412ade062816a956b02346c388ea955f2aa407688e0955b074c21584291c3e03f412f80c90d6e07ac6b54aab81da2aa62dd8420941b384447048ff91fe1fd40d28a0c954f367454eca9d03b12a8e1e88363079d23fe13988fe824f049c08f8374954303f412e4a9f8b6a037a0ccc037033123f600b806691f31384299437191f223f41878370814b35ec0524a9d834a0a0a14ac0c50529178601785e11cc92a6e01780010bc317840cb413b822604ec4b54a27944e0f9210fc21f0f112a662cf85a70b32168c50e821090bb1e2442e821f91e2087c3cc485d844208b43bd47899172226411387728d530e3474346678d52217445386670f112a5e2118321013a084a54ac0530d311e3e3c7822711952a4e10681d68a9f153c11282270f252a4611282270f491eae11282270f552a3e08f8d6a836f07340db8c6a951316e413b478f811a1d8c136878e903b207445c48cb811a24ec1368806903b08943eec22111611de63bc821d04ea20723bcc7dd04e6232a30ac04f035d08ce2528615046509de0bc82768eeb05ec31c46a98ef21aa411282270ee9288604c82ed14412a065a681bb16b128760278a1c82ef142c6c2817694ff2e5c6ac832d1a7129d65ca8b8716fd281e0b08a07042529be5c58b9b064e2e0a535c30f1711289e093811d05b521f602883b106450a5614a82408a9f2554111879889cb25544ba89fd100d0c96272854f06491de643e86a90ef10c9625885a7064a369c00a8a2689cb12c4272454f8962169c1d88557002a02742a74a61988e12a46304a5d929a254c49a85bb083203b434685f30cee04147048451078a254252bccbb037631a2529c047008a097a528c5b7149f05ec20c4a47839e32ea51bc0ed0841289e028854f8a9e365c10944e58aae0c7400a809d09ca153c14b82128343068430a823094433abc03585a7002a1b2c508ca110d41287612781ae943327c416e4a1380a60c82508c2970a9d23fe4878265034a23fa506c2670fc918ae3158418906316d44184a07852e01f42a74a03852e07ba500c5b7110527f60bc824a93ef1d8411687cc93eb1f3411587e693e705fc44149f1830222024f7c1811099278e6f6841893ab11b445349cf82fe092a4e4c08d11ca09cc3f149c38ef608bc47249bb82ca02aa4dccd3d1b420d72125c5bf04960d724abc18505f922ae487822b11511e2e117878a9147031c1bb4883822a1062440c09901551fbe29f83d08117142c29840878a161fba000c08b0002021a43ec223043e232a43dc8e50456226242ec85d0efe08ac3b8485d845a08bc44e4849967e1062096c12d0a6120c6285882d896e14c435a86a48d430264109468f8d1e1a8425b47bd811a09cc403474788ce023233fc67f114d1d0e0ab816101551b3e47a88e305620ad44728d6f10851b360c081408d930c9c5ee46c581de1082356c049064102be26080af04711a6e4be82b9057a21846b789548d330d0c2ab4687919e0af441a467f88ce22a2003c007011119f60c080aa8ce322ac41882bb1139199e114890c8a0738dc28146499b8238ca2b2c17b0ac9191601a8e78882b16b420a463987d2386a312c5b112ad05de0bb8dea806700cc0cc462180620c2a308c3eb1c4d0b1616286cc8c17172c17e4603806e1892300c3911c8907860ba86c88317062c0f045ff830e1a1a1aec5bf06b917f61c98e3a83c7078c54e4077889a0e2403b45f1969e07040e68b588bdf00e407045eb8a3e1b3a2eec1831c61175e02f82691c310f8e2af83e28b9f014418f45a182be05640a143e3823a0dac1f1456b802e03dc71a455788ae0c82272c5a3081a03ec1e084e3809a05aa254c387071a3172252c453034111de0bc810488e7063c183845f0aad114642c894f01a21ff2200c2cd0f350f5e254843e86e3023c2518340867f17042a140f18b6e385a01dc03b01e200aa163c0b1015e2aba049c40d0816132c1bb403b881a00ec20081888077024c53c844709ca2b74163803b016228cc19f835686df133427d4357806636240cc433f82662b92182ce1d10f90b1e04981c514f1078e0f1802a84870f5474e8e7683c70c9c54940b383ca0b1a01dc02b064e0de401d8eab15ba0dfc572403b807600cc1bc802b081a102c0498a9315da0e1456e83091b520dc41b78aa9015a10bc1958a0b01660bfc12181c51d1102ce576859b0b4a15147368aba81270c9c015403b807629e41c68a8c807700ec1bc802b1d560c9c56e403b86f20e0c059402b80561034207803a805715ac049847303c60c1425f833f08a200ac0e48447081a0de41ab81990c161a6c51b41e3867e11440e483d7031216841ab839503c6077445943d78b420cfc22881c909c617ac1eb8357062b14fc18a4093812612941824093881a102c1848da908ee173c2eb838d0125175e19f845103923984305869b06ae13042238e3e8b9f062473e83568127103420780928b430de42b5c80306ad13961c78eaa89c702c405784e308e6135c23b433f93a229ec223833f15f22b54002802d01220e2472944e3881a102c05680b106ee11ca252ceab071e0d5a23bc40d081e11da069c03301a511de5558de3151d11ce206840f152e378c5794451881a103c5068de313f910061ca83c887af10342078abd1bc62a421afc1c91cc10cfe206840f144d)))) (q (q (ReplayFast.packedGroup 6 0x6cc6668a99021a1052299c1b31999105647787e3082a23d46d987751bbe210a297c5330b0a14ba2f8c6fb0dfa37020e5c5f103962d3a198c17507ea0cc2427c30f123d1aae1e086ab0775175e07685d684ef03cc13b4847857209cc2d94831857220b613989fc84ef0c3c28682768fb70f3c3ed83d08fe307140d98b5a8fc316c421047db86c6387a0dcc1cf0372070c6354107894e041a20ac17b082a13842c486248ebf16dc04b46659b0614b22bbc5b70831104e506808c8663354c209424b81fa097a083c107100e166412586650aee255c13c8261089e0cc408384a10ff2141c04646658fe2089c08387628aef041c125875f0fe208842cc818505f60aac2cf87db0b76125c3f08a270fb219941f485768fe3041c3f1475f820e27dc11082270ebd1ef643080d112c91dd642180d111d11d962cc85a30d4b09ec2a246718b6e237230cc929124216ec3624325952a0c922fbc5f7175a07cc5e045f7840207dc63641078cae092c0838599030a0bec155859f092e289c4ba897d0eea25ba283c4671061041e32b85f704421664283824b12ae09ec083818505f609842cf85a70132367402a8a210d5e0034508816b01ce2aa445b45f78b32141c125895704f6041c0c282fb04c2167c2d380991b3a015451086af001a28440b580e7155223ba283c08d020e1284233868f11de0d7611088b6866316642d1827f0a89041e083865685d309e40cfc1a503ad041e12581071c5e0232083c3310b6a1664125818505f6255c13c82e903a609840d884a108ce1a3c1ae88310942119c2da80550b4e0264503816b01ce1d9425b86710a0e1a940cf85f30d6a18640838e7f0a650d7606f893886631284233868f11dd0ba632b8d9d0497092c198884f108e23c2125c3310496201a13bc5f70681092e198824b109e09dc22785a30b32151413e8055127603b41308179021217cc31f835d05d210844ba435d84c205e41ae85b3092e27a213bc657096220b44278331049601542d188c704ee1fc44f389db0b7e03bc3de84208fe3168c1258331105a213c25888c704ee015413981790d0e27043f889d88d0f09cc56480ef12d109de21186ad00aa1a1c1e080e704ee279c4c88265159109de02a85b904e609dc47cc1ff04062eda463c42309621ab404c8055089e168c1e78687118e279c4c88265119303b456448c7918e09cc2cf8599131a03b454482ab0572160c4f448c78b4e203e13989fd1592384415680e7101e26040c08e0491570c9c630485183ae06944c2484f86622552416c33111e11fc607782a70ce604223eec32718991e9e1fb82bb13710cc63d38225066221ea3d3c3310fba227425089f508d6242c347c17b0d1d1e7e065839c8ecb16d441646ab81ee0dd2338cc9f04022fc232acc4318960c9c62c43318496015422785990b460cc411282270caa1e9c2dd86710f56151413e82610f3e28dc3b24671844e08943d384a10eca05ec56a4655866208944a9824b06621954112844f0b4616642a2827d00aa09842dd8ae90ff919562dd822500aa108c25085a309621ab433886ab102e207c23384b70d4a195435a8ddb0a622064285868710191aae21184b10d5a16ec11280550b462b3421080ed01de26945678687834a213c0eb467184c237dc0eb433191de113c2d1859906621514130827d0496015433885bd11550cc6125844f00aa19c42de84a10d0e125c42889290fe224ac2338179096e1a9435586550d6a190c19888f90a660bac743856d197d21462de805513061fd449889fd0aca0aec15580cb028e2142455c8e1146e1f8a427caad0d411a1e13088ff03ad19c62cc84a10b46242c3f385bb02f61a3c233890f0a8a09f41308a3711ed0a9e077896a849719c412582a70d0e211e10e88b88d0f19c412582a70cce113c2cc85a3108e15141308686908f092c15388a70ce2199c49682710d0f213c493467184960a9c4868667135a167c4f88875092e05d43a183e5136a26a415e863884971a1c11282a7045622940bf8667089e166425085a313e2260c455854504c2092c24b86708d0f0a9c333859f094227c44238221119220d40ba8497119e1a1c3a1863907ca231a4c1c46702fe1a3a423c89d1216211c23581750d1d206e2db86308d37203c4c242a789620d3c0ee8261054e206c2cc849714321a6c272496b861e21a628483a6901f203c4c68869056e27f240dc4b110360d3a318c17b0c6124be2dd84189037077440d82a703b2069422785a30b32150c1128261096227c4440816d14ba1ff240dc1dd03b212c413081a7054e08942ab892f1036207c076822513e226bc43b8497159a2aa44db832d06560fdc693481b83b20674250888102da18cc56a881a925f07640ee81a504c20a9c11284a1101a261c2338acd13050a9e1538656921307640d2828303b90a9e15388f0909f27c44e7884f0576125c497490192161f9c0bd87e7121623dc48785bb0c611b3e6928a748c67119c54f42a783b208340ee82610b3e27c424b88810e860f940b689010b7a0a9c0b689ef124624ac1f882bb0b6618cc4b542a784c2167c2cc824b05560a9c36749019216211c48489110c720aac15a82a712012bf6196832b192d2be601b830a95e702ec07f4983935e20c44c14af1853605aa574c42101da24d256ac4670d1d2b3e2338986934b119c4d24acd82f6) (ReplayFast.packedGroup 6 0x33bc6cc8cfa89271cf4132873888ef0c9c61244658b4e030455b43d782462a3a175c5bd05d50cbe315832e86e316e4175436990e6264c15a89b086cf133411f435d9a3e341c1968b76864b115c18e431182b226ea12cc9b510ea0ad44ca40578b460f0c02b83090219092643c83eb135508ce38c808d04e61b920a7c59f0b4610e426c83690049052e43082af128d01360268320819f0e641cf84cb09f5022e1968b3c807b033c0478225011600f44a94105808a03fa045c08d0116033e01e84a712e9022e06785990116255c130803d0942141c49c40cf8b32022c01e814b019d022e01e808a819f0d74047408b811e089c3cb403d894e023c01e808b019e20bc112881e819f00f42538807011600f4083808f044208943e980cf101a36fc2508506819f119c2588817095612bc2d1819f029e098428688188117023401e84a7100e041c01e86570a6606142cc895705f6023c110808b04c2128428384a105d2129c2558ad5093e05d46d987c08117098425784b10b461f5414283250dbe3704233850d04b21f5a02bc249078500f6046836707ae129c1b8803d04c209b41398850807b0dc40d8836707ae195c29980990142129c04781070b4e128406783111b8212f401e89850d360414407403d82f615dc34686b50b6e100c2858e110c62022c2968057094a11941198617106200f42ec43118e7620b440782b700aa19f437c40cf86e2129c32b8099020e12ac2cf85990b4606940cf8311019e015405484771c0e039c24f825f099a160a188c371020e129c32b836707ae14cc6e080cf06221cec02a868686e30d9c1eb84a7011e1de4144837109c90d9e2cc865712ae09840c282fb07ae14cc04c85b7020e129c255859f0b4e168c24982850e4a37046ce805514421594703800d001e039c0b58a07049a127c2c08db3058613643de83670251124e2cc8657030a0bec4ab80991b3a11de13085a700aa074c7038a071c050f5e0bd84a115a90dc604781ff04062eb21a0c6e904da1cc208ac5770a120452198c2270da90c4e11086fe843f1e24110821e8623168c07e83111c3e0c1c6e0818f0326097a188c4ab095e168c18481031b82063c12f42df8b021402153c0ed0a161992146c843055e238a13bc8f511ca1e9c421425981fa387c124c8c70781091e1b283be8473055c17d42358642387a118c479093d07560c7819304b105b659f852e829709e44ab410d895a0f5a082c0550cf903ee2d684e10a59023e047858481e703f470f84d704bd023e47787e30296041429980990b76023c08684ab095e12c408385a302f624bc34685f30cee05b407681d504620994210847700aa19f407d877511d613b407940fb8962026433e84af0b461dd41e280fa8463023c47241d581da176c21f8e0906120c1c3848711077609941e2842108ee1c3c02a80d10cfa1bc20b6c5330e0e370447085990b46069413e8259099a15120a6c4670469052e0a5808d0942260a0a5c08f0fce041c082808f121e12c448184af014204340d884ab0b4605ec2bb868d0cee1ad41538907029e05340a5414f834a033c07e86ad04be040c70f4105811e270a067c1a503b100f628580ed04e605e416f868d0d121a542f9862f0d6a1a5c321810502120924123823505d6033c01e828d094a184c11c40fb86ca0efc1dd80fb064105367378e4c829716ec11888f71202188c708808b1afe3a42081c1930612135c21f408f91de043417484ab095e12c408384a1029638bc715827f02b2075408187e90fca17c43b0808f029a09dc3f6414d8b32168c1e184cb0a89040e715816d1c5e16ec20c868d0d1219dc3318103029a1e043be8e090f0905361b888eb1c12239a081ce2b02da16ec20c868d0be6166413f82f70556060c0ac8e2f0b460f041e28775029a040c02d877a829b053c0768845066223ea0a5c599021a129c25784b102960c741e7814d0fd21fd43f684671c2905361748e13029a06864ab834e829b16ec130854d1552124c3bd414b895e041c2dd810d05d2166417281b1095612c425085a30dc6098437087e90fea1f94233850b0116220c35c86b3029a052c0be863b0c5a0d04124831306220682371c2fd0f9205640ea83c307820c241e88365087d1b860bd85bb08321a3431782e904c223840768aa900aa07640ce8e25011907563568321034e07522f8c6e10dc610fa2edc70b0e1a10fa286c5090b76220c298814d0d7218ec6fa423584ce022a086c585021a21ea079c50d01e6167c2d186770c5e08d220ac5db19f50e966548329193d04362c286570b32255c086827b0fc60e9402f88ef0b32255c1308aae874b1f34452889b0b7603b41d2410d8b0a041c32b8533095e16640c282fb064a255c142810d114e09842f887e308d60f3c25884151a8a213c48948a79c3e0c241b28dc0821b161425785990cae061417d832512ae0a141e8810704c204342f8c4a7114e1f3445285f11152119c2dd817b1106142445085eb1c3e231e1b283d08dfb023c13b46fb88ce275232bc4a70cad18660e18cba8a6706440c786a088d314cc52b4415882a16644ab82610b7605ec30c8469156918f63ba87e28b0b129c4784533838a14ca1d2c59912ae09842c24235874a18f41a8823509b116162498420821b23a4086808c882b070c523410d8b32061417d82ab12ae098425784691976)) (q (ReplayFast.packedGroup 6 0x1bd41f986f694d30ad46624a5d86123a6252bc4b1060e027c1a34a558036004c0334a479a9a34d41c08d5694870c246a68d350706315a45fc11d117d289e04f86bc9443008c00980e1028d284647c8c8e914f229c10b4a0d857639224a5c94b1c9127de1a487f48ae70ac42b946178e5a22ec75045178a2e185a4fac8bb0aae08624f9c20705b927be22789a093b706146d249d586961fd24e9ce8719d5270e4e187610fe9270e02488bb0aae086404c806c86eb133c1ba498d87520e72197c5bb08ce0cba466c3f702ea233233dc0750cf618824c2c5c10a8a152427983c88e1f116c2898e58836f1c3c0db89848367270c0d9898c93872efc0e28ba89383113c2a149bb88f211ec2d44987930e0bea4dac8e50ef608a444c46ed936a1bb23ccc44f09961402376c9550dda1e624dac9b50f2608b445849b5845608bc3b949b38936122c21f49a19b8210fc23e821684a7094c57847bd8f7a201a43fc87f134227343d389d2935f165426c499d8b821522436c47908fa37ea2edcc8f04022f8a12cc2590bb621b415d899c8bb70abc2ed49ad884a39a24d5c7ed05de16a249dc93b100e09944aa48b98b4616642a447ab89d613c421f478b85963712384ccbb0a5232f2249c5c909251bb611488b88ce71bb438487ab0f150e8e6b98218821303bc0848673074526a6289851f050919ee018867a934b145412f499f843203944cdc107046126564ca8c650376327a4cac1c5036633224c8c991038a06cc6654991995e06ec6334981886a26024c6c1bb1775261e0ad8218930b1c3c63181bb19051c3e0e2870e80f7020c03d8218930707340e08cba87b3026410c411382260f623b0c34b00d915de0be857680bb01743b8805f0ec1017602e805b0f99092e28f824a930307a46e144638152364a20bc1a50431068e0d185d487b305d41f5841708c60f624bbc2651b6125be6dc84fa92d70e1c31049698d761eda4a1c40d1bf921e60c18878926303f428f85d504be0694144492981760382490c44b1d35244e2268620921f1464144825c921b172c17b42cd859a162a482c423085e1402249c27b0a2a15221c2c3850925240e579816a8c271114309490199ce33d41c18c2c8e1b064438648ff81ea2adc28a825a91bb003406d48cf873a0f22463ca87118e2b94521802f119e11340cb860d0c9e0c2c1bc88dd165a3aac58b8383000923761c68381164229a473e8b1691ab0cb401f48cf8402290a463c1c5007d230e279833e914f027c3fa48958a260eea441c4f509da10fa43dc4af0b510486092812090f30b2c6ae487595a22b1c1c48a5490e3061417a486f8abe0f92090c121004905de136817690d705941e148698812100c4ad455f8abe158c21f485195ae20c4330860f012229da427c601085e396a422c387163d11d6099865d06771a141fe40798812101403c8475067520e6259846e906310242028830906b101420384bf06b120c603a8334905f04cc1fe435b880a101c058835a8d030cd433686808b17171417b44e18a46138427e8d58874f24bc2c583a6903f14542d447f580a61fd240cc5130a89205e6688cd306562d72407c2ff1b26020c10a480d97da2fd41938c068fe3302c5fb832717dd0e963f88afd07491fd622f83208fe32d645a9832716a91fb614c89768f83129c07287c1042908f6268823c8fd31cbc269871c8faf0a6416d44d389c20232267c4d3099e16a23eac37d19311f4e1c08cb28f83026c0f747b78992131c2d447ad83a601b22b7c55d055115462a883ed0add1e9606b80d91bc11e26560816a8f0b1444287843e8a63142429847818a260f142a1477d81de21a23bcc5c912ad1dd6275833e8e7b0ed402883228e77144c1e0473988b616a2192c72d043212c419247319c6e00946f0804704311c4623388b88e1f06cc0e08cc68e1b063c10d470b9a0a346c1968b748df3270c47846f18df21bc4117822312311be637c87a48e131edc111892c8dfb253c47482ad12851be63d682250f051bc64828a9113411bb648787ab13651ba6217804c8dc7108c216849e8dc3128c37e413b82e20af4040813a8d8711ec24f46bb807600fa359c835119e0ad446145db856222521b4c5db06d11ab64ee89e907e2223230bc8d511b60fc441d451787ea185a1a9c3e706a5091e28b824681e7147c079456b8a2e15aa34dc51f15411a1e2b18dfe8d070b246c6466597ae2f441938bce8cc712fc0588e808caf003c00b806a8033004400c806a89d338f4274464b87f61a0c325463b87020e3460b4631913622943e68e11115118b602f81088c572cec1938b408c470cb41948d46866f01e419b461787ce20e20dcc1b90fe22a02309c4491985124e6128c33070230aa1c2c385071a0e0c67b438599da0e14672446583261192064c4d70191065603981fb03290a9e13682a686830d0424944a598a60e046224341894a09cc1a045f186522fe22f0c1fb0bc1176e2ed82b1057621aa2edc99b055e22422ecc1e10d76042a249c4930dd916f62de82b1057621ba2dec897055e267a1b7c44f06dd16e62db884901e115ce27083f30ae5169e1d680fe83471adc70f40418082068a2c2c5ad0d8514ce1f488708a1b05fc20c446588ca0092052c0a51be504562db8114819303241ba4507809a0f0a272c5b913e512b605f8396894b0d0413386e68943) (q (ReplayFast.packedGroup 6 0x1d120f0c09900ae015433e86f30f4e29a2032c06503c103c6009822f0da901960098023044a03c403241e18626004a032c33100270784183801300aa0e9400f80570e0e1c8c0ff89ce8027007c372801300ae1c540768ac90e45006e13f81d68027008c032827d00261bfc183805503860e92009c02300ca09f4009801b00d60c1c1d283091c3e1bfc38f8a57038a29ac38d40658422019438286eb00ae006c009830700d6017c1338b6680cb084400f83070612387c1a68a5700ca015c18382290dbe1b4c38083408453015c18382290dba1b4436c805f05c10d0602d8b688423084439242e1861e2da2167cce319d60cac5b3426796d20c9c5b6423386520cb46784211804614542ac417f868e0d3a02bc0570dc903ee2e3854481e338bc38c40878b3e160a042c32d19a9015e00f82650e2a007c1378261033e1bfa014c51504b9008e02b8023092200a41838085101a05fc100875b0e95008e39183070612008c0438717011a03c439783f308621a3435a82110a1603ec133801e84230c2409c8735042202342db872f01e20fcc218868b0d3e1542011ce1f01e210e4214802909f2008c00983cb0de9084601487e882ff089400f40878e4600a438e808d010e007c2a9817f0ae5021e3978a5d010d05de2da846702ed021e248808681e300a438e4087811a00a41838309010e1d2c3aa875306a60f9c3a78e1f0e6e007c13389b9055a127438940878e421c8c108808d00521d5c119834b01e2128c39f835307ce007c39982671a7a1a3425a808681e300a438e82110aaa1014170808d07ce104434480f10d2d08ce2aa840505c2023401486db06a60f9c21b850b04661a5c34484308467128c52b86d8829b2fbc60083811819015e1e88029811a00a42488307061208cc70f87230b6e00a40118013029a1c642e28341069e015c21e84e50d1a1ad426e84db073a14342c182cf01b5143618383090b3a167c37744e594a215dc368443d8b8a098417e4057887a10a4183815902b6015c1a3434189ca053618383090466387c39182e506820532272c0290872008c00983090e3217140c282fb1b66036c5cc839c829b0c1c1848e1f0b6e143434686b509ba136c1ce80cb09ca1b9c0a686ea89cb05fc18383091c3e16dc4f180e701da0f0c3ac850509c91376296852f0a161d62119c2330e3d0be61e78396846708cc009802301b60e841e782f8891b17144ab42f986120e62119c0290dca08cc39180ef061216dc0bd85b913c6136c3cf423384c20be4119402980521cba23bc477184d00a63728029003d03c618383090a12142c3a24029811a19041bc843900460c1c184827302f21c8c3d3877d0de61a3434a88bf0be619dc35a86430e4216cc1f482ab05621c5c08d80290e3e387c11f848c805316b407780f1158638b42988e1909ba00a2320c7410e3208cc383808d0dca05e442386410d221c8c3becd3d07d21e9c39088bf0de51d7613a808c8e830b9400f4733860e0c243998e1f0e8110de1838309086d00a601480b11b1e17a4334831706561df23acc4670e6d1d5e117801e8e9b058c2d447458e2a387c38f4593806e11342c946f581c21d5a2c9ce8f0b25066622681988bcf34341938d1e86c332941938cba8523101c2028360830f061c01780750bcd02163ac801b0026021403340dd889a0a42042c86b0612028406e8c9b195a32c46ec8bb7006201d404285df0bca19b4328875d0c410376050886b0eb2008c00d8013061201ac0d880dd1a5634bc1ea88790dea0e6406d812b17da2a6c000841b0bbe19b473b46f58e8a297445f86f50e9921e61848d2f0046004c1bc837f01c2310a06ec7590026006c03581b10142008c184844d006e065c306864f06160de41bd838918a203740958a9b17fd21ae0118013197234d46a4844d006e21ac0508c0500ea02142f2865106160de40708a4290d729543ac47f18b9236ba3afca0d12951d7620d8e7719711d6e1848dd919711c0e2e482f68e031c0c18787008eb30c1c3674455889a065a020c45500811d5e18486f79a6234e462d83831aa11bbe4358346803f007c38c8013030a006c3778e2b00d63672377c08d0dca006c0098d9d00aa01ac39182e91c221c5236bc3c91d260f0a31cc251035d13ee0c18e2a886f1b5c70f86dc886316dc208401f8daa1c6437b8db3003d084610887570b761d6a108c5b50b6e1d5200fca57117e007c0c18e2b0fe208441848439085213ec1ce80cb069e060c71582611bde0aac21887590eba1d7c37744318e4605f431c8720803f1fc445f84390036007c21b84311442129c2e588791ae207bc2b387c1042e06bc1288de68fe3060c17a81830c1610a421b82cb093d0be60c182cf05f1084646687f1117e060c21c801b003e10dc2188db31442129c2e58d7105fa07bc2b387c1143a085c0d7816102d20842510ca57069d23363f88db3030638ac21482e9086e10c4183849f094e172c3058d71101e0f4436747f18596288237bc6f70e31084612882108e93154c46646f78e921bdc3928491060e1bcc39787070e4602041fb87f08e931bdc0f0c4950e4904be09781e08def1bdc3a48a69893a1cba3a4c2270e0d08e62e282c30472373a37bc4b3085210dc2b4849f0dee05442d786f302e21c8c6f9868b0d3e29a438b46f78de60fdc39146f58dea0fe41fb87488deb) (ReplayFast.packedGroup 6 0x6ea25fc1eb02461c9c10b404f809e012c08044b5897e0c5a252c29b0201115e54a88a6881f00e40b1440d881a103c62a83871881103e1bd837d189110362528c5e8817115406c85a087ab0944127831500fa04021cdc5150d490e6608080cd02c50016002864286eb001422b435f800a16e2108c005042108a60028228847b001411e4357800a26ea1aac00506e90c5600289aa84a70014129430f800a240a163c00512510a9e002887a848b001447f4243800a133a11bc0050f6d078e002881e83b700142a541c7800a3a520dfc00509a106f600286368377001470240c7800a031a0dac00509c906660028df083130014365416b800a374a0b4c0050d5d059e00284b482c700146b340bb800a02ea0aec0050b510406002816a81a7034415340ad800a133c4514093800a138c190404192a20c3c4a64007889e001a002c005118d00fe2228644806707bc21a82408013002c2fd4005846e002435d803f000a0de40198a731576111c36e403380121aec0198237072a00fc0de8168801300cc0dd840d079e00cc0dd8005001200fa019c03300821694002859b0a8a024c01f823706f21a543ae808d0a522a3473d8aec808300cc0c48093020200fc11b83790d7606f4020838f015a27440698a7915ba111c0588357026628ca069c03f046e0de42228e7b03c502b601f823706f2282c4fd84451cf50106049803f0d7606f40c48033000a08dc1bc840d081e057457081bf0d6a09143238d7f00823a8457a4093800a2aec01f832d140a0c9c0ed4033838e1aec01f8199036a08dc0198189072a058a019c0050b4a059c0e386bb033a097401f8199036a111c11b83790066391c30680ad0bda024c16384cd01a5071e01f81990486071c2d280050b361514223823706f239ec7368aec848700fc0cc8447000a08dc1bc8abb158a00dc57c86510c1e071472f4009801202320ccca79007e06644fd89d103c70c9c53d41db93a22af20dfc237073214945594199833206240dd840d079e066401f8189037e1a540dd8005046e0de42058009104e20ac5418b2707d213a41af41bf807e08dc35d8395037e05a20ddc005046e166c2d28e6b0a89066600282370b3616940cc81bb03b639d42a241db807e10341e7832d15c106ee46a8adc83330154065803f06a2066435d81bf03760f5446a8ad88377001435d819d0816076c3ec4199800a08dc2cd840d0b4a15141e7839a831b19b4334824281a7034c056823f058d05a65418163846e0de40cc8ae082bb05a40b3815d02c61a5a01dc03901b500ae13d80db001606ba002c005046e05740b1803f0056074c02387ad06aa01ac0c487d1069a0634099886108d620ca015c005033a00fc015832b064e282a002c03b000a2a0a01dc03b007d001618a80048077001401d81b5081a06ec29f83ce8377111c11b83791cf62b82003c47d0b02081c24f4005807e1a540f182370db606ec0038a79144a00140658693073a149453840078dbe001c51946df807e08dc1bc8af90ca2183c048818c8dbb06d473d4007840200fc11b8379000a00bc09980910c1a0d5c2f180068db700fc34a8a8d15da08dc1bc8af90ca2183c0488a4a8db3119c235883e8d6b111401a830a8d2f1e2450a810114c906667468198846f1b6411b86b51d561a5c56e838900de298a35ac6d90dba1b6c75686df07161ad236fca6d07122bb236ec37d06f62bb236dcb1d070e2b7236cc6970816258c4b083eb10b51b561f983ed12d91ad6536838714b51a5e34b8803147e080454146978db21a5c35a82d111dd1ad636a86b507da1b644bc46b58d6a1b6636a869708160fcc1f3897305a223b236ac40b12c21b544b3869705a223a236ac3e912c51b4e48e83e912291b461f983e712491ad6205896c8d2f05740b181448d2b110c2238a8c8d1716c42a642b190261f0c15887c48cef1214247843c8c93121c24b85308c87172c267464183ae01b2309c7df1c850c5e0588383062d0b7e22782de8bf304746bc44e380a2138a09dc3f1027516e627281428b67060406681428b27168c2cc854488af115c39c4013802626822c2c01313dd15de00987aa8ae7004c4d9455f802626022adc01311051566009886e8aab004c2af4121802604822a8c0130e6114d600987a4819b004c066453180261e12232c01308c90f5e00983d68223004c088410d80260432281c0130a05025600980948a5f004c324450d80263702272c0130bf1120e009848289bb004c6e144b5802636b20a4c013029111860098d7488ab004c6bb443f802635aa012c013004910f6009843e887303bc56444378326063c4d2443186f6164a1b2c2e50ebd08d61b28234885300dc22a4417894e105a210c55b07c910460178920879711244b54353889a184a1a0c50f0ee902960be80a4829f10ec0a74195805e065210fc1f1043d08d62178234866305bc2c24313831e06443508313069e063c0c886c08627027c258870c83ef2ebc0fb8c6e861307cc1008bc2860f0ea439642e1878a1cea114c5350a7616a2108c4b909761eda0f0c5a30b32150a078c51108c101961f783f907ea278202bc2b512b1008e4b382bb10b5007e00f8b6f0656342a00fc329064e2dea009c72300ca1c1c00f80f10026008c115801e8047008c02b87191c5e1bfa02bc1e10dca004c2dd8057060e0c242108a3701de))))) (q (q (q (ReplayFast.packedGroup 6 0x6340eb81990352069c365847d04160c5c365820b00ce00e406885c910321cb435e40d18f1e184c35d861701a226341cf418d820e0bbc0a7c1d30d25041e07b82e905de0c4c01f81f1013221b403180611c5e061401e83d91bf606a417f8663062e0bf4080857f02aa0d2c3fa86131196041c2d082db03d619141e6814e820f184c01f840f01760c3c160823b01c20e841bc81070722053e0a782011019053e384808c820f041c100874718162fc45e58c0308622ff2083c44103ea14a42338cbf1986327c6578c77196a0f2c05b818d0c8d03de0a780f7020e075c0d381a503520bbc2b581f10626066423e820b062e151c0f88067044a00e4309861707520f141c2414f862607c40838199029e075c0d480f710da125c22841f5876e07d419384c083eb328c65581f507fe31d2309c54f040219922a7cc7b19060c9c63e44c1997e330c63b8cb5070e0ffe2608612876f328464e8c73193213041be861281ef153c0f8803f0626041c0cc8dfb0cc6075c0d4809910da0c5c1778063034e06940a7857b0afe05746df80a90202014437380ff05a60ecc07b83b707fe35e2373c063013207ac32283cd09411b7e1db8396829f07c41898107033237ec177806310da075c0d381a5029e00fa36ec80d040217de65d8c9b064e3292083c2ef0bee041c2a745f785de074c0f8803d07b2153a2abc94301fd0bbe0f8803f0aae077413f803d1b3a0bb417781d9034e06940d486e50cc6082c08085f70af6057402886bd8d7a0d3a2fbc1f1007e1b94331820b020211f401e849f084e17dc0ae852107661b722fbc66305321fb46da82db01fe003400e814307c20d8c070455783b2069c0ee8909007e155c2fb86e5007e07c436f82d48dcb1ca43fa81f28dbf155c01f82990a721b7604582010db72d5c65d832d193517de2bd857f0bed155e10684b10aae07ce1d281f3010917de29c815d0a261cb4367456b844a17da19fc47d0879053e331809905ba0b540c081bb03d6191418785a0820f38bc030806301320c4c01f81f103a609f445d8a0707b2267c35085a30b32041c2868581067e053c1698181028606f40708781061d053e0308063062607ac149843f029e15ac1e4446588ca031c26c46cb8e520d3a364cc7f04022f4a113c943079d03fe10586630106040400e80fe81a3089c6d980d100de303c1008b9e8d772f641008c848d5f0c4c23e820d08a11a964b48b98879b04041e6830f01fe031c1ce469787660f3a113c6970f2a089c4b24645862607bc22a86448d2f134c4be82270f391a560de813f027a07fa331c29700fa020a322c2970201034606882270f79190e2bd857f02b918ee14185398a7215040ae46398baa0f3a1dcc7f5003d0e161c286f080a301441dc46378d360f3a2fdc43f012a01fa2dcc3cf131a0f422d2cd1d071230ea042c8170b4a02145af45a5864e0ca45b041f78a62151200fc01f03ee340a045cc0701162fb22c2c2f505ee056c3d445518eda1e843d987490f7106662578198897b117431c445182ce127a1d8c2e708a1005e00b8550853b0f1439642038b3a16542a241f5994e325c1bd8ca28333168c2cc8107007a11e411885770a8900fe0cc85fb04062ec401f832d166900fe0cc81f103ea080c5d88313007e02642fd80a9064e28445d989c30c2e0ec425e8100840707c40cc81f508fa00fc04c85a50bf6080c2c2829c8b4b0c4c4cf82190b32167c01e84af0aee160a2c2c1990406321c01f80a9013207d418981f1064e16e46448101138612f603e83d7010502c602487f513e900fe01f820303322eec31b8199007e080c5dd8bb1064e28445d980490c2e25741d48b9d176a0e0c05880350d6a3a9c5dc4317889e1614184849e807f066414e81991926321c1938c89009200fc45d831f0332322c6498baf088a28444ae83a91822323405883830c8a191c0c68c90807f0664649803f19120c9c643403f8332324c029845f0e5a0e8401f829d8bd2321a01fc199190e06640fa847d06260a7421e84bd1422257472d8c11191a00fc5c88316853b06642278c95190e28444ae8e5b1822323431d86631b2107fe07f810083ef34441968b70833307dc23e869503e2190c3e080e502c2129c25d819903fe08045f383130cee2f6c5f28bdf065a0c9c59b8bdd0b4a185c1ba83a9053a2f842188bc68c871a541a686428d2b1a5404c831303e21a5c4cf82190b32167c083803d0a1a13ac2c1469783fe08045f38695040207fc5ed834b0fea1b220b3c53102cd1a56321869391760d3a321c20103fe2f9c10081ff17b6190c0d48447038a08040ff8327065a2f7459b85a51ce2396c4608e7a8c8708040ff8327065a2f744e18b36861315f411b41f783fe0c220fac1f703ea080c5d54637966a0cb45d845fb9926080c5dd45f586920c722f6c39509f917a65a8832d192516e61938c890b7228422edcbdb166e0cb45f345b988be21f22d4ce9f0a8e113c2984529889e2eec2948bbc8b4b23e42ed40d18f2a1d8c06887668b37060408d8142844b24ec2cd82250f25166e111822712a9152e2aa83de8a4b04a408044d18f3a13444ac44e9805e3a5a1eec3dd0e99035614f81ee815b1554056402d816204cc016818d0bd20352272c6b71c023a92091c12309c7047c0124027804e39ca1dcc3b90be91346117822312fa125447a44cf8302) (ReplayFast.packedGroup 6 0x1aca1aac0c706a915ae05480a702010f361e6815c8a3323d428c88e48ac3001444c427784ee23ba110c531044215e40ae455782f604522aacc8f1d0e341a0e7c1cf038a2d5a0ccc11d0331133e16e84cf05a9023e002808e8a6709bc13187e48a330aec42141998e9a046c0cc41c999c231e40e48b64876b0ed41cb44f9913a1f34132889a89b3166c16a44c190961b4448e44ab87da248a066c313028a051c01c80cc83fb2ee40fe8c7083f308140fc8bc4805b30ec68e8d1717c6344c1bf802c894b234c41b448382be01fc230447b90b20ae443242b385662162231c44f09f10ab615682b710ad11066678be503f632421f3c461004a0404062825e83ff06240ff43d587ea0fcc4204271811a09d413887fc875b0f9c44543ab851218da1cdc0fd094a17521ccc2b10f95025604a867c85ff089412d407d80fa280a0f6c1ed05260aa6112825e853308dc25542518306182a11ec5b70b5a27a2056c0ad02b902d605a83f707d2221a111c56105510886298854283e70fdc299419986ae159a08fc3cf07560f4207ac44f135a127a049c11f02020304154404f846e25ea01fc5c907350016002804f007e024c6fc806c8127001401f804f03e203d4036803d9bf61a840c28451007a12bc6d282fe807f00140f8804f047a09442e2803f0e5215ec110804b095e06641768223140e024c0f9425184a2013c00281f10cce37ec3508a9503e508f611e8251809e1b94360423d809e07c44cd82150447013c37242218b8a013c01f81f10af616041cd803d042a085c0ae815b04a20bf2025c215042e012c113421f885a3752005c0150015005e00b862b065a17c210ec2ed07a906be2e081e2833312bc22040f5800a03d207fc3cf0d9d013e01f804f0b0215ec2bf81f10cc611f400283130922125c07f82c30106005400e809b035e168c01e81990a1a07843b282ed047604042d384d8835f0c4c0ae8219044a11740d740ff800a013c24880f5903a08741108954809f087c02784a7069200fc2e581f10cc6001418980f503060b040a1860b010601ec0068015003a026c3fa80e1073212f41ea8695143a057414283c51c1a36da07ac03f043e123c02785cb000a03d403684a7069211f418981f105b60a6411e815d044a0a14305815b133e067411387f50d4a002407f421f81ea001410f40f5869a07c404c899f007e198c0278185020200146ce86e3138637544ed80fd079e1b72027c03f03e20b5414c81eb05ba198c23e8005009e123c1a6823d044600fc0f882d50cc607ac07a423d894e0c4c2e3853102b9088e144806d039503d6002803f03e20b74027834d1162088c3b9404f86261b8c33380990302267c055804f020206bc07a835e844f05ac0d740d1847a2ec200bcbe917e20cac59c400581a2005c00286c11b2a056c30581d30dc9071e0e38c9d071632820e3c389071a330200bc01701a200fc0f8849105a903ee1c4840c803710341c68810802f034400286c1035236540b084a70626005c2e1856f037e120a00bc0d1000a1b0400b81f11b2a012c04d815b02c237e4189803f038e0b7200bc01b000a034436081a5035236540b084a70626077414185c7002e0aa40df8676802f16744e080168037034400286c1035236540b084a7062607741d68017055214e46b0401788f6158421e400581a2124400280d103e203ec174847d044e006c07d8005007e07ac14c80d1094e002c2e5834908c5002e005801688c70bbc36e401b81a203ec00281f1003611f417482278f82020c0d482ff08c6182a00dc0d1094e03ec23e85cb062600fc14c815d044e006c1e7848f079b250c28d843c844f034407d85cb094e00fc14c815d08fa0c4c0d483ad0a62089c21e43ad891e034214bc80504da24e2100c93f04da202a07dc03f03e20b5414b81eb05ba080400280d1062603ec072815b013a071e033800f06bd03ee01f81f105aa0a640f68201000a03440d481a5034e0bfc0338039038e03442538313091e19dc1d684ed0a6203ea1d6c0cf079e12ec4a141c7894e0c4c0e385a91b7e1b221d5c3ab073908f65d98327177508061a680d081ff03fc1cf839d07560f3a07fce930d9d014614c82d4800b03442538313007e07c40ec81dd035206940d385550b960bb4002857b0a3100160f8803f0aaa198c0ec820b03ba0bb423e81a7034a0144160808301fe003400e8143007e0b0406884a703ba0bb408081d9033a172c13f86a501c200140ae86970dbd00161bc80d1094e07640d285cb047a00fc0ee82ed0202067413f86a5035206c41008397000a0d8c2b34201874221f41d683a504020f342258e7b17922ce45f58e6317e101460f880d1094e155401f866303b2082c0ee82ed0202172c13f84c102ba014434b86ce8aab0344248803f03e20b540ec81a501a2129c0ee82990c7606a418982830b8e03dc2a1850f0ced14a604689371036258a28ec68d0c5e02344058e25127d14661618557090513062bd87d68957090c1ce44519bf616644ab4441862600f425583ff8aee164a1e6cbfb17e60ca45a143b7818e37321c2c38507120e2c676438599d20e346804317870e30ba187c38d071634d2177c3750641089628e8519087907d63b787a30f6a17643dd418d8aaa048609083e4820f0c4c25784ab0ab6078207bc5370a7a0572068c31303e20bbc07b82e9020e)) (q (ReplayFast.packedGroup 6 0x1f3c0f282e70c4a154c45740d18db2270c2f5805504c210e432b85f7038a34dc1c18dbb1a9d01de03b803d006601b405480a70c3e01542a38261050217242a1850f0a260edc37b83dc80ef00f42a382610c3e01b44ed8033138617ac02a84390db217dc0e28b48807b00f402a8285082a104a01ec03300da01dc27e803d091a06ca01ec03d051101de019861f00da01dc068848d082a023438088b3060622f2068c61f0066270c2f58261011a1c0462c8d371ab20e3440089630aae257a01ec261138617ac053805508021e6c047816f043a00f203bc2890365010614080f88067039c019865700ee13cc27684f500da01043bc83130152029c4e180550e0e199c2868dd5085a04141e2822903fe0a7c2b385f901a104164e1804100ee01b43bc803301f3128420a8e3881cf00cc03b80410cae151c1e281050b26080c705806d0ef202a405389c300aa1c1c1ec81ff03c637542e0842d085e08fc07c8de90212051c068c0e701a238e2084c2d7023a252207cc005043e13e40f78d5f04ed00ce03b803300da010405384ed09ea0c4c00286670a1a06b410b855b0a6612041148415113100ce03680770082164c1ec804100ee164c28a806d014e02a41228e0b0a8e0f144c280f90ef2001410b80331bd2042435b839c821303e405489c300aa096c0af87d1021100ce08982530065044e12d815f0fa2031413b410981ce041c068c2d7039a070460c8c931c960342073c2d70a9e10e43328295038a392c5eb404180ee01b405480a701ce15041e286570082276c17d81ff13b613843834107915e1b9445b4041808201b403b80e70a7e0f14130837901420154056c1290871010603680a700ee039c7058281049e15ac06a861f0a7e15041e2801904c2015402080ac81ab023c29c80d5042d02b605480a704120e7424d80ac80830d2c155839d06a210e40208953045625d2020c9cf12a21ff4020810881cf01b403b810713b6172432b801901520bec05380e703fe0e7c27a84ed0cce138432240e79c16006405485c905f6276c13089c30c3e0154289873b0f02383420588c301ce0ab400386e30c8a0afc23488b70d2e19d455487c6820f01dc14089c300da0c4c0838dfb01e20e7c23f855a80ef0d84089837900da270c1e7807710e2068c30f89c3000a01540468701082609ac4e9854e88271c4c046426b84ea09aa1cdc8ef08261f8a0d1c5d501fa387c26b871480ef01dc24e861f0b9a270c036811306c20f3c03b81a30e0e07941cd81b70b520aac0a3856e8737375436e8423085e2a8c479429588ee30c20d1c0a9014e175407e8e1f0346135c2b58295041101de1388361079e044c03680a9014e270c0028055011e37ec2a781a30c62071403b41a38736068a2c4c9c3094106ce4e182710941044e1b083cf06c20a24142806d1386147c07e8e1f0de60d440894129800a26540d9899106a619ea089c2890ad6195c705861f011a1c04089858902a204a22c4c2cb028d044e1308005011e23bc3f188f111da05ec5008dfb0b120c54089814710851c5614a856a86c3270c30f800506f21c041b08d368e2722dc3e78e111159102e205873a8e23113c1ab8579093d03c60d680f08e1b023c0ae44579c7210e214dc0fd0d3617542b588090be20a6c22b8e1e8e1302a430f853d05020bec00387078c8a1a821eec80112c624dc555896486ab0f741aa470584de2002062c00511ca1f8c13788988183031406081008e03023423687108dff18bc52846f589a623d2379c9db0fb51bbe2e085448dd716042c546638076060c3758dc48953298425486628cdf1004047866e8dd704f41af46e7811e37ea372c8bd025e20ca36fc55b0b251b766ea864502d207946db4439916a22dc3e7843911611b664b2894f045622ca364c1b7005238e2138c2710f9e22c41a0c2730119078e023820d03c6089a110c3410a1a088215ec2bd056e2562337c6430f3517762e485dc88ff120423f80f684d709ac3fc45ff8a2a0d5a156c53d0559035624080d4896b30fc6498d231a36342c2ff866f096912a653084a90712356a35ec5c103ed160e2e0858289331264110463b980a04c462b407799d630c403b8cfe8a6707a431d421f8ad601f410f8a0689f313e429988f704d21f9a35dcd3718b20e346ac43619d0e0d82359c46b10fd1a6602486988d6316742ca8542897b243c33340ad808e12f40d6820d01591a9e1bd8d508443170411046a5884e127a34bcd551a6a0c9c6a146778db2224c236883c882b260c20a4675907a237c46b812f1189199e28682188ccb336c670832719b1198e69f838b1a75191602380990d6103e675780f88c7706b421e461f869a01b229bc18b0c3e395a156c53706ae156a0b7c00508d222a43e688a51c1e2282069c16f01a5004e1898012851b0ab4146455f884a157a297c3130a5d137618984dc847b16d411e4125824a0f8225fc09b097d18de189867689c3081c331430386f213820c3c303030d18be2da8e28821305ec084462b8baa06b408146199a6a34e41c58c428c2f294c1f3461392f2254c15d885e85ff18645ca425785fe063c12b40fb86fe03ec69945f189ae049c35b4235879e08d41e845c392a6201413289388b531a9c2d3c8b7139e22c202bc0571281168622a83be8b37018c21f8455018e0f0a00dc811003619d4206456f86ca) (q (ReplayFast.packedGroup 6 0xa92020c2890082081c0d58085074a005c00080a1036206520d5c1ab051106de6968d4b064e3502020c49d008106ae0d58000808306dc143800113e20264189826106221d0c0cd8041003e126c1a587f5097906de00089f104c21d0c0cd80410367007c0d5c9d503b1066e6f481e50e4d0106020825903660da423386fe82eb2e145c7832716f9000600082070d9505361cb83ab06ed044e3948174813b0c9404e809f063d02260f281d900ae0ee203bca9d0511000600081131ac6051c245849b093a0d3c095831303e20b1412188bb09620c94029845f036e094c03b824301120e6413d86ec811309fc0d884d1011209fc15881b107520a6c157814c8113022c1ae86db14fe0abc2b68a9b01462e4a000c0890226051c24e834f025607c41cc88bb096206ac0004089869e044c0a3849d025607c445d84b1034e00060db84fd07a2022c36d8603055e066c30685e30112000403a83508227044c104417585521fd454b4113893a0794089817500ae09fc13d839882eb044c1ae801f0a8214fc1a782e111761cb43c082a282270eb40ba811303ca12740ef8243069e0e641a28325075222ec126823d0bb61c2c17082e703ea091405185e916e610c45b141f583ea119c2a8423d86aa0e0c134411383ca079c24d831304860d3c1cc8345064a22ec258824f0a66362c089836b06da0bcc2924175875a079424e81df03e206c40ec8279033a0edc1e8837906aa05d4177824482eb02341b2823d055a0ad40ba8e22876f022c1ae835501460234134846717290eb60f2849b093a11f418980570b9a007c1a78345117612c4192845f079a15cc26a893105050e661a7839911750eae256839e873335cc1214385906622dc45e8749115d05d60ba812f0a390e0e1168151020d0dfe1ea82a4855b21543df881b10bd0a8e15182ac83c7078c4f5417582ea10621b2c9330ff6206c4a243618a5220021aac79d0f2e1d9c2ec879086a716dc29640958e8602543664243944e0d3a089c32508be090c089414d89a20ac400d829b00de04ac36a814d15362e04051814c836f03640db435181462e3200cc1910416069c0f38018862f3464684431586e63aa4217855885f7253c4e7896285531ca43fa84dd0dd2084a12fc36f135a0aa4141409581ae036404a40bd85f6038423080bd04bd0b9e1738d1a80af0d9402b8e48860708f42d885bb13d9021e2cc808685f7003430442f980fe1152177c0dd0bd10ac63ca894f045e259201ecb3305c200f41968c5d0262302a157c3530896111c69f429b855e0a6c15842e79a2a335c685843119250b865bc8d09065a3482135c26b148d0b3e6ac83871a6d0ac63ea8ca0855f33043e98c9c855b258c42d83f7093a259a135c2ad070e09aa156c6a71a710a9625288d0852b165c14a42a385460fd41f9849d10c90a8e42f83f9093a25e214fc89107da2212121c2430ae50a6e1c3837b196d0a562ce85a3079908fe060823e82d305a413bcd73144d09ae1be8d2e84d321844be82b5128d099e53786231a520cac69f426387f220ea129c68707c610f2125c5b7109216dc295424596de028c5ed4233859e08cc1334241800a272210fc3c905de0f0a076c0ed0d1508761c28c25062e30ca10dc1650905078e1f889de838f077c0ddc8b7117a20cc2ec88ae836f035c2814129825238e20d9c2b1073220841578814808316f402041a388d624b20b7c7f50d360c742e7845b04b905a6258809f043504ee2d7813a825304a43fe82630ff104a613782691269046e00281cb1131044e6c58d7307760ef422e861482131f8c3ae8898820b030412040fb85460a940f584e281f301941f983ac808301044cb82b5136d008e011894e80ef14f411b807681e7310c628837b18ad039e2d28d0681ab10d435240d19a763a1c65f40ad86fe341203bc56701ed01ae2448498807b00f45f78135174501062de8876807b04dc0988c448077023c1ec403388463792014c08d04d60234456826d0f9d006606080248017002c0198039138601b400c8e0b0cae3abc05380a90cc606d401d80e1027a046c17d85970b920a1430b84e709861adc07982f8801700cc01c8077007a00cc01c806b015a00a41ca8593001500a601980391d5e01ac022802913860102056c9c3007a00cc01c806b008a0b8403680a70152195c01d81bb1d5e382c1bc80a10626015413082810a2a185c27380ac80ef195c070403d806600e47578271051201540db85890756035200dc01b081a0e2c07d4033806600f41e8806d00ee14fc3bc83c90cae0a6c29d805501a206dc06a40d182d215e406840d5916222b445b87cf1c722322068c19d1baa11644b48e8280ef01dc03680a9006600f41e885c905f61de44ed8e0b1d261c1c103808f062901de019803d07a23a4c30f80d1050215142d586d91386015403b88ad116e1f3c71c8a3680ef12a40e2807681a300cc01e83d11c163a4c1e4806d0152029c4e1861f01fa387c2b585f10baa092c130854101aa0d54106820905561b642548077038a169a03bc1c7182a0c9c609403d81a201dc01e806d01ce1c243bc40e781a201dc01e803313860154140841508ae0a0420a8513112a267426585011c7201a2068c9c3007a01dc03680330caa187c4ed89c30bd6145426d80a7000a015436c80d11172267420a8217113210e445888b7117a) (ReplayFast.packedGroup 6 0x3b647088f511de1dec07687e281df034c00581b9035a0d240478d6504f618dc11a81ce81a72174005834b00761fd437380991b3a19f44f982b2812f20040468273129d01fe0b68a5080db075c005402f805e3944110405d8fda083c0ae402b8362002c0e5401d8fc605ec2db850901de0074478802b074e1b1419581148057148c08489c90fc609b417488e0803b16dc3f1852301de0d343bd87e300b615341cd810905d22722006c423084e113c247800d00d2060c00e834f144e01b41cf83ab00561ca446e808280570e7c04f84b11c02053418d895d073e032c1d58219033a00ac130800500ba09e412f406d80d2123c0c1801d069e289c04f8497001a113c213842300fe1cf403681271c0204046ee82ed01170014160406d89620b6c036827904fe01bc407808a80db12c4036816904ee01ea036c03f00de01b404b407f84d601fc09281390e5101fe474896712ca1e5403f885a803b01a400e408b873e022c069418383060034034844f092e067c0eb836d008e151c002895d073e034a0c1c2f900d300342278069030a060c2a3836d00aa029c20782f5091a0e7c16d800506963804421839b02de0aa434b4183830601a42e4844f0d6207840ae85131c5e002c211829f0d9d060e034844f091e060c13c800b000a068c6aa8d371976073c16780dc83070a140a780b980aa060a034c0b900d20034227814f05120a0435881e1035e0b7415e40b980d200861a8800a801b003424b8021030210ac4f880a701c2002c0808143028a02e416a835f03d60892010c00d0042015400584fb04870ba40c1c005073500861b68021063d0386088800a801b003400ec48f027d0036247842503060d3c513809f0d261cb40068dc70e5100361218183089e044c04184e1001a00740a18101076a0382034c005089e151c034436d83ba046a160c1470582210a1b5c05904ea1f821aec00b02350d56077862c86a3074c01d433f867e16ec338433f91ae16d446c43258722390218fc00b1b3900867178aa68023004401080e080d32724034431599ce037463f43059902037467442ff9ad233e2152c4211c020b6a129c25305490be6036811a85df0dec7454221805e065a102c207011e081c102819104c602745134205869205520d9c3190781025e1cf8147058219dc35d8b9510021da402c883680bb01740e78b95172e22943e688a90ee2149c04b408b86ba022c10286da829f2a9c717834d0002088417c85830aba06cc177814e85f308841a68001154e38bc0d982ef04d106ce0d98221869a000455382f9090e15ec24b83130442023c29c42f9869a00045538e2f14310bce3fa86ce85df06043a1814485cf165c4d742c584f207640ce825e85830b045d2863a858330ec5f181331a39034e04680d30b5a23d2131c57f0af6098a15ec26906b90ad61ba8322856709a400f42af855e0fd41f98852815b0e2405642af92560fe442642a98c22130449142a7852a0f0a14fc34b063909a61348518834719fc37d81a2853716742ca87108493263c43383f11311073e0e782fe827304e40f7856307bd07d671081f483e707cc124428d81aa3a0a143c1a5117509a615e847a84c7121c1e6425f811a1f8c477881b11c1096e47a88ef108604bc47142598806101c20489bc84a70dfc13188da849f1254000424d8aee14c415340f1895e03c2122c3130ccd090e1608970847b064419f422580c617ea015c27f005507b60c881ec83fb113c2ac41f98c561a6a07cc30501f20a7a0fac92b12460fc442640418082109c1b941e383c6223c44b83e91111046608c81fd088104ee0af816505f1021e043823081b3070c09b8135173d004e37180d5002501fe09d8960804b01fc01240d791ea210c1fb88ee804b036406b802483c7078c1fb83eb13c9034e04688f50fc6210c47488e109a6034a0e1cc2319be04cc5e641b78436096a0cdc787124e08bc485414f851a250415988e4827f001437c411983f21102044c66d066901fe08c807e80833aa408e831480030004020800a810b179c68340418002074c04480850082022400081d31b5e16641ec40418002074c0448041010a060400080610199010602080890002074c042c2070d41010618980010112018c0a78085093a07c4104847d008214fc05480a702c6066c09f4041889e00040e9828304be08940ac80408337079402b413f832a155461d83891a0d04f609f813d0311053e00081d3029e081c3508692829f000410481e703a622ec189855f0936053c298834f00c60f6403080a9014e10fc2cf84650a1906566878d21064e34220a7c20903ce074c189819b0b32053c0318061015210fc6d781948337074c45d83d9069d003e00788fc832b00742d18209041e0f9c141417583a60f62044c08900010216042869900010216000800b03a60f640424089829e002a042c001069e0d1449e800a8083026418981d300c60184350828303ce0f9a000c0011b3a02241038041000202840f88195002e0e940428603033639942f085df038618740c5817483370e9422682af088e14fc69b4195840e044a044c49d00820224000874303e209844f8819b00ae0d7400f85410a7e02743c083a1075201bc1f084b505c2006c35981948113127404482088357183409b85e309d206da044c00113e20d2c04440418082367400041958a2e)))) (q (q (ReplayFast.packedGroup 6 0x3340c280991c5e002c05540d3858e00e405540cd929e02646ce80cd0272001c10940cd80160ba44ab859907b206741b040c7908605cc0b8877e81871c0c27e40bd81f2184403289cb07ee271a01bc389006d02ee0b28506816305e44bb40a18a1a37ea04ec27306e1026e27884eb01bd01762e584a701ca261c04d805c80db015c036826880f706c400581b8806f0e1c01b4001800212540008491011e30d461e8005069230fc5d081471872111419381f5055e188461b83d31c02191c3fa866d00f6395c6104001813a30d461e8005069e2e840a38c39067a01d4000884301420cd41f583ef0f0e249c116800501ba3042050cc3900ea001433085e50c1e009c5a38761036210a46084001987230d419e8c3d0002308c6088075000a11340e08089805e10a406e860507de022204ecc35000a02840038c21174230e40188e650bbe18740c5409585ca09a4045c2ab002d021e42a8935057624fa041c3c5112901b60f282a102c2043a034c2e30a1604b201ec33d0fe900b630c830f0712355a011c27d0015008628d81b2800f0d34003401f9d26087a00cc1d5036d004600880bc802f0d340038208802b04443a140078032005c00f81550046005400380210016151c0c881d7041a098c002801c8047005400c801708fa02640548dc7081e022a010c0170042006200fc017002a01a200cc019002e02646cd80ab02b2133c24b818105a6008c00f820d03d9008e00b80991b3600b200cc0190f36005c04c8023005b001c016809d023500b60a78280804700643cd8497002e001c043801f843206b40d286af0512046a00cc017002a01a40aa4017802a001c23e8207093a126c00b874306220d2c1278dc910e200640b785eb04ae13941cb826b00de008c0164019840e005c127849d000e21c43a18dc902da07940364017840e0054003800b00c6018400080a9014e05d4066854710e2067400b81630105005e0cf800a802b025424e80950032001404c8015000e028423e8191011e210c10c8497069600f43fa8643003e005c1d282670356104204ac007003202c40008094816305b40694095803222040f28015012a36040d2802b020d025600c80991b360794103801503ba01b602b83850252072200cc099000e11f40c8800b00c6018406180a901b201b40cf819d041a06a404a82070a06006443880c7093615cc01e82e70a8a02ea04ac00b0186026406c819f015201840318055000a005400380d5069602c407d80a9001602644f982db081e38ac08f809481f7064411f839b04b6080c07d40d9800204e44cf40c3818608340ba808e818711f40c880c3092e00f2061c00b0132086409c848d034a067400386ef0c8602ee0548099002a103c041409d800e05b204ac0a9013206440f583d7087e166c2b580c30176233a041c08d1b7e01f43df88550c66218203ec0d903862f540988c2e807b0a5429883ce802b005404c8095093a0604003847d007a15ec03e810101fa0f3c0d78881001609f42c94015812a127404e803d0af615fc1648083002a089c01d409d9b66026424e818108fa06444408dc701c2018c03081011af21a5416383b3078a190c141820d00d9025623e803d040e01f404c867d013235e40de8181032201540c481b51b9607ac16a8e2b048500f60c0847d1b8e02640c081910cfa079c005843f0176045a003c007089e02540aa81750079001e01e800b089e001c0d4823c800f001c01e800b03a621c4227809502aa018c0c884cb098e07940f3820d046e173429d85a1013a02d402b8084816b01840c080cc812b113c23e81910afa025421e80b5033a08344b440b5807a113c0c8847d012a10f40ba808f06110256227842f0afa15e40b5818e807b113c01e81550afa05f42bc847d0322023c184815d079a08f422d80fe807b127404a824f0056077400388710e863724129806f007a0b840938840812b093c01581dd000e21c43a1844f08fa064404a849d016a156c27681e5013215bc122845f003d02d62e6802b067e0de40f884db009e25ec138836f0b3e368c18a8dd10169063e04c824482fb064422785c108fa15e4298870c82eb000403640df813214ba048c17d065d00de6248091000a306c0e280370002318419683271696313462d89c303ae0c1c00d80dc806f05d406f81d71892318460d8037089a00140e281970c1a193c1938c4d18b60c1c62a82ef18bd037e06f8c611892270c3ee40df81be31820bac1c50ac2023c0c78175029d063e6248c1b006e113400281b1032e18143368091174e037462f8c4f00ea00bc1f78335067a0d3a06fc0df16950246048818f189902466248ba718b6071460d8c61000a024406e86070ba627dc1bc81c518c2306c22384b3183a114c72e846e838b31840e28c1a831f22ac62440df865a3122068c319112902d61e785d50056041c0d881d7033a02d418288cb0e8e034205ac1e30f8e02d423380df04921a3c0bd858f0495014e227805308be0c8c1d78321031e14ec1ab843d099212c44a141cf872a1fba05ac0b50d59068e36884ab1255060e473877b11c223c437088ea81933774064822282db053c0ee401d811a23bc00e88ea821f043c6e840f7889e1b0c11880f701e905a601c8d7c829b0d34000803a8273074c005412790660aec4584125879a0ad208ac0ef01a60426130834d000a) (q (ReplayFast.packedGroup 6 0x23a01bc3130a19000e0018068806b124424e80351b6604fa01ac181006a0c4c6b1814501c219f201ac2d10063023c016c0071bf5009e30c802d006e315a001c403080a009c0208885006210244df800306961ec40408923006a020c43a849d040e01945528537160d000e0388027080a100c0208885006210244df834b0f6202041a489dd045a037401a8a4d080a100c0208027110a00c40988133000616342c3805b00e62b4435185810d3e15d44f04073880a100c0138409137e16442c38349096e277202dc071006211140398b06804f026400280270812100c1a5895a804f010400184070806016c22780791086247c14d808307be009c26583630b02118c24f85130b920d5a03cc49d049e000c04d8379005601e204dce830f3213241ef4079806a01c401880dd00f22932013c03500622b2c0008875004e2b42041c035006204c409b8a6680b7100c0cd80410006136c2c6858708063804227849d069e0da402d809b13d2020c4cc409b9c020c4c00184070806026c117822b0f5e1ddc513809f063214bc265854a8137000c26d858d0b0e100c4c989b1010715c435f86350216077c394405b88061dac446822f10e5010601a800310d2113c0a382050e5100d601a80830006132c02d837310d20c4c03784cb023a113c04581fd1ac60c640204083806a016c0018e9907be1324741405b806a000c203840307260e541ef83e10b3a16540ab815f12fe09641a583490f5e276414d822f049e268a01ac0310812101420189bf006a0d2c1a489dd0006113c20284030f6217f420389d7072a362c4c48409137e1d44412805b02ee277c276808301a215cc18d823d124625744ff81fb13f100d62028403080e275c00185fd0062026c6c58b0316221a7401a409b880a100c20489bf0006073c1a583490f622774002822f1246269c3c5806e806b2ac44188629006902661a4886881170e4c26582de80f32a140138a7c80e32b9c4288030808304341a34031806228c201ac4c5016e0a42018ca3d006a000c0188a1f148a29041bd8a3b099618041938a34806b00d40188a1f0006399c1d48a35064e291201ac409080a101c51d80ab0c8e19b43348359083e0ccc51c403180061024202803106f228c401a8a39147a0e3c51d835b0cd6197c32d864d0666106c1854031948a00c451a8327146100c651e8a41080e100c51883890d6a191c334835b14760ea44e2402780ea1024202868100f1000e001808b004e00c40598a3100e2296457188310cba197c0208adb06fa20d2020c391017e01045698ae70656026a020c3910c020ea4057842f086a109c21d831d0686059c1e34003816600c40458449000601cc1bc8381070e026458a80bf01822bdc30083a9085e10ec191804101c5030619485ef142d000e059803100e2009c0458a1f00060e1c5204003948210242028407080602ac323864d0ca619b43348685066a0ccc41a83fb0006107451d8569060202bc51a40b38062022c56f8449108a01cc51e40ab9d16288a018c071004e022c51c8ad714be2c1c202840307960e1c323864d0cd21a1441a83fd15fe04ac0558aef0652283c0b48030815702ac1c383cb0c8e19a441a8aff0ad22c0c057c601075210bc2fa80d480e3009c0458405080601c40578ad7071a0302057c08b004e01c4069844301660364069844300e202cc0664079880a100c4174071881210142018a3114720e346c88a410c8e1934313866d0d0a01e419a833307fa28a40388471026a07bc517828b052602bc51540d3948a037c202840301a62b5c060cd91160e030432640df871a03661c58ae281a703342248072819b1014201883108ea2b8a060c133067502ce1c680728157101420183cb070e192a039c8310cb21882013c073049e022c0138ab903e22b5c41880b30cc1009e039824f004e07c4055808a80631124018830b0c8e19b44188b0281571124018830b0c8e19b44188abf0062112418586470ca219b43078831015629f2039c1f1004e28c41278a2d148a073406e8a22804f022c0398a3106f22b8c1c5837d14b2009c56d40b38c1e29dc055c44b03820882013c0bf03e22b5c03a88310cc21794013809b8bde2822039c1f1070e0e0404c8b1f14822c540188b0700e620c45528661040e183c542841115a101ce2048073066e19842f28e55004e04ac0b48a1681330e1c1c68a668117022c04c8a1a81172bac0458a8b161a2cac52488310cda191c48982ef006e2c6c4278b2481172bec0458aea81332bac1968b2e81170c9c5974015819a022c04c8015001619f404d80ab069a1d0c0598705018208ac41140c1818208ac0a589fc819b026400a800b0cfa026c055834d04560b94411826f10fd030611589cc81370054459408b869a02ac00a8005123208ac44f4015802a02ac189808b000a00ec48b81a5139e23ec13287ea81170b9437e808b055612fc04d88e90572259a04dc18101321a0c33e80c1087d022e42d82b711d100560458014812f0ffc0b3401581320c4c04b8181002a034c6bc4097819a069c0d48097013202ac172831301b2018c09c809b002e037c16b409b81361bbc749854681bf1b1c0f281230b2636f42b940d9812e02ac172816d01361d0c00b82d703ca36f474140cd81560b94066826105f5025e05582e5012e0bea066c09907b22a4c10940ab929e) (ReplayFast.packedGroup 6 0xc4c1ae81dd03ae01c40b5843d000a023c14c802711d1005e00b8025069200a400b80ab00720094015c1550e5100a61ae8017004a00a401782f48053005c012802f05ee16640ad8017004a0d2c245849b092a05fc10c80219ae61cb40fc8d8a802f108c2168433013a00ac00b835d092a0d2c219842f084600bc17a82f702b2056c2cb8021003a010c22f825d0051010e086817e805f081c394402b80721b8c211860b02ae07741a6890d04a2010c00282a500b1005e1ae849506ba1e2c1a7801705560afc0158384804b00941ae8495069e002c6cd804d0d9d00960028043004a00e407a82110c6d009601c802503ba02ac3e4802f1c0215640ab811d05b60bd2017c1d7008e25741cf805f005d00963e480ab00720774246806300c20d34371834b0642001c0c680a7000a1a5c0fa805f004a16ca055c0390019010e021844f0a8d010e715815b0ef20c4c2e4803903ba027423c84850bfe0d5c3878513068e00140c140398916126c01c8313013900e63c5849b093a12540f881dd00721f240eb8047015606841a7859505e2018c0538121081e010a055c1dd00721e2c24d849d03e20d2c03880cf12de0a8c017405980e2010e067896f017a00ba01cc1dd05ee16642cb82f502b60564438849b09161254021817f0072190410480ab033a1cb422f823d077e01641238360813b172404e40ab849e12741bc80270186051c127849d004e0de43cc80f312020ec40734071801e01c2033c5c91031010e0338043069d024e1eb809303fd028e0038112814336fc01d409d8a62152204dc6c904e102664c58265105101fe001807e81031704040404986260282022c1790139008e05683168013002c04d83130072002c130895d008a01241928009006a093c04c8485091e0a9c00283cf004603b2040c4f1049900be62b8d5719721aa469a401d879e00ba008c08d000a23bc00280110d721a4452887e28023001413080af014600740088842803b1e9c4724011815e023c00a8283034a085414380b3000a0984055841702b60584008814105aa0a4c498801c8023005420b81a50626001429a808106a61414008803903b1028e2db8015015e0a0c14380b30156105c130800512221fdc41682ab04d20014018878d0fee056c0b083130282032c29a856509fa020405183d1181102ce0188eb2815f005405582610062001413c80af092223d2057c56901d902ae01880a5802a0266045827f00ff0234002807f0ef5022e018813e811300140cd401790e2000e04480170156026405285af0116022413082bf011a119c4a285530696256c2518003127209e418f40ab9c5e022c03d88b6814b0224045840112f10266045834d12e9022e0448401069a098404c830301160234403880b08ce0d2c00b87ff057e0c7c25187fb04f2154c00187f881170224200834d01320c0c1308017057e0b2c046808b149e119c317409981121fc415f85dd04f638bc200834d0132202c3df812f0ff502660bd808b125e1a342f98099014a04bc45e85d7127d029642a85d71065026645785d71265022e4308947025e25f2044c005011238bc03d88988113022400582790171022600282c50029020637a88e880870124021405d8af2017201ec1111b9100ee0178015010200140d88ce718fe2f4c679803d19f100be63f81f1082a339c18a8bd319e633e417f844d005e0e2401d408183ae02240058b6a80770e1c09b803b19fa022c66e403d810200f425040898ba233ea03fc005002a23c43f182e902ee238203ac4d9028d017e0d186d3122d000631e8000807730c4612832d00762d1202ec57d02b900ee00581b1007501660818256807730a46078005173e01d46178c25089a10a406e802f0c0a181c1bc837b043a01f41f7866d0ba630ac22785811cae0ce47278c1f083a30c429182071072055200ac03b096621740058d9d002900ee0028899000a00ec47880050fc6005403d808d069a00143bd846d002a172c03d808f00b20b0c11c81db121a261c0df845d04aa26a42904059800a23d400a807b000a00742d6805904ea00142e58d71108601ec047839b11de035c28f833100fe0dac02e8d9f0d1a1a2426f815301d203ac0ce88ed0c3619e405283db030e074201dc01500f6001402f8843006a00ec12880ef0509017e044834900be022404c80151d66045204cc0150256243424882da8113017c42e40158112005402fc34d007700144784015802a08ac2b04015800a242c002889d015e05ec2dd892f0d1a17cc062809901120054057803b0dce082c005800500be19f414788428133001444e80ab015e02641e28355120d02be044834d000a1f9c3e6822b0fe502ae144835c81330224005803b06960bca044c005136901ee0d8800b00f609ec0e5407b811206c413b807a80bb0174360408980560c4c12781b1022a19243378eb280a3125413082510482098418985c700a210d4213821103ed014624a808904c212e401a85c70c6e14440cc814302b6051c12885c70a2205740288d948113098404c8088813739c40eb4099869a025e0eb8e7103b9022624a800b04c2046a041c497090e025a040c44d00ea022203cc89509961aaa021c043068d01ce14c83d080e300e44ae813d01b501a61e18345017501960468365052e0ab42ec820080b7064c2b580a701520f5c0824041802e))) (q (ReplayFast.packedGroup 5 0x41584033862615ca018c0010dd900be189855a805b0c4c2984029800219ca013c001069d00760008782802300044ae4007892a001c0088005000612842488017101a014434b884303ea04dc70082d90109001e00380030016075c1a68009090a06a425d84b90626000c2478637042207dc03940198af205aa008c04313ee0062003c003092a0db2000c00100060044188802f000e00c41388129013610dc4ea802d10da03c436f40078006004401c4001804e0f247498003003a1de40038011069a00ec01e828d0dc60c443a1820307ca000426782d500520324034400180221d0c6e4803300de09a4000403d80061bbc047805c807712740168027003a001c00180110b261e6418881130dad00e60518232805f000c0174027800600440ee80268067372405e8118803b000c1a683d1007600740128270803b000c1e8803b000e00741a68024806300446ce402f80220772014c07505b9007e01886f08033000c0eb40118006006405380070022164c10b4019800e000c2288003000e002c00c801d90c636fa00cc019003a00c400580030f92273c155803d093a025200ec805003200c400580030f920d2c02a834d02f20d0400e801f005224e405885f30c7e00bc175804513cd00be00582ab007a127430940298696000c01880190682007400f800b0f9201542df89cf146e0aac01e849d010d00661a689550006001c00588630031007e0b7800b00c217ac2ea80fd046a016a00cc7fd1b7e01544a985bb15d100460178029089e002c00187c9000e0184031834b006614043cc84c9002214ec1e4813b003d0046017844f005200cc280850f0992002c031806100061f24482818d06960c840038059003238bc05380a900f2024c0084033805e113c00384ed0091004616b8057032a19942e1801103e60fac1fb8098805f00a4227800b00061f24003806100c6029c05484fd006626b44bd84cb06960164190840f019e0f3c09d82a68033002c00187c9000e018c28a821b0032133402d4029805213c42758007009100a601484f709de029c005852f006100a600584ff0006113c2c0857d0f9205240208038802321643df826510a9000e001849500061244008810900050046014827d0021000e001824f0149000e0148003029e074c0a64003849e00a41a8805f0626121c017800300ed017e12780f680b3018403180e1014e02d42d981bd0449010e24a801480730174027402f8af20202010c0211175009e00580a30d9d005e00b802704fe00a61278014804f00942488017000612541308005002a09e40764025802e093c03f8017802e127424b84870dd6162c24685c50af6) (q (ReplayFast.packedGroup 4 0x24166836f0c7217b43c581510042044c0ef82070b0a02340ce806500fa0ab2011c00300120b343c5802303ba072c0184023800e009c0058001001e002c2dc8a268013001c007849d0b9a009c004800b0006289c45d84b1060e013c024801b073a00e2007c02d0042000c0eb800b060e1cb422f8053103200cc173800303ae1fd40cf872b03ba003c11d4021800e004651380268017002c016800303ba000c0cf800f0006002c2a38367000e009c0eb80470022005c245800303ae22e401d8547000e06a43948033005e081c2658039028e01b401180f28017001c01280030142126c010800b0006067a010c00302de067c001848b004100c600a803103be07940dd4031802a125402d402d8006016401f8015006213b427a8037045200242e48493005900c600380310096016401f8007002a0b342e482fd120a056c02188b909260e8a021c2290962284c021404b80b200fc005853b045212c400381a1006100b645c8549009607a4016400b80161b3a02dc729004d01660038027002a1ca42ca8009040e0bda01fc0090b26080c00a878b059a05442e4807b007e071c0254009800e00c2000c0010011015e000808880a30c4c04140498002025a022c001018d010e000869280830c4c092403d86261af2007c001001d00ee189806a8073) (ReplayFast.packedGroup 3 0x24003800f00060084002801503ae1cb4000800b0a8e019c183829d0036007a005c7f5000e113c01540018006005400381dd0002005c0454005804200140048007001e1b8c04f804c800b00240078005000e0034009400580220024003800511e20084001800b03ae0c1c186800f00aa000407a801b073a245c00e80911235004600181dd0015003e001800b03ba002400380030016075c2438497001e00d4008804700aa0014478808f061a11cc02085c50052015c022832e801f002c00185c103ae125c2438051003200f2005c0150013002c0118003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20880 : (runProg 6 (evenMask 217) (s20880,get4 s20880 0) p20880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h104 h112 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s20880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1088 24),Z5972,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2401,(R (R Z7023 u70 70) u110 110),Z2401,Z2401⟩,Z3465⟩,⟨⟨Z261,Z5176,Z261,Z261⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6212 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2744 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3742⟩,⟨⟨Z579,Z5352,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6608 u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3016 u90 90),(R Z7684 u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4224⟩,⟨⟨(R u79 Z786 79),Z5595,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2144,(R (R Z6844 u98 98) u110 110),Z2144,Z2144⟩,(R u118 Z3221 118),Z4791⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5011 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1195 24),(R Z6032 u70 70),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2524 49),Z7071,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3525⟩,⟨⟨Z353,Z5202,Z353,Z353⟩,⟨(R Z1494 u95 95),(R Z6312 u98 98),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2806,(R (R Z7256 u82 82) u98 98),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R u79 Z657 79),Z5406,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R (R Z6676 u44 44) u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3068,(R (R Z7727 u110 110) u116 116),Z3068,Z3068⟩,(R (R Z4404 u26 26) u90 90)⟩,⟨⟨(R Z940 u23 23),Z5735,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2189,(R Z6890 u70 70),Z2189,Z2189⟩,(R u127 Z3255 127),Z4846⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5072,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1286 u90 90),(R (R Z6087 u70 70) u110 110),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2541,(R Z7131 u98 98),Z2541,Z2541⟩,Z3618⟩,⟨⟨(R u65 Z446 65),Z5245,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,(R Z6476 u44 44),Z1529,Z1529⟩,⟨(R u49 Z2921 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩,⟨⟨(R Z718 u70 70),(R (R Z5521 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z2002 u40 40),(R (R Z6728 u70 70) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3116,(R (R Z7772 u101 101) u110 110),Z3116,Z3116⟩,Z4628⟩,⟨⟨(R u24 Z981 24),(R Z5832 u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2240,(R Z6934 u70 70),Z2240,Z2240⟩,(R u127 Z3291 127),(R Z4908 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z5112 u26 26) u90 90),Z173,Z173⟩,⟨Z1394,(R Z6140 u101 101),Z1394,Z1394⟩,⟨(R Z2645 u116 116),(R Z7171 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3670⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6552 u44 44) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2977,(R Z7640 u116 116),Z2977,Z2977⟩,(R Z4058 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z5567 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2109,(R Z6790 u116 116),Z2109,Z2109⟩,(R u127 Z3163 127),(R Z4735 u76 76)⟩,⟨⟨(R Z1046 u23 23),(R Z5865 u112 112),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6986 u70 70),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,Z3375,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5991 u98 98),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7030 u44 44) u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3491⟩,⟨⟨(R Z272 u38 38),Z5185,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z6224 u82 82) u116 116),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u118 Z2788 118),(R Z7239 u82 82),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3758⟩,⟨⟨(R Z590 u44 44),Z5368,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6616 u101 101) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3024 63),(R (R Z7693 u98 98) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4272⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2154,(R Z6853 u116 116),Z2154,Z2154⟩,(R u63 Z3237 63),Z4796⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5050 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1199 24),(R Z6043 u70 70),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u113 Z2528 113),(R Z7110 u101 101),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3555⟩,⟨⟨(R u104 Z397 104),Z5206,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1499 u95 95),(R Z6412 u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 Z2846 127),(R (R Z7262 u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨Z669,(R Z5413 u112 112),Z669,Z669⟩,⟨(R u36 Z1822 36),(R (R Z6692 u110 110) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3086,(R Z7740 u98 98),Z3086,Z3086⟩,(R (R Z4414 u26 26) u90 90)⟩,⟨⟨(R u87 Z950 87),Z5744,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2217,(R (R Z6901 u70 70) u82 82),Z2217,Z2217⟩,(R u127 (R Z3263 u95 95) 127),Z4856⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1366,(R Z6099 u70 70),Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z7136 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3633⟩,⟨⟨(R u65 Z452 65),(R Z5264 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1536,(R Z6496 u98 98),Z1536,Z1536⟩,⟨(R u113 Z2943 113),(R (R Z7359 u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5530 u26 26) u90 90),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6744 u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3122 u116 116),(R (R (R Z7808 u44 44) u101 101) u110 110),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4660 u112 112)⟩,⟨⟨Z986,Z5845,Z986,Z986⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6961 u70 70) u98 98),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u127 Z3297 127),(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5124,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1402,(R Z6156 u110 110),Z1402,Z1402⟩,⟨Z2665,(R (R Z7183 u44 44) u82 82),Z2665,Z2665⟩,Z3697⟩,⟨⟨(R u15 Z513 15),(R (R Z5333 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u24 Z1621 24),(R (R Z6560 u98 98) u116 116),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2991 u26 26),(R (R Z7648 u98 98) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z755 79),(R (R Z5574 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2119,Z6820,Z2119,Z2119⟩,Z3177,Z4761⟩,⟨⟨(R u87 Z1053 87),(R Z5870 u112 112),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2351,(R (R Z6992 u70 70) u98 98),Z2351,Z2351⟩,Z3412,(R Z4944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4989 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1174 87),(R Z6000 u101 101),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7042 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3498⟩,⟨⟨(R u15 Z315 15),(R Z5189 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1471,Z6248,Z1471,Z1471⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z7244 u82 82) u110 110),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3762⟩,⟨⟨(R u15 Z621 15),Z5372,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1771 36),(R Z6655 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z3049 127),(R Z7702 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4292⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5650,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2166,(R Z6870 u110 110),Z2166,Z2166⟩,(R u63 Z3244 63),(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5057,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R (R Z6063 u70 70) u98 98),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R u113 Z2532 113),(R Z7115 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3579⟩,⟨⟨(R u1 Z415 1),(R (R Z5224 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R Z6431 u44 44),Z1504,Z1504⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7278 u44 44) u82 82),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3854⟩,⟨⟨Z688,Z5417,Z688,Z688⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6708 u116 116),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7755 u98 98) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4428⟩,⟨⟨Z970,(R Z5749 u112 112),Z970,Z970⟩,⟨Z2224,(R (R (R Z6907 u70 70) u82 82) u98 98),Z2224,Z2224⟩,(R u63 Z3267 63),(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5086,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z6112,Z1376,Z1376⟩,⟨(R u49 Z2597 49),(R Z7158 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨Z472,(R Z5294 u112 112),Z472,Z472⟩,⟨Z1546,(R Z6519 u110 110),Z1546,Z1546⟩,⟨(R u113 Z2953 113),(R Z7444 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z5536 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,(R Z6753 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z7836 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4694 u112 112)⟩,⟨⟨Z994,(R Z5849 u112 112),Z994,Z994⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6973 u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3318,(R Z4924 u76 76)⟩⟩,⟨⟨⟨Z194,Z5143,Z194,Z194⟩,⟨Z1412,(R Z6184 u82 82),Z1412,Z1412⟩,⟨Z2700,(R (R Z7198 u82 82) u110 110),Z2700,Z2700⟩,Z3706⟩,⟨⟨(R u15 Z525 15),(R (R Z5337 u26 26) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1648,(R Z6572 u101 101),Z1648,Z1648⟩,⟨Z3002,(R Z7657 u116 116),Z3002,Z3002⟩,Z4128⟩,⟨⟨(R u15 Z760 15),(R (R Z5579 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2131,Z6830,Z2131,Z2131⟩,(R Z3199 u54 54),Z4768⟩,⟨⟨Z1076,Z5902,Z1076,Z1076⟩,⟨Z2358,(R (R (R Z6998 u70 70) u98 98) u116 116),Z2358,Z2358⟩,Z3432,(R (R Z4948 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5006 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z6016 u110 110),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7050 u82 82) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3505⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z5194 u26 26) u90 90),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1482,(R Z6276 u44 44),Z1482,Z1482⟩,⟨(R u118 Z2797 118),(R (R Z7251 u82 82) u98 98),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3771⟩,⟨⟨(R u79 Z646 79),Z5400,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z6664 u116 116),Z1808,Z1808⟩,⟨(R u127 Z3057 127),(R Z7719 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4380 u26 26) u90 90)⟩,⟨⟨(R Z888 u26 26),(R Z5702 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6880 u110 110),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,(R u127 Z3250 127),(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5068,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1260 u26 26),(R (R Z6071 u70 70) u101 101),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2537 113),(R Z7120 u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R u65 Z434 65),(R (R Z5232 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,(R Z6455 u98 98),Z1515,Z1515⟩,⟨(R u118 (R u104 Z2888 104) 118),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3863⟩,⟨⟨Z694,(R (R (R Z5517 u26 26) u90 90) u112 112),Z694,Z694⟩,⟨(R Z1896 u38 38),(R (R Z6721 u70 70) u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3107,(R (R Z7762 u44 44) u98 98),Z3107,Z3107⟩,Z4464⟩,⟨⟨(R u24 Z976 24),Z5818,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2235,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2235,Z2235⟩,(R u63 Z3271 63),Z4902⟩⟩,⟨⟨⟨Z158,(R (R Z5104 u26 26) u90 90),Z158,Z158⟩,⟨(R Z1389 u95 95),(R Z6131 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z7164 u44 44) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3661⟩,⟨⟨Z503,(R Z5308 u112 112),Z503,Z503⟩,⟨Z1550,(R (R Z6540 u98 98) u101 101),Z1550,Z1550⟩,⟨Z2961,(R Z7633 u98 98),Z2961,Z2961⟩,Z4020⟩,⟨⟨(R u79 Z743 79),(R (R Z5541 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2104,(R (R Z6761 u82 82) u116 116),Z2104,Z2104⟩,⟨(R u127 Z3152 127),(R (R Z7847 u44 44) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4720 u112 112)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5857 u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2318,(R Z6981 u70 70),Z2318,Z2318⟩,Z3324,(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5147,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1425,(R (R Z6196 u82 82) u98 98),Z1425,Z1425⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7227 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3733⟩,⟨⟨(R u79 Z555 79),Z5344,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1655 u95 95),(R Z6588 u110 110),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z3012,(R (R Z7678 u44 44) u110 110),Z3012,Z3012⟩,Z4180⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2136,(R Z6835 u110 110),Z2136,Z2136⟩,(R u118 Z3208 118),Z4781⟩,⟨⟨Z1081,(R Z5963 u82 82),Z1081,Z1081⟩,⟨Z2367,(R (R Z7006 u70 70) u116 116),Z2367,Z2367⟩,Z3452,(R (R (R Z4966 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1090 24),Z5980,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7024 u70 70) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3467⟩,⟨⟨(R Z269 u38 38),Z5177,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6216 u44 44) u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u118 Z2781 118),(R (R Z7235 u82 82) u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3745⟩,⟨⟨(R Z587 u44 44),Z5365,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6611 u44 44) u101 101),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3017 u90 90),(R Z7688 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4232⟩,⟨⟨(R u79 Z787 79),(R Z5604 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2145,(R Z6847 u98 98),Z2145,Z2145⟩,(R Z3226 u110 110),Z4792⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5039 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1196 24),(R (R Z6035 u70 70) u82 82),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3545⟩,⟨⟨(R u24 Z365 24),Z5203,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1495 u95 95),(R Z6332 u44 44),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 Z2814 63),(R Z7259 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3827⟩,⟨⟨(R u79 Z658 79),(R Z5408 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),(R (R Z6680 u44 44) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3071,(R Z7731 u116 116),Z3071,Z3071⟩,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨Z941,(R Z5739 u112 112),Z941,Z941⟩,⟨(R Z2211 u44 44),(R (R Z6891 u70 70) u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3257 127),Z4847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5074 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R (R Z6088 u70 70) u110 110),Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R (R Z7132 u44 44) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩,⟨⟨(R u65 Z447 65),Z5247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,(R Z6484 u116 116),Z1530,Z1530⟩,⟨(R u49 Z2930 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3875⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5525 u26 26) u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u104 Z2009 104),(R Z6730 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3118 u116 116),(R (R Z7787 u44 44) u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4653⟩,⟨⟨(R u24 Z982 24),Z5838,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2241,(R Z6935 u70 70),Z2241,Z2241⟩,(R u127 Z3292 127),(R Z4909 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5113 u26 26) u90 90),Z179,Z179⟩,⟨Z1399,Z6148,Z1399,Z1399⟩,⟨(R u36 Z2653 36),(R Z7176 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3680⟩,⟨⟨(R Z510 u90 90),(R (R Z5328 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6555 u98 98) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2986,(R Z7643 u98 98),Z2986,Z2986⟩,(R Z4060 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,Z6807,Z2110,Z2110⟩,(R u127 Z3164 127),(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨Z1048,Z5867,Z1048,Z1048⟩,⟨(R Z2344 u110 110),(R (R Z6987 u44 44) u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3378,(R (R (R Z4938 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1167 87),(R Z5992 u98 98),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7031 u70 70) u110 110) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3493⟩,⟨⟨(R Z273 u38 38),Z5186,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1447,(R Z6231 u82 82),Z1447,Z1447⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z7240 u82 82) u101 101),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3759⟩,⟨⟨(R Z591 u44 44),(R Z5369 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1737 u38 38),(R (R Z6620 u101 101) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z7694 u98 98) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4282⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5646,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2155,Z6855,Z2155,Z2155⟩,(R u63 Z3238 63),Z4797⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5052 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1200 24),(R Z6051 u70 70),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2529 113),Z7112,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3559⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5207,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1500,Z6416,Z1500,Z1500⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7264 u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3832⟩,⟨⟨Z671,(R Z5414 u112 112),Z671,Z671⟩,⟨(R u36 Z1828 36),(R Z6699 u110 110),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z3092 u44 44),(R (R (R Z7743 u44 44) u98 98) u101 101),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u87 Z960 87),Z5746,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2218,(R (R Z6902 u70 70) u82 82),Z2218,Z2218⟩,Z3264,Z4857⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5083,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1367,(R Z6100 u70 70),Z1367,Z1367⟩,⟨(R u49 Z2550 49),(R Z7140 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3635⟩,⟨⟨Z459,Z5265,Z459,Z459⟩,⟨Z1540,(R Z6503 u101 101),Z1540,Z1540⟩,⟨(R u113 Z2946 113),(R (R Z7374 u101 101) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R u15 Z727 15),(R (R Z5531 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6747,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3123 u116 116),(R (R (R Z7812 u101 101) u110 110) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4664⟩,⟨⟨(R u24 Z987 24),Z5846,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6968 u70 70) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u127 Z3299 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5134 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1403,(R Z6160 u116 116),Z1403,Z1403⟩,⟨(R u36 Z2666 36),(R (R Z7185 u82 82) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3701⟩,⟨⟨(R u15 Z517 15),(R (R Z5334 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1629,(R Z6567 u98 98),Z1629,Z1629⟩,⟨Z2992,(R (R Z7649 u98 98) u116 116),Z2992,Z2992⟩,(R Z4112 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5575 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2121,(R Z6824 u44 44),Z2121,Z2121⟩,Z3189,(R Z4764 u112 112)⟩,⟨⟨(R u87 Z1063 87),(R Z5871 u112 112),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2352,(R (R Z6995 u70 70) u98 98),Z2352,Z2352⟩,Z3417,(R Z4945 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4991 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6008,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7043 u82 82) u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3500⟩,⟨⟨(R u15 Z318 15),Z5190,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1478,(R Z6256 u98 98),Z1478,Z1478⟩,⟨(R u118 Z2794 118),(R (R Z7245 u82 82) u116 116),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3763⟩,⟨⟨(R u15 Z622 15),(R Z5393 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1772 36),(R Z6656 u44 44),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z3050 127),(R (R Z7707 u44 44) u101 101),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4304⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5659 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2172,(R (R Z6874 u44 44) u110 110),Z2172,Z2172⟩,(R u63 Z3247 63),(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5059 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R (R Z6064 u70 70) u98 98),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u113 Z2533 113),Z7117,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3581⟩,⟨⟨(R u1 Z421 1),(R (R Z5228 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1508,(R Z6432 u44 44),Z1508,Z1508⟩,⟨Z2859,(R (R Z7279 u82 82) u110 110),Z2859,Z2859⟩,Z3858⟩,⟨⟨Z689,(R (R Z5509 u26 26) u90 90),Z689,Z689⟩,⟨(R Z1892 u38 38),(R Z6713 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3097 u44 44),(R Z7758 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4440⟩,⟨⟨(R u24 Z971 24),Z5750,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2225,(R (R Z6908 u70 70) u82 82),Z2225,Z2225⟩,(R u63 Z3268 63),(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5087,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z6120,Z1381,Z1381⟩,⟨(R u49 Z2598 49),(R Z7159 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R Z483 u26 26),Z5297,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1547 u90 90),(R Z6535 u98 98),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2955 113),(R (R Z7450 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3984⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2084,(R (R Z6754 u82 82) u98 98),Z2084,Z2084⟩,⟨(R u63 Z3128 63),(R Z7839 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4700⟩,⟨⟨Z1004,Z5851,Z1004,Z1004⟩,⟨Z2295,(R (R Z6977 u44 44) u70 70),Z2295,Z2295⟩,Z3320,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5144 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R Z6188 u82 82),Z1413,Z1413⟩,⟨(R u49 Z2717 49),(R (R Z7217 u82 82) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3716⟩,⟨⟨(R u15 Z531 15),(R (R Z5338 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1651,Z6580,Z1651,Z1651⟩,⟨Z3003,(R (R Z7662 u44 44) u101 101),Z3003,Z3003⟩,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u15 Z761 15),(R (R Z5580 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2133,(R Z6831 u101 101),Z2133,Z2133⟩,Z3200,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u24 Z1077 24),(R Z5942 u116 116),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2360,(R (R Z7000 u70 70) u98 98),Z2360,Z2360⟩,Z3434,(R Z4949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5008 u76 76) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6027,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u49 Z2510 49),(R Z7052 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3510⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z5195,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1490,(R Z6280 u110 110),Z1490,Z1490⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R (R Z7252 u44 44) u82 82) u98 98),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3774⟩,⟨⟨(R u79 Z647 79),Z5401,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z6671,Z1809,Z1809⟩,⟨(R u127 Z3061 127),(R Z7720 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),(R Z5704 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2185 u110 110),(R Z6882 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3251 127),(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5069 u112 112),Z88,Z88⟩,⟨(R Z1282 u90 90),(R Z6079 u70 70),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2538 113),(R Z7123 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨(R u65 Z437 65),(R (R Z5233 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R Z6456 u98 98),Z1516,Z1516⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3866⟩,⟨⟨Z695,(R (R Z5518 u26 26) u90 90),Z695,Z695⟩,⟨Z1897,(R Z6722 u70 70),Z1897,Z1897⟩,⟨Z3109,(R (R (R Z7763 u98 98) u110 110) u116 116),Z3109,Z3109⟩,Z4544⟩,⟨⟨(R u24 Z977 24),(R Z5819 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2236,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2236,Z2236⟩,(R u63 Z3272 63),Z4903⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5108 u26 26) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1390 u95 95),(R Z6132 u98 98),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2634 113),(R Z7166 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5309 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1551 u90 90),(R Z6547 u98 98),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2965,Z7634,Z2965,Z2965⟩,Z4024⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2105,(R Z6776 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3153 127),(R (R Z7850 u110 110) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4724⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5860,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2319,(R (R Z6982 u70 70) u98 98),Z2319,Z2319⟩,Z3326,(R (R Z4933 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5173,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1427,(R Z6200 u82 82),Z1427,Z1427⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7228 u82 82) u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3735⟩,⟨⟨(R u79 Z556 79),Z5345,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1656 u88 88) u95 95),Z6599,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R Z3013 u90 90),(R (R Z7679 u44 44) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4190⟩,⟨⟨(R u15 Z765 15),(R (R Z5584 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2141,(R Z6836 u116 116),Z2141,Z2141⟩,(R u118 Z3212 118),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z5964 u82 82),Z1082,Z1082⟩,⟨(R Z2369 u38 38),(R Z7008 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3458,(R (R (R Z4967 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,Z5984,Z1093,Z1093⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3488⟩,⟨⟨(R Z270 u38 38),(R Z5183 u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6219 u82 82) u110 110),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z7237 u82 82),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3746⟩,⟨⟨(R Z588 u44 44),Z5366,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6612 u44 44) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3018,(R Z7691 u98 98),Z3018,Z3018⟩,Z4244⟩,⟨⟨(R u79 Z792 79),Z5605,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2146,(R Z6848 u101 101),Z2146,Z2146⟩,(R u63 Z3233 63),Z4793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5047 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1197 24),(R (R Z6036 u70 70) u82 82),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u113 Z2526 113),(R Z7108 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3547⟩,⟨⟨(R Z375 u40 40),(R Z5204 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1496 u95 95),(R Z6335 u110 110),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 Z2820 63),(R (R Z7260 u44 44) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3828⟩,⟨⟨(R u79 Z659 79),Z5411,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R Z6687 u44 44),Z1817,Z1817⟩,⟨Z3075,(R (R Z7736 u44 44) u98 98),Z3075,Z3075⟩,(R (R Z4412 u26 26) u90 90)⟩,⟨⟨(R u87 Z948 87),Z5741,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2212 u44 44),(R (R Z6896 u44 44) u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3258 127),Z4852⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5075,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,(R (R Z6091 u70 70) u116 116),Z1343,Z1343⟩,⟨(R u49 Z2544 49),(R (R Z7133 u98 98) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨(R u65 Z449 65),Z5255,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1534,Z6492,Z1534,Z1534⟩,⟨(R u49 Z2932 49),(R Z7338 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u104 Z2010 104),Z6736,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3119 u116 116),(R (R Z7788 u44 44) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4656⟩,⟨⟨(R u24 Z983 24),(R Z5839 u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2271,(R (R Z6942 u70 70) u110 110),Z2271,Z2271⟩,(R u127 Z3294 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5114 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1400,(R Z6152 u44 44),Z1400,Z1400⟩,⟨(R u36 Z2661 36),(R (R Z7178 u82 82) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3683⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5329 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1606,(R (R Z6556 u98 98) u110 110),Z1606,Z1606⟩,⟨(R Z2989 u26 26),(R Z7646 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z5569 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,Z6818,Z2112,Z2112⟩,(R u127 Z3166 127),(R Z4740 u76 76)⟩,⟨⟨(R u87 Z1051 87),Z5868,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R Z6988 u70 70) u110 110),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,Z3380,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4980 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1168 87),Z5996,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7033 u70 70) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3495⟩,⟨⟨Z300,(R Z5187 u112 112),Z300,Z300⟩,⟨Z1454,(R Z6232 u82 82),Z1454,Z1454⟩,⟨(R u118 Z2790 118),(R Z7242 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3760⟩,⟨⟨Z618,Z5370,Z618,Z618⟩,⟨Z1765,(R Z6627 u101 101),Z1765,Z1765⟩,⟨(R u63 Z3037 63),(R Z7700 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4284⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5647 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2156,(R (R Z6858 u44 44) u101 101),Z2156,Z2156⟩,(R u63 Z3239 63),Z4798⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5053 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1201 24),(R Z6055 u70 70),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2530 113),(R Z7113 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨Z406,(R (R Z5222 u26 26) u90 90),Z406,Z406⟩,⟨Z1502,(R Z6420 u101 101),Z1502,Z1502⟩,⟨(R u127 Z2849 127),(R (R (R Z7267 u44 44) u82 82) u101 101),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨Z678,Z5415,Z678,Z678⟩,⟨(R u36 Z1834 36),(R Z6700 u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z3094 u44 44),(R (R (R Z7744 u98 98) u101 101) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4416 u26 26) u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5747 u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2219,(R (R Z6905 u70 70) u82 82),Z2219,Z2219⟩,(R u63 Z3265 63),Z4886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5084 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R Z6103 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2551 49),Z7144,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3637⟩,⟨⟨Z460,Z5266,Z460,Z460⟩,⟨Z1541,(R Z6504 u101 101),Z1541,Z1541⟩,⟨(R u113 Z2947 113),(R (R Z7389 u44 44) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩,⟨⟨(R u15 Z728 15),(R (R Z5534 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6748 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3125 63),(R (R Z7833 u44 44) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4672⟩,⟨⟨(R u24 Z988 24),(R Z5847 u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6971 u70 70),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R Z3316 u112 112),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5135,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1404,Z6168,Z1404,Z1404⟩,⟨(R u36 Z2667 36),(R Z7190 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3703⟩,⟨⟨(R u15 Z518 15),(R (R Z5335 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1644,(R Z6568 u98 98),Z1644,Z1644⟩,⟨Z2994,(R Z7651 u98 98),Z2994,Z2994⟩,(R Z4116 u76 76)⟩,⟨⟨Z758,(R (R (R Z5577 u26 26) u90 90) u112 112),Z758,Z758⟩,⟨Z2125,(R Z6826 u116 116),Z2125,Z2125⟩,Z3196,Z4765⟩,⟨⟨(R u87 Z1064 87),Z5872,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2354,(R (R (R Z6996 u44 44) u70 70) u98 98),Z2354,Z2354⟩,Z3418,(R Z4946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5001 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z6012 u44 44),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R Z2477 u44 44),(R Z7044 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3501⟩,⟨⟨(R u79 Z328 79),Z5191,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1479,(R Z6264 u101 101),Z1479,Z1479⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z7247 u82 82),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3764⟩,⟨⟨(R u15 Z634 15),Z5398,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z6659 u110 110),Z1783,Z1783⟩,⟨(R u127 Z3051 127),(R (R Z7709 u101 101) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),Z5660,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2178,(R (R Z6875 u44 44) u116 116),Z2178,Z2178⟩,(R u127 Z3248 127),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z6067 u70 70),Z1235,Z1235⟩,⟨(R u113 Z2534 113),(R Z7118 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R u1 Z424 1),(R (R Z5229 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1510,(R Z6440 u116 116),Z1510,Z1510⟩,⟨(R u24 Z2866 24),(R (R Z7280 u82 82) u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3860⟩,⟨⟨Z690,(R (R Z5510 u26 26) u90 90),Z690,Z690⟩,⟨(R Z1893 u38 38),(R (R Z6714 u70 70) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3100,(R (R (R Z7759 u44 44) u98 98) u110 110),Z3100,Z3100⟩,Z4452⟩,⟨⟨Z974,Z5751,Z974,Z974⟩,⟨Z2230,(R (R Z6911 u70 70) u82 82),Z2230,Z2230⟩,(R u63 Z3269 63),(R Z4899 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5102 u26 26) u90 90),Z141,Z141⟩,⟨Z1382,Z6127,Z1382,Z1382⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3654⟩,⟨⟨(R Z484 u26 26),(R Z5303 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1548 u90 90),(R Z6536 u98 98),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2956 113),(R Z7458 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z5539 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2095,(R Z6755 u82 82),Z2095,Z2095⟩,⟨(R u63 Z3140 63),(R (R (R Z7843 u44 44) u110 110) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4712 u112 112)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5852,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2300,(R (R Z6978 u70 70) u110 110),Z2300,Z2300⟩,Z3322,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5145,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1414,(R Z6192 u82 82),Z1414,Z1414⟩,⟨(R u49 Z2719 49),(R Z7218 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3718⟩,⟨⟨(R u79 Z550 79),(R (R Z5339 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z6584 u44 44),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨Z3005,(R Z7673 u44 44),Z3005,Z3005⟩,Z4164⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2134,Z6833,Z2134,Z2134⟩,(R Z3201 u54 54),Z4773⟩,⟨⟨(R u24 Z1078 24),(R Z5956 u70 70),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2361,(R (R Z7004 u44 44) u70 70),Z2361,Z2361⟩,Z3436,(R Z4950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5009 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1193 24),Z6028,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u49 Z2514 49),Z7067,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3517⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z5197,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1491,(R Z6284 u116 116),Z1491,Z1491⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3794⟩,⟨⟨(R u79 Z648 79),Z5402,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),Z6672,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3062 127),(R (R Z7723 u44 44) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4396 u26 26) u90 90)⟩,⟨⟨Z917,Z5706,Z917,Z917⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z6884 u70 70) u82 82),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R u127 Z3253 127),(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5070,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1283 u90 90),(R (R Z6083 u44 44) u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2539 113),(R Z7124 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3615⟩,⟨⟨(R u65 Z440 65),(R (R Z5234 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1520,Z6460,Z1520,Z1520⟩,⟨Z2912,(R (R Z7286 u44 44) u82 82),Z2912,Z2912⟩,Z3868⟩,⟨⟨Z703,(R (R Z5519 u26 26) u90 90),Z703,Z703⟩,⟨Z1977,(R (R Z6726 u44 44) u70 70),Z1977,Z1977⟩,⟨Z3110,(R (R Z7765 u98 98) u110 110),Z3110,Z3110⟩,Z4548⟩,⟨⟨Z979,(R Z5824 u112 112),Z979,Z979⟩,⟨Z2237,(R (R Z6916 u70 70) u82 82),Z2237,Z2237⟩,(R u63 Z3273 63),(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5110 u26 26) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1392 u95 95),Z6136,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z7167 u110 110) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩,⟨⟨(R Z507 u76 76),Z5310,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1552 u90 90),(R Z6548 u98 98),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2966,(R Z7638 u44 44),Z2966,Z2966⟩,Z4028⟩,⟨⟨(R u79 Z746 79),(R (R Z5564 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2107,(R Z6783 u98 98),Z2107,Z2107⟩,(R u127 Z3154 127),Z4732⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5863 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2340,(R Z6983 u70 70),Z2340,Z2340⟩,Z3327,(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5174 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1429,(R (R Z6203 u82 82) u101 101),Z1429,Z1429⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7229 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3737⟩,⟨⟨(R u79 Z557 79),Z5346,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1657 u88 88) u95 95),Z6600,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R Z3014 u90 90),(R Z7681 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4192⟩,⟨⟨(R u15 Z767 15),(R (R Z5585 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,(R (R Z6840 u98 98) u101 101),Z2142,Z2142⟩,(R u118 Z3214 118),Z4786⟩,⟨⟨Z1084,Z5968,Z1084,Z1084⟩,⟨(R Z2370 u38 38),(R (R (R Z7013 u70 70) u101 101) u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3460,(R (R (R Z4968 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u118 Z1111 118),Z5988,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3489⟩,⟨⟨(R Z271 u38 38),Z5184,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1445 u76 76),(R (R Z6220 u82 82) u110 110),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z7238 u82 82) u98 98),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3756⟩,⟨⟨(R Z589 u44 44),Z5367,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6615 u101 101) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z3023 63),(R (R Z7692 u44 44) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5606,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2153,(R Z6851 u44 44),Z2153,Z2153⟩,(R u63 Z3235 63),(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5049 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1198 24),(R Z6040 u70 70),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u113 Z2527 113),Z7109,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u104 Z386 104),Z5205,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1497 u95 95),Z6348,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z7261 u82 82) u110 110),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3829⟩,⟨⟨(R u79 Z660 79),(R Z5412 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1821 36),(R Z6688 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3082,(R (R Z7737 u98 98) u110 110),Z3082,Z3082⟩,(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u87 Z949 87),(R Z5743 u112 112),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z2214 u44 44),(R Z6900 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3260 127),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5077,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1364,(R (R Z6092 u70 70) u116 116),Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632⟩,⟨⟨(R u65 Z450 65),Z5263,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1535,(R Z6495 u98 98),Z1535,Z1535⟩,⟨(R u113 Z2940 113),(R Z7340 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5529 u26 26) u90 90),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z2029 u101 101),Z6737,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z3121 u116 116),(R Z7795 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4657 u112 112)⟩,⟨⟨Z985,(R Z5843 u112 112),Z985,Z985⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6960 u70 70),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u127 Z3295 127),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5123 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1401,(R Z6155 u110 110),Z1401,Z1401⟩,⟨(R u36 Z2664 36),(R (R Z7180 u82 82) u101 101),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3686⟩,⟨⟨Z512,(R (R Z5332 u26 26) u90 90),Z512,Z512⟩,⟨(R u24 Z1617 24),(R (R Z6559 u98 98) u116 116),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2990 u26 26),(R (R Z7647 u44 44) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z753 79),(R (R Z5571 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R Z6819 u98 98),Z2115,Z2115⟩,Z3175,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u87 Z1052 87),(R Z5869 u112 112),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2349,(R (R Z6989 u70 70) u116 116),Z2349,Z2349⟩,Z3395,(R Z4941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4988 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1171 87),(R Z5999 u101 101),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7041 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3496⟩,⟨⟨(R u15 Z309 15),(R Z5188 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1468,Z6244,Z1468,Z1468⟩,⟨(R u118 (R u102 Z2791 102) 118),(R (R Z7243 u44 44) u82 82),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3761⟩,⟨⟨(R u15 Z619 15),Z5371,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1770 36),(R Z6628 u101 101),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z3045 127),(R Z7701 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4288⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5649 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2165,(R (R Z6860 u101 101) u116 116),Z2165,Z2165⟩,(R u63 Z3241 63),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5054 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1202 24),(R Z6059 u70 70),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2531 113),(R Z7114 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3575⟩,⟨⟨(R u1 Z414 1),(R (R Z5223 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,Z6428,Z1503,Z1503⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R (R Z7269 u82 82) u101 101) u116 116),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3847⟩,⟨⟨Z680,Z5416,Z680,Z680⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6707 u116 116),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z3095 u44 44),(R (R Z7754 u44 44) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4420 u26 26) u90 90)⟩,⟨⟨Z967,(R Z5748 u112 112),Z967,Z967⟩,⟨Z2223,(R (R Z6906 u70 70) u82 82),Z2223,Z2223⟩,(R u63 Z3266 63),(R Z4890 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5085,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,(R Z6104 u82 82),Z1375,Z1375⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7151 u101 101),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3639⟩,⟨⟨Z463,Z5267,Z463,Z463⟩,⟨Z1542,Z6512,Z1542,Z1542⟩,⟨(R u113 Z2952 113),(R Z7440 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3884⟩,⟨⟨(R u15 Z731 15),(R (R Z5535 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6752 u82 82),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z3126 63),(R (R Z7834 u44 44) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4684⟩,⟨⟨(R u24 Z989 24),(R Z5848 u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6972 u70 70) u98 98),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3317,(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5136,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1411,(R Z6172 u82 82),Z1411,Z1411⟩,⟨Z2669,(R Z7191 u82 82),Z2669,Z2669⟩,Z3704⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5336 u26 26) u90 90) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1645,(R Z6571 u101 101),Z1645,Z1645⟩,⟨Z2997,(R Z7655 u44 44),Z2997,Z2997⟩,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z759 15),(R (R Z5578 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2130,(R Z6829 u98 98),Z2130,Z2130⟩,(R Z3198 u54 54),Z4766⟩,⟨⟨Z1074,(R Z5886 u82 82),Z1074,Z1074⟩,⟨Z2355,(R (R (R Z6997 u70 70) u98 98) u110 110),Z2355,Z2355⟩,Z3420,(R Z4947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5004 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z6015 u110 110),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2478 u40 40),(R Z7047 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3503⟩,⟨⟨(R u79 Z331 79),Z5192,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1481,Z6272,Z1481,Z1481⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R Z7248 u82 82) u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3765⟩,⟨⟨(R u79 Z645 79),(R Z5399 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R Z6660 u110 110),Z1791,Z1791⟩,⟨(R u127 Z3056 127),(R Z7718 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4376 u26 26) u90 90)⟩,⟨⟨Z887,Z5661,Z887,Z887⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6877 u44 44),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,(R u127 Z3249 127),(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5066,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1259 u26 26),(R Z6068 u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2535 113),Z7119,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,Z6448,Z1514,Z1514⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7282 u82 82),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3861⟩,⟨⟨Z691,(R (R Z5514 u26 26) u90 90),Z691,Z691⟩,⟨(R Z1894 u38 38),(R Z6720 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3101,(R (R (R Z7760 u44 44) u98 98) u116 116),Z3101,Z3101⟩,Z4460⟩,⟨⟨(R u24 Z975 24),Z5752,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2231,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2231,Z2231⟩,(R u63 Z3270 63),Z4901⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z5103 u26 26) u90 90),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1388 u95 95),Z6128,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z7163 u44 44) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3656⟩,⟨⟨Z492,(R Z5307 u112 112),Z492,Z492⟩,⟨(R Z1549 u90 90),(R (R Z6539 u98 98) u101 101),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2958 113),(R Z7585 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4000⟩,⟨⟨(R u79 Z742 79),(R (R Z5540 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2096,(R (R Z6759 u44 44) u82 82),Z2096,Z2096⟩,⟨(R u127 Z3151 127),(R (R Z7845 u44 44) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4716 u112 112)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5853 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2301,(R (R Z6979 u70 70) u116 116),Z2301,Z2301⟩,Z3323,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5146,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1420 u26 26),(R (R Z6195 u82 82) u98 98),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2724 u54 54),(R (R Z7224 u82 82) u116 116),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3719⟩,⟨⟨(R u79 Z551 79),Z5341,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z6587 u110 110),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨Z3008,Z7677,Z3008,Z3008⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,(R Z6834 u44 44),Z2135,Z2135⟩,(R Z3203 u54 54),(R Z4780 u112 112)⟩,⟨⟨(R u24 Z1079 24),Z5960,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2364,(R (R Z7005 u70 70) u110 110),Z2364,Z2364⟩,Z3437,(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5010 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1194 24),(R Z6031 u70 70),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u49 Z2518 49),Z7070,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3524⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z5201,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1493,Z6292,Z1493,Z1493⟩,⟨(R u118 Z2801 118),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3808⟩,⟨⟨(R u79 Z656 79),(R Z5404 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R (R Z6675 u44 44) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z3063 127),(R (R Z7724 u44 44) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R Z939 u23 23),Z5707,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6889 u70 70),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,(R u127 Z3254 127),Z4827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5071,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1285 u90 90),(R (R Z6084 u44 44) u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2540 113),(R Z7125 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616⟩,⟨⟨(R u65 Z441 65),Z5236,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1528,(R Z6463 u101 101),Z1528,Z1528⟩,⟨(R u49 Z2920 49),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3873⟩,⟨⟨Z709,(R (R Z5520 u26 26) u90 90),Z709,Z709⟩,⟨(R Z2001 u40 40),(R (R Z6727 u70 70) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3113,(R (R Z7767 u98 98) u116 116),Z3113,Z3113⟩,Z4624⟩,⟨⟨Z980,(R Z5828 u112 112),Z980,Z980⟩,⟨Z2238,(R (R Z6929 u70 70) u116 116),Z2238,Z2238⟩,(R u63 Z3274 63),(R (R (R Z4907 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1393 u95 95),(R Z6139 u101 101),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2636 113),(R Z7169 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5311,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6551 u44 44) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2976,(R Z7639 u110 110),Z2976,Z2976⟩,(R Z4056 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R Z5566 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2108,Z6784,Z2108,Z2108⟩,(R u127 Z3162 127),(R Z4734 u76 76)⟩,⟨⟨Z1023,(R Z5864 u112 112),Z1023,Z1023⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z6984 u70 70) u101 101),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,Z3372,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5175,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1438,(R (R Z6204 u82 82) u101 101),Z1438,Z1438⟩,⟨(R u113 Z2739 113),(R (R Z7233 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨(R Z562 u76 76),Z5350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6607 u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3015 u90 90),(R (R Z7682 u110 110) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z5586 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2143,(R (R Z6843 u44 44) u98 98),Z2143,Z2143⟩,(R u118 Z3218 118),Z4788⟩,⟨⟨(R u24 Z1087 24),Z5971,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2373 u38 38),(R (R Z7022 u44 44) u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3463,(R (R (R Z4971 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20880 ok20880)
