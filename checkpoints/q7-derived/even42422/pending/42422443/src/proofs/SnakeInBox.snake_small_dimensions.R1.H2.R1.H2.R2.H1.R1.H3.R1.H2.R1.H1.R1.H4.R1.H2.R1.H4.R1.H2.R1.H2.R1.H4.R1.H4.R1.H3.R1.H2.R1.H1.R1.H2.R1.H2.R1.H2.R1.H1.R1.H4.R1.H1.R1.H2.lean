import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 111063962566726) (lf 57349)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 1564767) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194345) (lf 7453313345080875483148) (lf 16175194345) (lf 16175194345))) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 9298239960631389061144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 122608700391460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440295481) (lf 11408850980) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1225005488064806924) (lf 95661135872035) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1024061) (lf 837765193303277614) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 93462515286058) (lf 1056887) (lf 1056887))) (node (node (lf 84122774184073) (lf 1080987068958376032) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291233316286277107722) (lf 9298113878533520130106) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 7453151213295266594824) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 127555295051826) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3293523) (lf 129756465823826) (lf 1335435)) (node (lf 8486285992611741450374) (lf 783718704340123672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045589) (lf 909832137216704520) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 8117513225325939146764) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 136350717116470) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556749) (lf 122606687060006) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315284712) (lf 12348489764) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422773267) (lf 1116988373153112110) (lf 3422773267) (lf 3422773267)) (node (lf 1630403) (lf 9150512897748741242926) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1062958370959122502) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 101159096746032) (lf 2056415) (lf 2056415))) (node (node (lf 745499) (lf 8855121781696298680336) (lf 745499) (lf 745499)) (node (lf 59929625468997) (lf 1008922871206674508) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 990866690986606600) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 111063023042616) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 8855220865286147522584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098995421161226388) (lf 105012756086796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 81367887380500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957195) (lf 83567984533528) (lf 1140957195) (lf 1140957195)) (node (lf 11437233557518980268054) (lf 954876381975183438) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778331) (lf 111057050353712) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 990902974870536228) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677893637) (lf 1080966176089964602) (lf 1677893637) (lf 1677893637)) (node (lf 12027736550504854511682) (lf 116553870311478) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 990907373118521426) (lf 15638257831) (lf 15638257831)) (node (lf 1056889) (lf 129749620326448) (lf 1056889) (lf 1056889))) (node (node (lf 1279072875734843404) (lf 783705505100316688) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 16040714439) (lf 8043735292514105196622) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 111059801817096) (lf 16980484325) (lf 16980484325)) (node (lf 3244337) (lf 1062957271447273532) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 15839084684) (lf 1008889885857775640) (lf 15839084684) (lf 15839084684)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147495) (lf 111060607123476) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956875) (lf 116559507521603) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487963) (lf 1080983768611553370) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 114852565098911132447113276) (lf 11140464678) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838659603) (lf 138551552344140) (lf 5838659603) (lf 5838659603)) (node (lf 1908935) (lf 1117015860944044086) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 16376127604) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 990907372917112880) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 8264979093723850162192) (lf 1826971) (lf 1826971)) (node (lf 63227757764691) (lf 9150593983432754987092) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 909804095509135372) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 8117459212916736180292) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 127556637229126) (lf 155655)) (node (lf 1315106069256880132) (lf 8265105194513416765456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929188018558074372242) (lf 105012487553032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952553) (lf 882782497342455820) (lf 17248952553) (lf 17248952553))) (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 7583703087) (lf 927837192024866862) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057755) (lf 122609103093796) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 107756703318052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956877) (lf 95668450983982) (lf 9731956877) (lf 9731956877)) (node (lf 8657543217) (lf 9150422825756193669166) (lf 8657543217) (lf 8657543217)) (node (lf 1990819) (lf 1062957271447494724) (lf 1990819) (lf 1990819)) (node (lf 1007727) (lf 97867943788586) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349909) (lf 1135043456478969976) (lf 101715631349909) (lf 101715631349909)) (node (lf 129207314768011) (lf 9298167921729048674362) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960491) (lf 9002677715489687502856) (lf 7449960491) (lf 7449960491)) (node (lf 3375389) (lf 909828284765143096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 129757136912476) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 927833892416241688) (lf 128105521160359) (lf 128105521160359)) (node (lf 134705007206611) (lf 12818907144) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 107212047826960) (lf 5033517067) (lf 5033517067)) (node (lf 16443138197) (lf 963872586113663034) (lf 16443138197) (lf 16443138197)) (node (lf 105181121531399715726983244) (lf 93464864096298) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153058410315186360) (lf 107756703416356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013707411) (lf 13086851126) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 9150539919346505515054) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 13557555274) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 12348489776) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 92368640851984) (lf 12550627467) (lf 12550627467)) (node (lf 12249124504285601153092) (lf 1008923970718318668) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722712141) (lf 101164197019656) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326245) (lf 120958627840056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 927825091356966936) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672278) (lf 12818939916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 7231925398996240449556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887797105876965343236) (lf 1134996726496591896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 1117005968560816206) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1826864) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 14764703780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876947) (lf 1135009369000796218) (lf 10268876947) (lf 10268876947)) (node (lf 98531217821735768159698950) (lf 136347495530550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1062964973599031378) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 990899676335603760) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 8855220860888101011472) (lf 778267) (lf 778267)) (node (lf 1843407) (lf 9298113889528636407886) (lf 1843407) (lf 1843407)) (node (lf 7584211047) (lf 127552476479496) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 13556596796) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349391) (lf 7822347312344609701912) (lf 26941189349391) (lf 26941189349391)) (node (lf 104576584825608357357895706) (lf 990873288258060308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986896951) (lf 8117513229723985657876) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222795) (lf 119859855032410) (lf 11745222795) (lf 11745222795)) (node (lf 11585104750433446281242) (lf 1117015864165466208) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942147) (lf 1062954527768805432) (lf 942147) (lf 942147)) (node (lf 139105067180253) (lf 882796790993616934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 1080977173353726030) (lf 14429659287) (lf 14429659287)) (node (lf 1613961) (lf 963872580610654266) (lf 1613961) (lf 1613961)) (node (lf 15638257833) (lf 1062970465587028060) (lf 15638257833) (lf 15638257833)) (node (lf 3211529) (lf 16375513136) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 927820693310636048) (lf 1564815) (lf 1564815)) (node (lf 102157552558725185994768402) (lf 9298276022413756923988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 7231871351402665394188) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 8117513256112264724548) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 115462277578826) (lf 1138821)) (node (lf 10847144907794593103878) (lf 9150566924451595370512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995625029) (lf 105012487651336) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 8117450174931155845132) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1116988376374771758) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 778276) (lf 6241869901) (lf 6241869901)) (node (lf 13872528070710125199416) (lf 120952453464100) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10805715085) (lf 1008901980485435427) (lf 10805715085) (lf 10805715085)) (node (lf 175930450870328) (lf 963865983540887598) (lf 175930450870328) (lf 175930450870328)) (node (lf 7315726437) (lf 909835989198389318) (lf 7315726437) (lf 7315726437)) (node (lf 14093889000144529899614) (lf 882798990016872490) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 720660063086346376) (lf 684626311821590544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1053962173196812426) (lf 954876376337989708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 9127100424) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 1044936275599523896) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 134156257230956) (lf 2483101701)) (node (lf 127555698237606) (lf 1080956279747117080) (lf 127555698237606) (lf 127555698237606)) (node (lf 134704470319253) (lf 990866691188293640) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 81367081975828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 1116982327450206224) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077972) (lf 1135009371954053178) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103322218709) (lf 945849386612178986) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615723) (lf 909834881834975268) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013756563) (lf 131952334995510) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 1004423676739420234) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9445859000902036996286) (lf 1098979471933243440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6241624091) (lf 954855489643642896) (lf 6241624091) (lf 6241624091)) (node (lf 12249124504285601103884) (lf 1135026961187029068) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 9127297032) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309863) (lf 8560280143281303289912) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 837753098675372056) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164759) (lf 860280997248581652) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114389) (lf 990873288056471572) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171471) (lf 102265857007674) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 1080980470076670036) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922204) (lf 891817741525762098) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366109) (lf 1044956066809085988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108257235077) (lf 119859854393420) (lf 117108257235077) (lf 117108257235077)) (node (lf 15503909063) (lf 1117005965339246646) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 14764728412) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018081) (lf 945864778902454320) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 79169937915920) (lf 1319067) (lf 1319067)) (node (lf 16174932113) (lf 8855446074954330406990) (lf 16174932113) (lf 16174932113)) (node (lf 7449731119) (lf 666609713886167052) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 990907372917112892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328842871013457958) (lf 8265096191712208519192) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 138003542139083) (lf 105014769303588) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130803) (lf 129752305074196) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 131952670539843) (lf 13892968591) (lf 13892968591)) (node (lf 855786745484361882) (lf 1135043456814514296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1564732) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 107763280150566) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 1080980466318344227) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 1116994970222952506) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1099008064269221996) (lf 16712016101) (lf 16712016101)) (node (lf 3326221) (lf 101167015591986) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 1008885487811264528) (lf 15100813465) (lf 15100813465)) (node (lf 120410953392339) (lf 9298167939321234718810) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 882782497342357516) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 129755526299716) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 134153975529546) (lf 1138823)) (node (lf 127004935774343) (lf 9298167898639304491024) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734814781461) (lf 882810539452432392) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 111060070252556) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (node (lf 11289920815357025861650) (lf 116559507521590) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321749) (lf 127556167467044) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 11945787428) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 1080959575597277230) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 1116988373153185838) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 14966898758) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 129753781469226) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635262088) (lf 7822104113566684741648) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 42336231399437) (lf 1080977167783411788) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 828737101985349640) (lf 16040943819) (lf 16040943819)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237576) (lf 783709903146827800) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470204565) (lf 1098983321566609416) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250566740) (lf 7231871355800711905300) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624369291) (lf 783715955561054232) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 123156577386572) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944788) (lf 105015306240048) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599027) (lf 1062957271447273508) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 102259682132003) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 9298239972726016966702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 14094426194) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 115454224334896) (lf 8658067553) (lf 8658067553))) (node (node (lf 6241624077) (lf 1116985076229275664) (lf 6241624077) (lf 6241624077)) (node (lf 12322920488879339913230) (lf 1117024657037197388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177963) (lf 107761266884616) (lf 16175177963) (lf 16175177963)) (node (lf 3309867) (lf 909834881834975292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 1392780) (lf 927825091357147160) (lf 1392780) (lf 1392780)) (node (lf 1108007568553951382) (lf 105013293056020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 8117450179329202356244) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301739535) (lf 11274911811) (lf 5301739535) (lf 5301739535)) (node (lf 136901614182553) (lf 1008923975550238806) (lf 136901614182553) (lf 136901614182553)) (node (lf 17248821469) (lf 14966734898) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672658419804) (lf 1099008059235991588) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 131954482479180) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 1135023662652096566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551800420) (lf 15571083368) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3187075) (lf 990902974870536240) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 1080943082922754064) (lf 1826977) (lf 1826977)) (node (lf 16175079569) (lf 8265123246295321624660) (lf 16175079569) (lf 16175079569)) (node (lf 16175194287) (lf 8707529812508821061644) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 16375513148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496369373188) (lf 3342709) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384971431) (lf 9150566928849641881624) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 105015306240036) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 91263491948580) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854093) (lf 138549740404771) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227823600260169882) (lf 1008901980485500974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 909834889686761540) (lf 1925351) (lf 1925351)) (node (lf 1153060609606910172) (lf 9002956955159259398182) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428896601853558792) (lf 1080983770423492698) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 50032947060747) (lf 9150512904345811009594) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803241) (lf 7231754255613330292744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522833) (lf 108863597101106) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 120410819158163) (lf 9298240000213807661152) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323209264) (lf 1098955282677366796) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3162439) (lf 9003002007648207601732) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 8117477228414757322822) (lf 90117)) (node (lf 1466531) (lf 8855391997673941401616) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 860264503768612872) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303419347177) (lf 101164465455116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731907719) (lf 3473785) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 9298275989428408090648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 108864469516324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 1098971775351734308) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1225005488064806920) (lf 95662008352814) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1564859) (lf 7822257252446690033710) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 14966882372) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 882798990016774186) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462613) (lf 1117015865977405536) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255283307) (lf 7748299118475156291592) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 129754318340146) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3342675) (lf 134154512400466) (lf 1597579)) (node (lf 1035920284480454790) (lf 92369177722904) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327135043605) (lf 945860934235734024) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 120955675049996) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 107213659176976) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 138549740404790) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820749) (lf 12819152934) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812360888) (lf 990893079265738788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570453523) (lf 1116999921649516590) (lf 5570453523) (lf 5570453523)) (node (lf 1663171) (lf 9298086850338686091310) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1098987173548294214) (lf 6778560549) (lf 6778560549)) (node (lf 2056383) (lf 882806686598234160) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 9150269686876188377104) (lf 6107389979) (lf 6107389979)) (node (lf 51132458639373) (lf 1080980466318344268) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 97865662087176) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227941) (lf 8117477220718175928376) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 9150368770466037219352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9003002017000365523092) (lf 76972189777932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 882786895388868628) (lf 16980549875) (lf 16980549875))) (node (node (lf 42332338626571) (lf 1080971123154092056) (lf 42332338626571) (lf 42332338626571)) (node (lf 11437512781245968695334) (lf 981897979739455566) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 778327) (lf 115461539381296) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 1044946171204288548) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704458261) (lf 1080971125435793466) (lf 5704458261) (lf 5704458261)) (node (lf 12027664488512300269574) (lf 119852807847990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 1004423677276291154) (lf 16040911047) (lf 16040911047)) (node (lf 8657969249) (lf 134148203708464) (lf 8657969249) (lf 8657969249))) (node (node (lf 1279072875734794252) (lf 7822203192758487072784) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 13893165199) (lf 8265096221399022469198) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399416036) (lf 115457848393736) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 1098986069003108412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 1933452) (lf 1080947480969445400) (lf 1933452) (lf 1933452)) (node (lf 67626206978131) (lf 12819005460) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147479) (lf 8117477200926966628372) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 116561320149076) (lf 9731956871) (lf 9731956871)) (node (lf 67624059232307) (lf 1117012565630582874) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 12819300408) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 801731997163995174) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 954876383787122766) (lf 5838921751) (lf 5838921751)) (node (lf 1630345) (lf 1117024657037197366) (lf 1630345) (lf 1630345)) (node (lf 132506789404841) (lf 16375513183) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293443) (lf 14764703792) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 8855274904083629555728) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 9298167936022699835476) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 9395535884) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 111063828348996) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 129755660517446) (lf 155659)) (node (lf 1315106069256880132) (lf 8855401004873196158992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206032956583854226) (lf 74773166325768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 9395732492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 954858789789138990) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321755) (lf 115461539381284) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710259515448) (lf 108856349163556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956873) (lf 107214061273134) (lf 9731956873) (lf 9731956873)) (node (lf 8657510449) (lf 9297996778346138517550) (lf 8657510449) (lf 8657510449)) (node (lf 1597603) (lf 1062972120760156228) (lf 1597603) (lf 1597603)) (node (lf 1007711) (lf 828755793951522858) (lf 1007711) (lf 1007711))) (node (node (lf 101715094446217) (lf 1135043458626453624) (lf 101715094446217) (lf 101715094446217)) (node (lf 1053962173398212802) (lf 9150666026733141884986) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 74770012209160) (lf 8255266891) (lf 8255266891)) (node (lf 3391773) (lf 945857082320977976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3424599) (lf 134155183489116) (lf 1089541)) (node (lf 128104447402121) (lf 954855490180513816) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785941) (lf 9127583752) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 8560280119092047478796) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 107212048007184) (lf 9597722763) (lf 9597722763)) (node (lf 16443187349) (lf 1008908582387449914) (lf 16443187349) (lf 16443187349)) (node (lf 123709890978005) (lf 882810541734133802) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410180968632) (lf 108856349261860) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161191059) (lf 113262784528438) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565911115702338) (lf 9298113871936450363438) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443613413) (lf 13556768842) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 990893079265738800) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 837761899331797008) (lf 14698111115) (lf 14698111115)) (node (lf 12249052438445024641036) (lf 1008926169741606988) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 8117396129536604045320) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 954846689523843096) (lf 12550758539) (lf 12550758539)) (node (lf 12618104422856248573974) (lf 9396019212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 97866467393556) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940491) (lf 95668787241006) (lf 9731940491) (lf 9731940491)) (node (lf 3825655833) (lf 1135020367070330958) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 120959097602096) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 15570108452) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108257235091) (lf 113262784528460) (lf 117108257235091) (lf 117108257235091)) (node (lf 14430101703) (lf 138546787221558) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 1044942872669356080) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 188431) (lf 188431)) (node (lf 1974479) (lf 8265105228598277226574) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 129751499767816) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 990902974870536252) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 8265069170114444247064) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439179) (lf 1044940126843371540) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798679) (lf 9002956945263654748180) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706443) (lf 123158389915744) (lf 13892706443) (lf 13892706443)) (node (lf 11585104750433446215706) (lf 1135030262674980960) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942115) (lf 107764957872188) (lf 942115) (lf 942115)) (node (lf 141304224719085) (lf 11140562982) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 15637979273) (lf 981886979388571706) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803301) (lf 1099000919389798492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 1044956066809086000) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 954842291477512208) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 8265123247394833252438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946225) (lf 91268860657676) (lf 62129856946225) (lf 62129856946225)) (node (lf 3547567) (lf 9002956971651933814852) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 120959835799626) (lf 1204357)) (node (lf 10847144912192639614982) (lf 9298140877041540218896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327672045651) (lf 74773166424072) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 8560172032700990390284) (lf 8255332435) (lf 8255332435))) (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 11289668611578869858322) (lf 1135002774884286510) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389369947) (lf 1826852) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554793) (lf 127550328537124) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715081) (lf 1008901980485607470) (lf 10805715081) (lf 10805715081)) (node (lf 175930450870320) (lf 981880382318805038) (lf 175930450870320) (lf 175930450870320)) (node (lf 7852597349) (lf 945864786217418822) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 107763548586026) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 6862873421732043227152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8634058124478159274122) (lf 963883575726948428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 990866690986508296) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 1062950674377441336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 8707908158857985982556) (lf 4630585349)) (node (lf 127554691580040) (lf 1116985076766146584) (lf 127554691580040) (lf 127554691580040)) (node (lf 134705007206597) (lf 1044940126038065160) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681444) (lf 882786895388770324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077972) (lf 113260972589132) (lf 134152768077972) (lf 134152768077972)) (node (lf 1135030266232520916) (lf 12819185706) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615707) (lf 13153894436) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 131954482479158) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943859833552900) (lf 9150593962542034059310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062960575552520266) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 107756703416368) (lf 2105473) (lf 2105473))) (node (node (lf 4093812749) (lf 981877087407915024) (lf 4093812749) (lf 4093812749)) (node (lf 1695823) (lf 1080987063388209228) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 990866690986704904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 8707854095871248138296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 129205167055019) (lf 7896044216647034552344) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116066455) (lf 105013292957716) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 7453367392674450538516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973579) (lf 107214867333178) (lf 1140973579) (lf 1140973579)) (node (lf 12416524441) (lf 1117009267095699540) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922204) (lf 945860937054306354) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366077) (lf 1062970465587003428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295441557) (lf 123156241842252) (lf 14295441557) (lf 14295441557)) (node (lf 14430036103) (lf 1008922871206674486) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 14967079004) (lf 66528037642341) (lf 66528037642341)) (node (lf 17248952545) (lf 13288128560) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 954842291477331984) (lf 1319063) (lf 1319063)) (node (lf 1974497) (lf 9150593980134220103758) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 14764703804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328842871013457934) (lf 8855392002071987912728) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510733373595) (lf 12818186276) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 134150351650836) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 131954482937968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998078634) (lf 837765192095285294) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 778300) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 9002893904764476096550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13745439023113) (lf 1117009268907638868) (lf 13745439023113) (lf 13745439023113)) (node (lf 50033081294923) (lf 1135009369000869946) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899561) (lf 5460866824533992112136) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375377) (lf 7748515314347014651954) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 1080943082922934288) (lf 15100813457) (lf 15100813457)) (node (lf 133605092925651) (lf 9150666044325327929434) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184944) (lf 909804095509233676) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3260741) (lf 134153572876356) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 8560280153176907939914) (lf 1204359)) (node (lf 127005338427527) (lf 9150666003643397701648) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135158293) (lf 1004410478170505224) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 8117477196528920117260) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342651529) (lf 3408255) (lf 11342651529) (lf 11342651529)) (node (lf 12550824083) (lf 117659019165750) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057741) (lf 129755190755364) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956283577) (lf 101159096746020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 1080971124630487086) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 1135002771931103278) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 990900782491205702) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 97860561813552) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 59929625469003) (lf 1135020364117164108) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 74770817613832) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 8117450199120411656248) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3293533) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7600842268271616311320) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 1099000913752653832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 7748380189865518874644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 107212584697880) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508531) (lf 131952670539852) (lf 65424767508531) (lf 65424767508531)) (node (lf 138553499295956) (lf 12818284592) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599019) (lf 1098986069003108388) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677893651) (lf 102265520750650) (lf 1677893651) (lf 1677893651)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 14093639762) (lf 16040927463) (lf 16040927463)) (node (lf 1056893) (lf 491568) (lf 1056893) (lf 1056893))) (node (node (lf 1279055281267048460) (lf 1134999474738790416) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 13893198023) (lf 1135039055815114828) (lf 13893198023) (lf 13893198023)) (node (lf 16980484331) (lf 8117450172732132589576) (lf 16980484331) (lf 16980484331)) (node (lf 3326251) (lf 945863679390810172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 1933482) (lf 954846689524023320) (lf 1933482) (lf 1933482)) (node (lf 1108007568553853078) (lf 891817739512496148) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513108) (lf 8707745989688981749780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154239499) (lf 13087604812) (lf 3154239499) (lf 3154239499)) (node (lf 136351858360472) (lf 1080981569588297814) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101304993) (lf 1044940128856637490) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419772) (lf 828753594659766310) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 136347495530531) (lf 3691192343) (lf 3691192343)) (node (lf 1630405) (lf 1008923970718318646) (lf 1630405) (lf 1630405)) (node (lf 1621361843598311524) (lf 15839256684) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195139) (lf 1062960569982206000) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 1116971880478588944) (lf 1269911) (lf 1269911)) (node (lf 131956429406352) (lf 8855419056655101018196) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040943823) (lf 76969035464716) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 1044956066809086012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496839159814) (lf 3252619) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 122607492284452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1117028513516142806) (lf 11140382756) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 26939175854089) (lf 138549740724348) (lf 26939175854089) (lf 26939175854089)) (node (lf 499771) (lf 1080959575597170734) (lf 499771) (lf 499771)) (node (lf 1990887) (lf 1004413780731969604) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 120957419880486) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1261038683667218452) (lf 1117012567442522202) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 99740291233317385855918146) (lf 8265096210403906191418) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175145129) (lf 76974940848136) (lf 16175145129) (lf 16175145129)) (node (lf 3277077) (lf 111062620389426) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 133604958691475) (lf 9298276029010826690656) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132188991536) (lf 801717703512834060) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3211591) (lf 8707908145663846449220) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 115462009143366) (lf 155653)) (node (lf 160531180961796) (lf 9150539902853831098384) (lf 160531180961796) (lf 160531180961796)) (node (lf 8929206034056162730178) (lf 860268901815189512) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175177961) (lf 8117396131735627300876) (lf 16175177961) (lf 16175177961))) (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959233624260750) (lf 95668786348078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 111063492804644) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 101158828245028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1225005488064790536) (lf 837765199141748782) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1564847) (lf 8264979110216524578862) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1044942878508122180) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 11408900138) (lf 1056863) (lf 1056863))) (node (node (lf 101715094462601) (lf 1135030264486920288) (lf 101715094462601) (lf 101715094462601)) (node (lf 129207314800843) (lf 8855446063959214129210) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 134152364916786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3391829) (lf 9003002015344788996178) (lf 1335443)) (node (lf 1035923583015338118) (lf 837761899868667928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308438262509764628) (lf 945830694914506760) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033287691) (lf 783715955024183312) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 102265856294970) (lf 12416606357) (lf 12416606357)) (node (lf 8389369941) (lf 14966636582) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284664) (lf 1062950674377408548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 1135002774548742190) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 945866978798223434) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 891813885987192880) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 9297843639466133225488) (lf 12550627475) (lf 12550627475)) (node (lf 59928551661581) (lf 1117009263874179148) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7231952413996934955016) (lf 1941613) (lf 1941613)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 9297942723055982067736) (lf 12550791339) (lf 12550791339)) (node (lf 1098999269653250196) (lf 1004410478438940684) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662549) (lf 9932505108) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140957189) (lf 1116982327987077144) (lf 1140957189) (lf 1140957189)) (node (lf 11437512781245968695318) (lf 1008919577503727694) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 1564720) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 1062960569982205988) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704425477) (lf 1116999922454822970) (lf 5704425477) (lf 5704425477)) (node (lf 12027736546106338197510) (lf 123151745384502) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1044950575089516626) (lf 16040911015) (lf 16040911015)) (node (lf 1056881) (lf 909834881834975280) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 221207) (lf 221207)) (node (lf 16040714383) (lf 8855392031758801862734) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 9002956938666584981512) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 13288128572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1116976278525280280) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 9932890132) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147447) (lf 8707773011286746021908) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 117660831776854) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 1135026964140097626) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 12348809272) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 101166210285606) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 1008919577168183374) (lf 10268893331) (lf 10268893331)) (node (lf 15637995657) (lf 927843783054819386) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 16376389748) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 15570108464) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 9150422809263519252496) (lf 1564823) (lf 1564823)) (node (lf 63227757748243) (lf 9150666041026793046100) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 990868890009763852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 8560199085085080240196) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 134153707094086) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 9150548910053085855760) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 122604673597448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 7453367388276404027404) (lf 1990771) (lf 1990771))) (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 7583703057) (lf 1008901985317683246) (lf 7583703057) (lf 7583703057)) (node (lf 6241869909) (lf 122609640030244) (lf 6241869909) (lf 6241869909)) (node (lf 13872496543863466164280) (lf 111055640854564) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520417976457) (lf 954858789453594670) (lf 88520417976457) (lf 88520417976457)) (node (lf 175925887434800) (lf 927837185985052718) (lf 175925887434800) (lf 175925887434800)) (node (lf 8929278100447367282850) (lf 1098986074036666436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974959) (lf 101166478721066) (lf 974959) (lf 974959))) (node (node (lf 101715631349897) (lf 756688309945827344) (lf 101715631349897) (lf 101715631349897)) (node (lf 981897982089117834) (lf 9298239979323086733370) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266859) (lf 74770817515528) (lf 8255266859) (lf 8255266859)) (node (lf 3440925) (lf 12348522552) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3473751) (lf 129757942218856) (lf 872488965)) (node (lf 128105521160329) (lf 981877087944785944) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470319301) (lf 14966390792) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306159701) (lf 8707854071681992327180) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 12349489300) (lf 1080966176425508922) (lf 12349489300) (lf 12349489300)) (node (lf 139103322218715) (lf 1004410480452206634) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 491556) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 117660831105078) (lf 12013723795) (lf 12013723795)) (node (lf 11953868503918561476612) (lf 8855401021365870575662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676933) (lf 14966931530) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 1044936275599491120) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 92368641032208) (lf 14698373275) (lf 14698373275)) (node (lf 12249124496039062568972) (lf 1080983764853276748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930661) (lf 8707691939896383438856) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 129754720993336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15772115115) (lf 1008889885857595416) (lf 15772115115) (lf 15772115115)) (node (lf 135804116164807) (lf 14966423564) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 101165002326036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940485) (lf 107214062026798) (lf 9731940485) (lf 9731940485)) (node (lf 8120639543) (lf 981901278274338900) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 120952655151152) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 15838576676) (lf 2072701) (lf 2072701))) (node (node (lf 14295408787) (lf 116561319460940) (lf 14295408787) (lf 14295408787)) (node (lf 15503843527) (lf 954876376337989686) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 1099000918718709842) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050849) (lf 1062957271447273520) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 9297942718657935556624) (lf 778263) (lf 778263)) (node (lf 1695889) (lf 9298122896727891165262) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 134149546344456) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 1062960569982206012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139091) (lf 1062954525352886292) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986798647) (lf 120956211920916) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 131952670539811) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 1117024660258488432) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 108864469516348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 990883183661121574) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 1135020366734786638) (lf 14429642887) (lf 14429642887)) (node (lf 1908873) (lf 1008908577555447866) (lf 1908873) (lf 1908873)) (node (lf 16175145189) (lf 1062977062656868447) (lf 16175145189) (lf 16175145189)) (node (lf 3326217) (lf 1062970465587003440) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 963849490866470928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 8855446081551400173658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856913457) (lf 828739301008605196) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178821) (lf 120959433146436) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 127556905664586) (lf 1335429)) (node (lf 96218610196615) (lf 8855446040869469945872) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995624981) (lf 122604673695752) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 8707745985290935238668) (lf 7718199347) (lf 7718199347))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 11289920815357227327522) (lf 102265856147510) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555767885) (lf 120959097602084) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775554745) (lf 129749620228132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720655664502898824) (lf 1080959575597105187) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 175930450837552) (lf 1008901980485681198) (lf 175930450837552) (lf 175930450837552)) (node (lf 7047258181) (lf 13289119814) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 120957688315946) (lf 2105591) (lf 2105591))) (node (node (lf 828746454143238280) (lf 684626313297985552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 51132458688581) (lf 981897974504865868) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 1098953083654012936) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 1098979471933276216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 1134999475275661336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330671253) (lf 1044909887320743944) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724918087124272316500) (lf 9932406804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 1135014318145765392) (lf 13624270987) (lf 13624270987)) (node (lf 16376021140) (lf 116559507521612) (lf 16376021140) (lf 16376021140)) (node (lf 123160135155924) (lf 11409285162) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615675) (lf 990899676335603748) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 136352529055798) (lf 14161436819) (lf 14161436819)) (node (lf 15369674949) (lf 9298167915131978907694) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1062960569982378058) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 108856349261872) (lf 8658067577) (lf 8658067577))) (node (node (lf 6241296397) (lf 1008898685172187152) (lf 6241296397) (lf 6241296397)) (node (lf 43435743043599) (lf 1117015860944044108) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144652) (lf 7453367386077380771848) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244331) (lf 9003074058645175894072) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 9150422813661565763608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 81370236190740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 7748515297854340235284) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973575) (lf 11274911779) (lf 1140973575) (lf 1140973575)) (node (lf 16711622825) (lf 1135023665605214292) (lf 16711622825) (lf 16711622825)) (node (lf 1585337444088922204) (lf 12819251250) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329235005) (lf 1062977062656868388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295408773) (lf 123158389325900) (lf 14295408773) (lf 14295408773)) (node (lf 15503777927) (lf 1080980466318344246) (lf 15503777927) (lf 15503777927)) (node (lf 13282196226605860044900) (lf 15570821224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1157563659344281824) (lf 990900775847247920) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1319055) (lf 963849490866290704) (lf 1319055) (lf 1319055)) (node (lf 1843345) (lf 9298167932724164952142) (lf 1843345) (lf 1843345)) (node (lf 16175194343) (lf 7453151215494289850380) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 15570108476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328842871013425166) (lf 9150539907251877609496) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 138003542139035) (lf 6375735332) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130775) (lf 8707854076080038838292) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 136350717468792) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 95662612332590) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 120959097602108) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 8117459196424061763622) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 31337759301641) (lf 1080981571400237142) (lf 31337759301641) (lf 31337759301641)) (node (lf 58829174317131) (lf 7896134307331279798330) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241449) (lf 630578717038575624) (lf 15638241449) (lf 15638241449)) (node (lf 3457297) (lf 107764085456946) (lf 3457297) (lf 3457297))) (node (node (lf 123156108083344) (lf 1116971880478769168) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211795902611) (lf 9298276025712291807322) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577312605488510992432) (lf 9395634188) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3293509) (lf 8560280149878373056580) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3195219) (lf 120960372670546) (lf 1597575)) (node (lf 783718705347707014) (lf 9298239956233342550032) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 64327672045637) (lf 891817738707189768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 8707773006888699510796) (lf 16443662515) (lf 16443662515))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16308986035) (lf 123156577386550) (lf 16308986035) (lf 16308986035)) (node (lf 6510321741) (lf 134153237332004) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 882806686598234148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570207763) (lf 1116988373152940067) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 7822347324439237607470) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1044943972181205062) (lf 7315693605) (lf 7315693605)) (node (lf 2056439) (lf 882803388063301680) (lf 2056439) (lf 2056439))) (node (node (lf 221203) (lf 8043465042451602014224) (lf 221203) (lf 221203)) (node (lf 51132458688525) (lf 963886874261880908) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 7822203197156533583896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990909030104334484) (lf 105012755988492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320661) (lf 91269397528596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 83567984271384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 136350717116492) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 107764957872176) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 13288128548) (lf 16980599003) (lf 16980599003))) (node (node (lf 46730922074131) (lf 1008908582051905594) (lf 46730922074131) (lf 46730922074131)) (node (lf 47834057990151) (lf 102259682132022) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 14966997074) (lf 16577798375) (lf 16577798375)) (node (lf 8658034801) (lf 120952453562416) (lf 8658034801) (lf 8658034801))) (node (node (lf 1279072873453092876) (lf 783705503623921680) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 16040714443) (lf 1135043453861691468) (lf 16040714443) (lf 16040714443)) (node (lf 16175177957) (lf 9002893888271801679880) (lf 16175177957) (lf 16175177957)) (node (lf 3359023) (lf 13153894460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 10134560903) (lf 10134560903)) (node (lf 15839084684) (lf 963853888912982040) (lf 15839084684) (lf 15839084684)) (node (lf 9076798001593970114710) (lf 909832138022010900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 113262785265742) (lf 3154239495) (lf 3154239495)) (node (lf 1531963) (lf 1135024765116842070) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1062954527366152242) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658288700) (lf 91263492030502) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 136347495530563) (lf 5838675991) (lf 5838675991)) (node (lf 15637995717) (lf 1080981565829988406) (lf 15637995717) (lf 15637995717)) (node (lf 1621361844068098148) (lf 15838576735) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3219847) (lf 1098989367538040880) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 837748700628860944) (lf 1269903) (lf 1269903)) (node (lf 1728595) (lf 9298140914424935563348) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 76969840771084) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 1062970465587003452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159812) (lf 3375481) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 855780147877691534) (lf 9150593950447406153752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 12818284580) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 93461709930532) (lf 2039929) (lf 2039929))) (node (node (lf 26939175837705) (lf 138549740404803) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107771) (lf 1116988373153005614) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 1004418178778546244) (lf 1892547) (lf 1892547)) (node (lf 1153060609204256988) (lf 127554489745446) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1261038683667218440) (lf 1135026963804553306) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 99739700883462732043010058) (lf 8855392020763685584954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016041) (lf 666607514057605128) (lf 16712016041) (lf 16712016041)) (node (lf 3293461) (lf 115460666966066) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 9298276037806919712880) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 7231925394598193938444) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227975) (lf 9003056050843736145988) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3244363) (lf 120959567364166) (lf 90119)) (node (lf 160535408844834) (lf 9298113855443775946768) (lf 160535408844834) (lf 160535408844834)) (node (lf 8043744303020015894674) (lf 666607518017028104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952557) (lf 8707691942095406694412) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268778631) (lf 3539321) (lf 10268778631) (lf 10268778631)) (node (lf 3288719377) (lf 95668786528302) (lf 3288719377) (lf 3288719377)) (node (lf 53332555817037) (lf 111057050353700) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872528070710259515496) (lf 4026925092) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79724190736521) (lf 95662612267043) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107697) (lf 8855274920576303972398) (lf 4094107697) (lf 4094107697)) (node (lf 1990851) (lf 1062957277017636932) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 801734196187250730) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 1117024662070427760) (lf 88520954912905) (lf 88520954912905)) (node (lf 120410416439435) (lf 9150593969139103825978) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 8117233999950018412552) (lf 7315742763) (lf 7315742763)) (node (lf 3490073) (lf 882806686598266936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3359063) (lf 127558113624156) (lf 1597587)) (node (lf 101716168335497) (lf 92369177903128) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510330785989) (lf 1004418174752014344) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 878297594512916496) (lf 5033385995) (lf 5033385995)) (node (lf 16443187379) (lf 954865386858905658) (lf 16443187379) (lf 16443187379)) (node (lf 8389369933) (lf 105014769352746) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933496) (lf 1098979471933243428) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 10939367478) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 8855392014166615818286) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1004418179181199434) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 945857082320945200) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 783718703803252752) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468941) (lf 1135023662652096588) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930667) (lf 7453313342881852227592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309861) (lf 115461069619256) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 83567984427032) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 891817738975625228) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 990873288056373268) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5167521805) (lf 1116999920173121560) (lf 5167521805) (lf 5167521805)) (node (lf 11437512781245968597014) (lf 1080977171541786702) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843423) (lf 778288) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 14093533220) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981044251920580612) (lf 1135009371618508858) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027736550504384708614) (lf 131948912148534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 1056865) (lf 13153894448) (lf 1056865) (lf 1056865))) (node (node (lf 221199) (lf 8264925050528321617936) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 9150539936938691559502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 120955406614536) (lf 7584211051) (lf 7584211051)) (node (lf 3277107) (lf 990900775847247932) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 1134990677303197720) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357961242) (lf 14966489108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986896983) (lf 115458653700116) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892722831) (lf 119858043052122) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 1080987067146436704) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 14966784056) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 8117396146029278461990) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 1908933) (lf 954865381221695546) (lf 1908933) (lf 1908933)) (node (lf 136904835915945) (lf 1062970471157170268) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178761) (lf 15838576688) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 9297996761853464100880) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222141603906) (lf 9298239993616737894484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1044912086343516172) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 115461874925636) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8707854103567829532742) (lf 1106053)) (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 860280996443275272) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 107761535320076) (lf 7852679251) (lf 7852679251))) (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155862660497424) (lf 1080959579355742254) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725718605901) (lf 1564708) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259417144) (lf 393252) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940489) (lf 981880387217866798) (lf 9731940489) (lf 9731940489)) (node (lf 1441222253529727024) (lf 954858784151928878) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1876069) (lf 1099000917779185732) (lf 1876069) (lf 1876069)) (node (lf 974943) (lf 8117396148228301717546) (lf 974943) (lf 974943))) (node (node (lf 6789122479188201341064) (lf 6420151563962208682000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1053955576127045770) (lf 9298276008120105762874) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 882780298319003656) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 990893079265771576) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 134155988795496) (lf 1409359877)) (node (lf 101166412513416) (lf 1008898685709058072) (lf 101166412513416) (lf 101166412513416)) (node (lf 117112149942421) (lf 990896930509520904) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415253) (lf 9003001976861882023948) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476770955) (lf 1080971122617221136) (lf 11476770955) (lf 11476770955)) (node (lf 16376070322) (lf 1116994973444538426) (lf 16376070322) (lf 16376070322)) (node (lf 139103053766869) (lf 891817740988891178) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615731) (lf 120952453562404) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 123158389325878) (lf 14161207443) (lf 14161207443)) (node (lf 11953940561512599404548) (lf 8855419035764380090414) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 990902981514461258) (lf 16443547845) (lf 16443547845)) (node (lf 1827007) (lf 1062950674377408560) (lf 1827007) (lf 1827007))) (node (node (lf 981886983751221386) (lf 927833891879370768) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12249124504285601153036) (lf 1117012562409111628) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662989) (lf 882780298319200264) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227943) (lf 134152767569976) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 1080947480969265176) (lf 15771984011) (lf 15771984011)) (node (lf 118211661586583) (lf 105013292859412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 9932603412) (lf 16712114405) (lf 16712114405))) (node (node (lf 79174300680324) (lf 13087604790) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279136281) (lf 1008922876038611028) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 16375513124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876933) (lf 117660831105100) (lf 10268876933) (lf 10268876933)) (node (lf 13893165191) (lf 1008919572671742006) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 14765514844) (lf 1908841) (lf 1908841)) (node (lf 17249018097) (lf 1098986069003108400) (lf 17249018097) (lf 17249018097))) (node (node (lf 1288081172219478030) (lf 837748699420868624) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 16175079631) (lf 8265123242996786741326) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 666609713080860684) (lf 7449927727) (lf 7449927727)) (node (lf 3424567) (lf 14093533244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 9298086838244058185752) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439131) (lf 1062930883168428052) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986667575) (lf 127553281785876) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 131952670957680) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 1135039058768003184) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 115461539381308) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 7748515307749944885286) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963853893275631750) (lf 981901280086278228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127556637982856) (lf 1080966172667117626) (lf 127556637982856) (lf 127556637982856)) (node (lf 132506789388457) (lf 1099005865245966440) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 1099008059235991600) (lf 3293453) (lf 3293453))) (node (node (lf 10805780625) (lf 981863889644388368) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020456222074355730) (lf 9150593986731289870426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695729) (lf 76969840869388) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 129755928952906) (lf 1597573)) (node (lf 127005338443943) (lf 9150593946049359642640) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158341) (lf 860285394489851912) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 108861046964236) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 11289920813158002606098) (lf 11274911798) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057749) (lf 122610311200804) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775456441) (lf 134148203610148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 1080959575597350958) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 13288333382) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 127554758180906) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 7600743184681767469072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 59928551710789) (lf 1008919572671742028) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 7231889363602151653384) (lf 15906726059) (lf 15906726059)) (node (lf 3408159) (lf 7453367412465659838520) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 783709901670432792) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206549) (lf 1062954524547579912) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 990873288056274964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 107213659242520) (lf 11476885643) (lf 11476885643)) (node (lf 16376070292) (lf 119858042454092) (lf 16376070292) (lf 16376070292)) (node (lf 138553499295962) (lf 14966669354) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255135803) (lf 1044942872669356068) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 138549404860470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295801989) (lf 9150666020136072118318) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 1062972121162809418) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 111055640952880) (lf 8658067569) (lf 8658067569))) (node (node (lf 6241624085) (lf 1080956279210246160) (lf 6241624085) (lf 6241624085)) (node (lf 12322920488879339945998) (lf 1135030259721961548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788191944845590604) (lf 7748515291257270468616) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260715) (lf 891820483057057852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 15906201741) (lf 9297996766251510611992) (lf 15906201741) (lf 15906201741)) (node (lf 999917328870719638) (lf 860285395295158292) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549845) (lf 107762072190996) (lf 16980549845) (lf 16980549845))) (node (node (lf 3154255887) (lf 11275624524) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 981902377785966678) (lf 16711622809) (lf 16711622809)) (node (lf 193522637217886) (lf 11946156082) (lf 193522637217886) (lf 193522637217886)) (node (lf 68726792364093) (lf 1099005860212703268) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954846693886673028) (lf 131952334995532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 127008023109831) (lf 1117009263874179126) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044900) (lf 15570108511) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162371) (lf 13556596784) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 981863889644208144) (lf 1564833) (lf 1564833)) (node (lf 1974417) (lf 8855401042256591503444) (lf 1974417) (lf 1974417)) (node (lf 16175194319) (lf 81373255860236) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 15838576700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3309941) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 8265123213309972791320) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 14965669924) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 136352529449080) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998013082) (lf 954858784151748654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975708) (lf 115459861659686) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 31337759285257) (lf 1008926176385433690) (lf 31337759285257) (lf 31337759285257)) (node (lf 43435877294091) (lf 8265069188806141919290) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712081641) (lf 6789032397843495747592) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 8707746006181656166450) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 1134986279256686608) (lf 303139) (lf 303139)) (node (lf 133605361361107) (lf 9150666047623862812768) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242032) (lf 990868890009862156) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3342661) (lf 8707854102468317904964) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 127557442535506) (lf 1204363)) (node (lf 1035923583082487970) (lf 9298275985030361579536) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 51132995510293) (lf 891787499385962504) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 115458116829196) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 131952670539830) (lf 16308920467) (lf 16308920467)) (node (lf 8389402717) (lf 134155384815652) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 909828284765110308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422740499) (lf 1116988376039227438) (lf 3422740499) (lf 3422740499)) (node (lf 1614019) (lf 8265069182209072152622) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1062958376529264710) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 11945787440) (lf 2056431) (lf 2056431))) (node (node (lf 483355) (lf 8264825971336519286800) (lf 483355) (lf 483355)) (node (lf 59928551710733) (lf 981901273039798348) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 9127198728) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 108863999754296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 8264925054926368129048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1098999269653364884) (lf 122604942032908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114419) (lf 9002758786880050085908) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 89620398833688) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 138549740404812) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 111063492804656) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 13556596772) (lf 16980598971) (lf 16980598971))) (node (node (lf 5704425491) (lf 1008913531397734458) (lf 5704425491) (lf 5704425491)) (node (lf 56630687883271) (lf 981886979388424246) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 990907379560972370) (lf 15638257863) (lf 15638257863)) (node (lf 8658034785) (lf 127550328635440) (lf 8658034785) (lf 8658034785))) (node (node (lf 1279072875734843412) (lf 6862972500923845558288) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 13893197967) (lf 7896161339924160348238) (lf 13893197967) (lf 13893197967)) (node (lf 16980517101) (lf 108860778528776) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 990899676335603772) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 15839084684) (lf 981868287690899480) (lf 15839084684) (lf 15839084684)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 8121147507) (lf 108861583835156) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301985295) (lf 116559507521571) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 1008926174573494362) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 101161445589048) (lf 876645) (lf 876645)) (node (lf 114852675792889672121417788) (lf 891803990382477350) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 136352529055820) (lf 3691175955) (lf 3691175955)) (node (lf 13356277897) (lf 1080987063388209206) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803303) (lf 15839518828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 14093533232) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 7822257235954015617040) (lf 1564827) (lf 1564827)) (node (lf 50033618231379) (lf 8855446078252865290324) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 882782497342259212) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260774) (lf 9150666008041444212760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 107764957872164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393833) (lf 93462515236900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224988445433233416) (lf 138551552704636) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389107771) (lf 1135002771930923054) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 134151559610406) (lf 1056891) (lf 1056891))) (node (node (lf 1261038683667202056) (lf 1080987066810892384) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 99740291179273090748661770) (lf 9150539925943575281722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063144) (lf 7231790284410349322248) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326229) (lf 120958225186866) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 8043735258429244735504) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 108864469721158) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 7231952416195958210572) (lf 16175194349) (lf 16175194349)) (node (lf 3260743) (lf 9003074065242245660740) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p37246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c20b87f91c063ea47268fa7008e42c42278157032e07c42e084ba8f5701846d48f99213e1d642748fa106363ebc28784f509e61eac3d387650fea0cc42078423082e39347d390b108111eae0308da91d4207dc3ac87aa9ee307dc3cf820a8ff30184355c54f06dd1a9e35587150d4d1d660188ea089d313a427a84f10eb20c647cf83bb071d1d6627480611b52143c27a84f11d420e3c104879f0eb21fe48504805a15e1e8a3aec423083a105c7268fa91f4e04ac84d44e980c236a484f8faf0a1e007c0588e03005a13a47cc83170eba423c19890a321363ea23aec0611b5202c4701802d0a1e1fd43b287a7217913a60308da90162380c01680bb1e1a07ec00f909f1f5e143c2968ea11f5a161c104879f0f461d643af884d10ca13a47d4875d1f4e0c7430784ed0a6a0d6c7cf475d89ea13cc213909889d31b441d385b680c342ac2748fa900c2428c19390b7217513a684f8faf215a183c7d38061003e13d4279875d1f4202c484d846b1c06103401c8447213e3ebc3078fa708d613a4272850f09ea13c41c583b307763e7c19883410f6741743f6475da13e3ebc85686111ee213ac2738061013e007c28784f709e642e470180af1e1a20141cb8fad0eba3a84104879f0eb21ecc12182dd05452016030909f1f5e42b43078fa709d2139c04f801f0a1e13d4279908f0fda1fd43ac8765100a1e9c1c0845f081610ac726803d217b082475050bba13e153c29850b9864e427c2a78399216e14c2856c061215a3eb42968f992172428c7d490bb1e1a02bc05d90b2a1470e8c1ca90a2a177143c8568fad0eba3a8410487a70eca1fd42968f99062e018400f909f1f5e42ec7d0909b066142ee28790ad1f5a1d7475082090f3e1d64426852d1f320c5c0fb858f09da14d41b18f9ea13713d4279840f082e426a85cd0ad1f5a42de287909f1f5e01842968f99211e1fd43b287a71d4207dc3ae820aa11f0c5c197832b0072103c70180ad211d42d6276886311122132856c54f0b4a427c1b4853080c30184855c3691f31081e0fb8206a12707dc84950838b0a16d2030d0ad213e3ebc27a84f121561e7c3ac881b00c201040218e031c9a0e641d184231f423ea4841839080c342ac3d387650fea3a8401f831700c2427c7d7850f09ee13d401490b11c9a108c19850b39c060e647d050b18f4e1d943fa8317213e3ebc287812b1f4e105c19850aba1563a82856cea1007e0c5c0fb909f1f5e143c85680431c9a42c484550ad9d4200fc0fb8061213e3ebc28784f709ea00a485690b18fea1d943d3820aa15b0c5c84583331c9a105c0958fa68ebb14b4750803f1f310186030805f1dca07e42878ea1007e3e642968fad0eba081a030c061215a3a823f8c7f1215f21ec43250ad80be3b940fc87ab8a1e082a030c04f00c23e7c3cf87590f56017c77281f90a6a08448568f0d04ce3ca2856c0611f3e14d43cf8759009e1e9c3b287f50ff20c64287875d1f5a14b412b8f991c060d1419783b3073242a68398fa08ebb143c3ae48598da618da3aec7a10eba21640308f9f0a6a42442ac509f8a563eb4854909f1d4214bc7cc90ab807e143c10450a99d4214bc7cc803f062e14ac7d6850f214a0cbc750852f1f3200fc28790a78fea1d943d38208a14b0e5c1d290a39f4202c4701509f8f4e1d943fa879f0eb21fe4750852f1f3200fc18b85271f56143c27a84f1213e39341978397074a3e847018047019e043c6d4838f21430ecc1dd8f9f0a6a015c1a2509f8f4e1d943fa8ea10a5e3e6401f83170a1e427c7d08397065d427e2978f9909ea13c4850909f07214286750852f1f3200fc18b850f0661427e20c841f1f5211ac7d3509d8ec221d431b509b9f4e4266235840aa12f201444487eca12b36a407e8f28a12700dc10650918bde3ca2847c3172116393400f801119c6339c19780390066380c6d480ab02ae42360c3818103d9422e28f803d08460cca844c50709e60ce2843c521041942160e784d30f2a226441f508388be11ac7d3831d0c1e04741f6477b8f4a219c3bd46998d261a64398508182ba198c0be868f20ff1e1c4248884a0fb1764141507b82b61994163868f0f9a226443e50798d7a11fa839c32320e541de2a0822900ce088a83ac585073616da839c5a101760e3a838c6c705e541be28685e50c321cc2836c4e30ab141ae093812503d941a601880fb1d1d416e82d87aaa0cf0c1414046fd899a178c1e346fb8df61c4c37e506580d200a2400c83d1001418e38885f9112e418644c8868a0bf2224402505d8eb21fe282dc88910ad203e437880ea09f0c7c827505991121eca82bc39b1e91207e3b0881ea0ab14d41a250538eba21623e3c7610f8d1fee3ae87faa0a3201444488628f5b222c3d6504f8a5e10e419c427d860a09f2404c7651011413644487aa8f8b1f1443d87b4a0970414824c845208f21bc3ba504582d605b4014504382ce0594014504180d6088a045c7d511322232040c081011600a281fc71b0e2e091c140503da07a3e6c1cc8fa2a07b0e741d18f96841307dc104503b8e361c4c12582f6914f229c48d8287115d40e6144828d137d229e144828d114d40de031806703d9373e144828d139535d602483389ae735d46b9802d0062373a6b9cd751afa00dc6b94d75805e00d401d8d74a06b40d471383a3205140d61d283a11c45) (ReplayFast.packedGroup 6 0x44061819100a2370c9488d51778e8e0c52870c58f21c1431619190c4a19b189c866509f8646427a845c3172115457e28e9092a1630c8c858476586321d92844c0492111426e264909aa0fb0c1483e5071860641c213fc30504fd0a161828284878f13341e3447b899211ea19cc31f06710e4e1918392871b0c8c1c6438b86460e2a202c32508090be618182f885e70c0c17942f186060bc2111c1ff0445087e0ff821e844b07fc112440d864a1032203c325080d08760ff821c88bb132c22e445b8996116a22cc4cb08b140fe074903e8547080c1514255840209521acc32106b10e3e191838e87230c8c1c8440b864a102a22ac4cb08a9115e265845689bb131c26e44838992120a23fc4c908fd11f6264847c8903132424051258642457a886c3252219142e2859124a0ef07fc83b504f8096413a8bac17b22e7210c3c2c8810f090a0610e82230a8a0a028b8c7b5044615041b747978f2e073a8b7c03d066120be424882e8f9f22043e7516d8bb2182a8b5c24505e138fe31a887786621fd443b4e399c7238fa8b4c77d10ed459e2968338a2cb07c40cb5163835641e28b0c05f00d60dba8afc06b0a960d628aec2030d7e1ae4151515b81da03a40144331862e0cc200ec4fd003a08828acc4bf0e8e134a8abc4b109b945567238f3d036637da81dc1a920753bbe3a38499028644f485f91509c7738ec20d84171cad38ee73384231fcd102619284089c7338e471d84231ddd38e620d84171c71454e0b48ef8a2a30bec0cf81be9fd3106c7f4514f81c207b28a6c19f0986452441988990f1206fa8a5c84b037e1e4e3f58792a293068c35b83df08cd451e0f7818ea28b1afc17944d7897e135a8a1c5d50ba614328a0c4bf0e7e134c343913f908621fe440887ea27b12fc24c84d294470b441668a22a27715042bf502580be010c04e4ff99cee3fe420c9024a2731c5438e86f28eff0c5c01e81470efe0cc2204c6270811447688e8a32a26f0c9418f8440a26b1d2c2df86f49df3132c33c835108b538fe71f8ef908323bca204c135081144ce24c84a3176944c61b783bb06b144be53280c7134544b617d8a54a25712fc3a384d321320c4a894c2fb1289449e19185a10a19449627e801d0445448e26381f10e9a137217ac30305e944860f884dca23f161c05084ed048221543ddc7dd0f7544761658aa0a23704ac2055119a216443a88bc01b0139445676384111d65444e151802904a244460d482f6a21f017c111510d8992132c202510b8a9215143985109848a0bca14bc1fd052d441e20c8db8a20b0bec5bf5103864a04ac2044fd188323f42880c6bf05e943fe6e384151b8543f617d8b708ff31d2c3fc50fb864a102287cc53500ae156c03c90f790be1dae41e876aa0c307fc2a0821e8f7b41843de50f581ae09d217bc30305ed43ce18186bf05ed0a0e1828282a1e314542ad50ef83f6028411e50ed84fe38b62f085dd0a190cb618b832c9c3707ec05082429c2b0dbc1e083589c1b383470a8e11072e38b270ace0d1c360e5470a4e1d8a2a0cc270dc39b1c1b387470d83a11c1943ae38e87130d5143a65d68bbb09122eca873c16908b143961ce83991fed438e0e881db032143860fd80a90485410628d83328feb20f43fa485183a2076c0cb4847823a00ec20d90870ef6051a3bec83d0ef91dfe3fb87dd0efd1ee627c84fb0d951e2e3a382fb034620fc42088471132224442487d50f161f9c44581bf06220a4409c82c905611ed62a590408f5f14942a090b68eeb40a41cb839f1fda35d4711415f8e8612fc2e680d705ba20fc422889910de1e543de88970eea21b486f82750202040c2fb85f9047614dc02a80a1005a161c28882430f721ed441e887b0ec621443d7800d09da084c0af8669039e1c440cd86ad05ed437e2e6828b01ae09ca86ec73b0621135625f874309a9436e28c90d98062082286bd0590f3d435685b87490e61434e34b869f0e61434605482408f8722243e14fffa1a2148428e8ffea1a33ae428c8eba8333143431d85c2832b06540e98198a19f054c22250cd826a1032865c20d0fdd4326019832ea18f0c8403280f106b14316058838ca18722643de50c1897e13540de90bf908242f6448878aa17705a40cb50b9a0c2204a85bc6bb0d721432110c1ff044142c6058838ea08307fc82050ad8b3a0e3c1c580210d821432852c5270d3a15fa851c1c7020142860d08468a13f02c41c8509b8d820fdc23f50998fce42464248846a11f011c835802891171adc0d182e890cb0c0c36387f98ba61cc23d5c5650d411da632486f68ecb14e402c83468ec307bc0cb475f816e13fc27e84f904aa0694014475d84121d6603b84e98f420836445876880c3143c0308fab0a523a847cc81f7007e08347c687a70eca1fd43d2876110ea1e8c3af886500c23eac2948f99062e3a8401f85271f5e14947d6850f0da613a419985b70eba16147d044e980c23eac2938faf0a523e642928fad0a1e13d42788397214a0e847d08fa90eba0e4442c846b0c1e3e9a105c10f019d01860308da91d421d642748fa10a1e082c2968fad0b0a08243d1875f10ca1eac84885b28f57082c2968fad213e3ebc3698f8c841701846d48ea103ee1d64287820b0f5601846d48f990a9e427c298875909d23e8418d8faf0a1e1e9c3b287f5065e0cc41cc8395081e)) (q (ReplayFast.packedGroup 6 0x19bc162527f834e07b293ec89503811f663c887d8a397067c35a91cb038144664228709223149ee44a86dca4f3091c833527782d2455a93ad05309d949ce122919181e24642938d0530fdd49be107926d8a9e08da935c04922cd49a63639267849a0bda91ac30324694996021805b0051498e7ec8e4f08463ef2930c7850fc60c52920c143248244f292fd0bd038149760d682f4a32b46541db525b828606f292cc31324af070492ac7910fcd494e06c8100a4a347ec198524f8b621de2926c1d103aa483a925c71f23a5492612290f2a48f08ec905c19f241549160b4845aa4170bfc9054799a08e1e6240ac8351029490e26b9241a2e605fa91fc7150e3a1be291ec25504c137de3a686bf0df137ce6fb8df1072a37ca91dc6770e6148e61b992378ba20eda91ac6c305ea48ce3108730a4631744139522f8ab648b682987a0a4571f9c914d09109ad489e91383a3073a3d12913cf4907323d62912c59f04a9488e36382f6a4431af425686f8a43f1d5c7b8477981ae17343bc521d848a474c0ee90f2a437067c17d81c0a4330c0439d8312a32b46540805217a262090617f8240a42b035c1438100a4270914389871705ee48460ee91d282bf0a2c0af520fa3a61c7c17b520d833e482e35a82eaa4131cec18992078dbe481643a87e0a337466c2fb520389ae45cc0be51d18e8a4742900c06f23ff083c11951fd838e47628fdc7a90fed47e60f1818ea3ef12b426e51f58d6e0dcc23451f38492168a8f8c311233205f28f7c0df077147b63648482a3d7050c0bd51e98b7a14328f3c0cd019600a28f2c48309020fc425d45cf8cde058c22542418d6a067c24f8739097e20fc42087d5217a21d417582e9037e070436f86dd221202842c386110236031c2da886320b21f0c4268241052e19b42e7884ea3c702548f0c1ef0229477e146912aa34b172c8d251dd84ba476e02380cea3b30c4c8d58100a3af173414491d0a3ab03948e9c24520cd47468d791cf90e617da8e6c5b10e6e129c0d086b306e61b7c8da8468a3971b7c44ac793112947260d186b705d5471e0d18468a38b410c0c851c3847609728e0c1d503c606428dfc05f0441428e85181c0a37b150411051bb82ba05f28dcc1a1092646de3598468a36b1f7444951b3a2be20142db51b1835a1b242404703828606fa2fdc72508b517d62fd87030be946be3a28312a35b1b7c38485f6a3571ddc3f351a981ca419a8d3c74706251efe84887bea34b03641db51a390da17e28d0c1c1217e13428cfc6bd090121ce3f48872a33b07cc26e519ba32e135a8ccc7870fcd465e8488870a32b204c3b951938bb2419a8c8c5e320cd463e2e88274a31b207c3f9518b8d66119a8c4c82b0891461e0f18196a30b134436f918390ea21028c0c7f50f351eee3dd879c80b7016c02e81eca2ff14942bf517d8272063a825d04b09a945ee0e788548ef304042fb877910e545c600c809c9c7f147c71f516b8a4a44ea8abc34b08b521ee359887aa29b036408151499d12147c74b51318e72447e24f84d0a23b03a413e511990da17da889c5d904fd1f6e3ed884aa2131b7428c86de82bf0c0c0af50ed8406444a872c51f1ee14346246914ca1930c8c89850ad83f6447a3c5c48b0f1506662958198a10b12fc842428183fe0a02850c1ff22e1421e18290eca0f707fc88c505580621d72269c73f09a521662908858a0830b3c83d4e1d860645aa450c4c722ad227e2609148913b0e7c872489b806638723fcc6bb0ff1226618291089123288c88e47af83fe1eba423c1f7108d223e18b904091130c5c86448818b1e434243dc4c1214121be18c9054909300ec843483d8a42082241bc32321591eae33987aa8ed31d243b447eb8a2e0822149c1fd052508160fb8204847f07ec11f424383f6090a120c1fb04810e0e18d838286830c641a0434786320d1a109c1f9042508460fc821086ff0c6c1bf423d83f608f214cc1fd05310a560fe8294865f0c5c197432b862e0caa199c31706650fae18e83ea86870c641a1434586320d121a4c31906910f9e18e83e687df0c741f743e9863a0fa2234c4c108d10ede26283b68fd31fac3f447db8fd61f6a3e9c7eb0fa51de63f58778839f21240e7479190921e42408c8491021206642488188fbb212441b477790921dda3c3c8490f0d1ea63ee87a88ee31f743b8476d8fba1db23e5c7dd0f95003641e800c907720f441d476f907a1dba410c83d104121b6437886c902f21bc40b482b910220aa43ac891111d20d64488834904b2244412480d912220323ebc8910fad213e44c884e8ec722643b14833913220ca413c899104d204e44c88128fab22643ea47cd91321f32433c86710e920e64338838900f21ec40347c190f61f02426c88910991d5e44487569037222440d471191421c4244bc89b0e21215644f871090a72274388484f912e1c42276c84f09d9213642684ec8f3b2154276479b90a613b20e7c79d039d1e663cd81ce8f2b1e640e747638f2a073a006c76300191d6e3ad800c8eaf1d5c0065179809610d419c44678982119a224c4c30891112e261844a877313141dc437d86360df21c0c31b07010dee18d837a87db0c741f644d1897e13428b3c31f22cd458e2649162a28b0c0c8a25079899241e2890c4c72241443e0ff910e9aeb0c7c6ba50e78996439a893c201224d) (q (ReplayFast.packedGroup 6 0x308c9b68c210b0e329c2f79369041130866428c231842183430a8c02984700fc9bb8cbe980700fc1828c41184608243d387f5065e0cc41d083a5081e30bc9ba8c02988300fc9bb830500be089427c82090f4e1e843fa90530ab217bc661832f07420e9466593351881308601f831726ee07f49ae879c90df4d44182821d043e4c1c027801909f23074610838f076621ba9bbd351060a14cc29a822500be3072642c397187b00fc10487a70fea0cba42dd37126a20c1463f8c091906327464d805f0a6a31cc11285ef09f6156442b885b215e30f46428397210530f618b81fd26da31c42c3884d0b6a185461e8c8aa6e34d6c9b88c8e987b0c141d083a5192a30f4214937588d602c4205839100364dce27c8224a32b00cc3d387f511120e941cb9194a6e333fc60b93711111305e0188c16a6e300c46ad83a5072e1fac8cac53500ae1e7c3d387a120ba1dac829886f00ee156406c85ef0bd246529b7c0310f3e1faa9b6c303060a34562d080bb04a932fe10487a1197e414c619c5ef0ab1305e9ae87f6981f14d418c8c32980b328c9a88c050a1e14a4297852d060a13bc112805f060613c400c825509e6006c1518c0f009e355468a8303060a09546598c8f006235840fd85350632305c3f5879f18674174426886f0b1e161c1d9838f1a65305e3088cd4981f30e461b8c1d186630246078c170b0e0c6429a81f70c2221349b5c79f040d49d693a855aa6d348b42ac53678b0e21329b2c55b10c24d8e3d4935886ff163c1bf5361801e0ce29afca6505962d229aec7a90fd54d5e0098338a6a7270414489f2a13b13ec1514c0599461c6c3948c0506d20d9c9ab909d18c21aa44488ce2a13b328c1b4935d185230141b48367213a4d4c631802f00ae35546b0853526be144c4308559191e33143f587a70ed60a3403b535386ce015c207842d08664d4c6318d551a9e34e408e935f1006208c43783b3269234a423083ed0c2a33541538238a6bf00bc3d487eb191d48be28b922f0fd54d76651935ba6a2345284ecc0506d2103c8279179085e30a46aa8d611a9e34e4289860f191e33c401887eb0daa42743d2535980621faa9abc1e503ae054c0c844e989d201e2630c71b0e52318298fc4c501be073a669c2cd1321318616d86510d41315e08d931e980b4d4418183050672003c00880130056012c0228049043a089427c84fb0a6615a412a8c490e52079422d90fb06060a8c68a831919a631ac6028c4f18a2315c630851700ae07dc0508123243d334e65983190142334c614535590421e9a669cc8f00ae0c0c15181f726aa41743ab8347023a046c22390fb19a54d563cf92f4a6a71c8c0ef842d086611fa9a8c305269f152c0358224a69b338c6b086851aa94d2e2bb86a0a6930c141c5838d09f24d1e00c8224a68b165484f53438a3a08244029074a6830064067533fa4aa06fa99ec52922f14cee1dd9072a673494410453378a6a0d0299ac46b213d4cb6297932ca6671f443c3817aa6631e944338632a65f186c32d532d886635d2995c303265304d431382a2a64f16542e153258a5235d22d9d0af0b654c8e001800504861f1414c5169828e45a431a53218bde16d298ec7a120a61e8c85785170bde4c7298fc1470ef61faa98ec5b509c6155a98dc53500ae0d1a98cc09b032d4c5e01d81470ef6082298ac53521e14c4e30a812307d54c4638d87290d494c3e1048635261b219c3d2530b8c36446a984c71b0e521a82983c305260b017c10e528d8b9a4a32981c6b5109d4c063e687dea5ff1d1414691d8a5fb08040ff827ea5f7100422e52f98e9e15e430552338c4a48ca97bc6b50dbd49e6014915b24f14bd601d8204a5e7031c0e052f18c82194c71652efa0ce0a0c12482170a194bb60f8816909ba1c5422d523781be48da975c16903214ba638a87250c154b9e018852125cb01e4971c4e9041141960f692a920c94b860bd87851086135a96fc1ad0d9211fa96ec7510d494b6e07080e300514b668d58314a5af067c35a82e8a5ab19bc0b182c6a5a7127c0e052d182ba198c22452cf894e472a966c49303814b2e3d4879ca59316c451352c785224b1631582b4a5872a0c8e58a54a307460c37151cb85fe472a960c843108a21fc43692c10d1d1f6e3ed84d0a5831c342f852bfa55200a295ec4d725661f4c42552bb834a4ae614d82f4a56f411422d508f815e080484752b58cca0b3c34452ab859e4aaa959c2cf02b640d633282c69c1b10a4241489d9c1a227481a8fe2a537067c17f86b525354ac60db81b91bad4abe35a85cb109d4ab6331868aa557056c94f52a9826604bc0f6520d955a483457752a7a02e389c1cc8ff0a54b0fc422a52a3893e127453352a1a06a3fb294fc73f24051dd63ba901286bf0d7c1ae8232a503058c940529d85d61f5e3eb87e0a5371f5417551c78d6e471a94cd0df0e8a430c3ef8314a233129c2d88737226244648c250a38eee1e448515297818e44c494ad04902014a4e12282f6a523058c33781cf0fa20b120a5c14b02a200a23ccc79902011e361f8845881f3067c3c681bb01f203f43ca878502f11e363c687890f0a1d8c07d8178a507178c941528f8d661b7a946c28b0bed4a2e0be87870fa11f663ec81bea513127c2538bb4a50f205c4224b2181b2035c59051858e724612942d15b05054a0e0788282a503) (ReplayFast.packedGroup 6 0x14046ad8cc30d9a196c34e8cc51a5230146aa4cc38b6e0e5c6944cbf84ce314a65ec7410d160c54657c7e9110d1f2e14c87cb0f39328e3a083149933169412d4c7f89e2140432d4c7d85f62cf2639c46107d930266478c090a4633fa62dc013003e033a60ec3330fe216d2604cc0918c633fc9958cab083234e2604c2a51812338467583071979306605880ce98130aa49958c09195528de16682d1146d303e1818305188130266b084171a7130161cb932097ff0c0c18285971881201610388050b6921be29a8558905b1b5c9a147bd86060c1433f411f99460c14602811f20c208ac2ab87bd19fe20b401f8033181120b64168c73060e31f2416c52304121e9c3fa876b060a1504112804f105a01e41829061045630a2416c171060a1504112801b001e0cc42078156902f140412a47bd8aae33fc182906104561504112804f191e318c3de817718511ef601f85230f791f4e86583308f7b08243d3876b00f230a23ddc0330662432c03b467f84c609642cb82548aaf0c14830822919c50dd6400879a8683163c3dd90e082c31dac611411f980a047c0b085170a2a31fa0b0cd050a46326208fcd551946301464783410e361ca408f867d06ea1a8c295864b0f7a0c1401f8209186e1e84829855700de05842998239043d155e9a8830526ee30742ab805f0bce08942d5c4f90b850dd66518c0506ea19f418282d5043e14cc0b0830519460b5410f84ef180a343432587bc86eb19f438d8729060a18ac35185ab05aa087c299816126ca30620b0c03f04121e8482990f0823f328c6028c8f03ee0d040b0886f062e00fc104879f0f4e1e8482e87c30ed61fd48298cbf1112226c2078423082e330c66e90f10ab219fc341862d109a171c08f805718460d141a3807706ea036496883b7102e20b208fc2c919464d445ff8c0f18b632bc152858d19a233b438882df0fa60a6414a811f058d33769a883050a6614d410f822518b60b4c66dc00f0036055a661c62b26a2330c29a8d1326560aba661c62b269a43c265fc62b060a30a402f85ab044a13ec641c2b7199e0aba0b0cca3180a323c1a08161081e320c655c03f2671320e6028d0d0a56195c3decca326a2301467b853503ee169418282070f3e1e9c3d090590ed6414c2ad85590bce1cf42e184f90b2a165c1128cf91956013c02f88811832173401887bd00ed0586647816118f32184623c7a9040d05860b0886e987314ac32d85010b8521be6028cfe82c3328c6028c8f06824d4401f82090f4e1fd4198832f02c2348c4378c5b1906128c68d486f8a56106420f8d131a36186c623416199463014647803f068208243d387f5065e0cc43cf905d062e07dc1828535186e15642f3886f0272106420f8c79059216ac0b0804f00ae089461c8c2f09de13e437885c282c31cf41a283470b96198c9568885105e206422481cb02c20edc1bb800c98f3179c6518c0506820c1463c84ef09f2170c15b82ad0de24cac69f486f994630141a08c8f186e14d401f82090f4e1fd419783310ed61e7c82e8cbf18c621bc2d582ab187121be437830500be089427d8ccf055e320c9a88cc31a9d333e1818ccb82520a8a661c41103ca1ca422d91031a7121be61c8c83185e0e5411c886e997f1cf402b8c23068e0b440ae92ad197341fc0bd47bd85164a343de90f4993b179c2ac4c9b8daa18da645c5952161320e295830505561bc432d84fb18f3087c112805f0471313e2958c478de2196a61bc03f189e0822611c05700f1305e01d817725c9303e12b936d188e0e6468845ab844e4c1a1a0c34126a216ac67b8d0518fe341c29a8c0f183200c46118208981f4d4467b8535260e089c65e8ce10bde1a14103922d0aad16ae1a085ab26b635546078c9b007e305c61b9307044e33a41048685189f1e848299314982f00fc29a861103fa0c5c02b936f182e41744268331065e0d1420e841707660dd46b38d491a6611ac9a44c0f9aaa327464745ab868216ac64c8cdb007e4cac6278d448b570c5c9a88c0f1906334468f81f7007e4cac689860f082e08243cf87a70f4a1fd4433889b111e18dc9bb85ab1099303e63c932b181e326c6a48c71807e313e20b9338981f4cac29a831706060c1464e8c8b0c1e105c607822509f213ec151801f025209546278c71007a07ec2c391810661303e18b8303060a013c00c801b00be0a8c6048501113609543f68c7103f6303a653c303060a087410f801b2139327601f81f70a6a0c5c10490e50f4e1e843fa905306620cbc98a85590c5a216e2d4884c86834d44181885b194e31e41a0801b00be0a8c30e8d0d1a4630e464e8d71006632fa1a0cc79060a0894299834118fe341c1038c238f42414c2ac85ef1979300e02b817700f10d061818305044a13ec151812926564d4461183411906344c6018c5a9847326c6a48c6d180700fc3f5841924a10d061818305044a13ec1518129003e14cc27c932b0682322c6278419007a0cc43f790530ab217bc6394341862e07dc01f87eb0f3e1e9c3d0919520ba1fd48298c8506620cbc2ac8c230b520e3c601884d07660f841a04c79a6a2333c6688c7919ba00fc3f585350f42414c2ac85ef197132fe8ca8208994f341464c8d6f19b600fc99582a91a8a31ac20c933890b7216c6aa4c41815e0952610c0a10191216e9b8885b19fe356c01f9377190a)))) (q (q (ReplayFast.packedGroup 6 0x156c2ac8c03068e198c39e868b0bda214a0ecc4e10872319c1b48c2d005e0824649400d83d64d7469e843918ce0474207932d1aa64dec6968461270a2084404839326fe0fa427384eb03b2357c9bd8d2d06320da46168057005e00340548257196d07669bd8d2d08c2079c0ec84bd09920e6c9b28381076a029c1b48191185a297c0bb929116850e4e08e8c7283d74e1418c9379099213342a78d030a2a07ac1f18c67187e46043c98c4d1926357c69e8cd903ee00fc30a8393109a1fb419783970fdf431469643938b0216141c98d2c8f2707ac1548c668d57186c20641eb8d56340c61381eb0f26145401e83310fde414c6a98d270bce30ec08781b5189907ae6818c270a2a00f419887ef20a607ac693d3790ab107ae69e8d03027207ac21e8d53099233242f78d5f1a36429c69641eb8d56329466485e700be1cac0f584c7099a17bc6af852b0de2170c1ed84f90b2e026483382209877131c26683da8d574e1419d86aa909307dc42490d71101309e6138c3b1a06108c6b24c3b9876103c9c34c3b984e10646814c27984e103c279910d0a5e350c2969370984f0da42079385099613246938d75184e4d5c2034c279a9a309c20d8d1f1875353609c8d73081e4c8c64980570632145c6a692e31845353628b81f7027a08243cf87571a5a028c6264d439a9a35ac20d8d429a9b108420a8d4c9a4f103c69390f11aa610846b24d279aa6105469e4c97805e300a646c52f1ae91dee3bd814699130104057820a8f974c3410441478076051a002c1f70f9621340028f7098f7089c8874c3f98ce0f8c6ac84c92302349c6468c3f268a413c9ad8c891902325c28a8395082231ec1954d1b88220e5468d538f80aa4b92693cd2718ce413c6814d279ab2145c633918107c6132401f8c4d04124d143d387f5065e0cc49ad8d270822354a693cd43072a349a8c0c43123010e4e26484cd01620e4a9b3c1fb0a224d9a5fac48717e94e3609186150f951e4e21490f08e231e4c38853798a6e14d49c2533980aa41521f1c3e3214e0f8c99c91fb817e09721f1cd59098e13241f18c671926145c01b9093096a1e9c3fa9379086a10dc8fd538b8f52424a9c4c7c3052915562aa87ee842314dc02a8210a6f310ac8c053498e8e0c5484c9158a3f7340c6968d651a7a105c1994d1f88664de21f1c3e318cd1a0e2458bb487c7347c6a991fb1a5a0f8c9a487190e4e1a841ce84c91a7a11845d743e39aa6347c8fd8d2d073a4d246ac83e31aca1a0c69e84612712135c42587e9059206e41885389898e13245d543e39aca1a14673433d87c60cf43ab51fb9a06347c6a98d590a2a00e48fd931f0fee1ea43f58c92a70b132c2668ca5224a34628fdc41d1ac9459e26584c9232934c602591669a3f47ec633904f1aa634c439093851a3e4e1a9c0c4c7099212349c05387a1e234f268fc4111a3d4e161ce90f10e42131c2648cfd08c24e0468f5383a32e17da698d0f11a4e34c467d83a30822131c2648b9f09162e829c0c499175547ee8fd8c66a127145c849537f88c22ffa2aad0530aa94df616f90e0a3f710c421c840f1ab247ec6408c97191a322428a8039263e31ee23087ed10362ffc1548c7aa3f7356420784391a0600dc28b91fb263e354a8fdc51723f54dee26484cd2189214e43f8852a6f3131c26484b4a6ef016429c8344a6eb44fc34753718e421c6426384c90dea12ca9b2c585073611841bd535d885a43c29adc6f1098e132421b84b2a69b14b48bc433387320cca9a4c42f230147ee8fd8c04a6872f9c1448b2aa673132426680bb0b420e4a991c4c9099a0e341c5801109e20ce2990c87f0d1d4a36146928c98a700fc629531f87460cca918c0df24614c5692884d0a51b1d142e59271a3460c52928d1970bf1468e8d187e4a40b481436e5227805a03f4971807ca3fb099c10851958256103242ec86710b9460626584c921c943c630d910ca1cb04ac20350cd864a4332853c4c9099a42762ca838a9be7129c063873706020a348fe92589af31b240d682f6983b161428d8c1c9ae3489c6f94d6f83fe08c26b3c4bf092e18c4269913f0d1535263a786a89a8b0cac69fd2710ab134ce02c82108f9320843e44d1f87ba121468f4d238d7a11ea68fc47b08c20e745cf4d1b88c22e7a689c595071d34460fb88489a1b16841c84d078f52457a682c0a3073e032267cc74122f533de29a8057068933b629a855a99d707dc41187a9109133a61d2832e99c31c7438a8cdd8caa1bd2668c037006235e2635c24b03520bc23e3c123053231ac10442938f8e1384103879f20b21f0c14947c7852a4c8c3e387a504091ede01d82df0236090c3db90590f8e1e7c14c84e10411330e235911a85270a5414984e70016090a65fc2ff0c6d08f66478cff047a31b6291803f081e4ce2635c7c30f3d317600f825498a7429c1994c518a4632aa5ffc12317fd303e2918c05807e08225ffc61507d908f611e8cf0847f4c7c42a423d9892323c6048cff055a0ad466a803f0a4608243d190af0f3e1f0c82c8c05047a31449b68bff181e3174636858109e2140462983970b6e4c843668c6b0d3a196a11ec2df197e08fc11e84e700160a6265fccbf023d301601f852304121e7c3e19059023e046c60282df0532139c11f82671989301601f852304121e8c8578cb326da2ffc607858109e2) (q (ReplayFast.packedGroup 6 0x5192a35d46b0f01520e04592f6a9031264a09547f8342073aa3ed43312e9017602e816ea8f71cd40a18631282d51e62629302a8ef127486054758c8618a2a39c3ed10361d9aa38d3b90cc64dd2a37c7170e4a4d2aa2ec09b28b951b60a4818ea88307fc1174caf860243746579440a8d706843b1546989f614042f2544b898a068c35b944aa7ab4f5418854678e821c7c38b94170c561bd2a32c1430602129486e93d58fc61f9c3c2879127a9518e262815b01f1505e0ad8665282d426e257909aa4bb0a7492e541b894a506aa30c15b22e9517e1698194a8bb0b4ca1a488391061a22a2dc64b0d49516622a842d06dd515e28185e4a5df07f49775173a2e61342a2ac34b08a9514e0a19416a8a312ac26e539d8cae4e72a27d13f0d194f569ea817aa89b1c7c38b86f4a89720d444b54498a7615faa23c4a523020bfc0cf87d8a88b0d2ca12479b8bbe1e6aa21c29d05e9510639a86310d1550fe2f78ff0a87b3eb47cc83a51c0550ee38f872507e61914314543987ee11eaa1bc04702ad50be16c942ea86b054c0ca5433864a0c8422a543184060c94313850ca85f1c5c392942d8afa1aa2348c66f02c61c7c392882b0f9e1a428bac14322ea44f29aed35d0fd950ae413887d0d1d50a628e82088e0308040ff93708d23112494083dd052218a2346c6910e021a32a13c6630d1d50961f98454a8470b4c11c50bfa17e4562a10c3a71c1d500e22d940308a9507e87d8482902b068c40a91f4a83b056ca09541b8dba225644a81bea8330b449d04d65818e0c046b2541799721a2aa0ac01f003603caa09d17522b1504629b9369181d503e0b18448a5574804955514ba296134285fd0bf03811ec63d88d32a81b411c07f540b83a211fa9d5c1a527560bd25b1c2d105962d8aa04c49f06024e92a03c4b1088950161669390a6f71cf49bd540382d6102aa00c1c521814ffe0ad8cd8a7fb01dc3adc20d0eb54fee240847b034e43ea9fcc73f25794fde3a184d6a7eb12b424053f382720a4415a53f180ae01da9cfd39f10dd4fbe835816ea7db1d0c9b284d6866b0cd432c8530a40737242f78dca9b6b1d1c9014da7826207b26bbc3971aee42c46d34d979b6a365c6de88491afd0d2629c8348911f0e5c44753eb9fbe34cc77853e9835a069420553e780624d6402b8758a0ff05f483f868aa6d741349b553e58caa14c22d9c5b30f454f8e82c936aa7c3412407f4d338a7234ca9efc30121b94f7641a87e0a7b7383425b53d9834249f494753d78f1220cc0d14cdd8e3e1c5c66e53d5838a06fa9e9c49f27a344c485f81c2a79f108c62953cda24a431c13e53cb80020cba9e4cbe5059a2d529e3c2cd153d47c63a091f0a78b28c41658a9ea71b22440304ed3835a0be2762d38d1d8a3ae41ca8ed2844301ac11053c380ce088a9e0c05526fd4ea607493a8a0b714dc108905b0ab14c063a09300a73b1c7c38b939ca77f19946b3532186224c843f153bd8e2e1c9435453bb879a17929dcc73f09ad4ede8b0822290030e5c44447b18f6220043b253b5873e0eda980d2b326020c429d9c7ed20ba0d1a9d8c02f1b1d4ebe76585ef1d994eb63f48310a75704b40f653a9815e09f2991c3bd20e64c8a9aed0591101220e9ae8882a74f078c08a53a5a2b24e8e84c8fcaa7431d1c9158fcaa73f43dc03b539d89621bca9cdc5e307b54e66954840ca72f1c5c39286a0a72b054c15b5393877a41ca9c3d38709ad4e46332868ea71b4e3475a839b1d614e361cb83a11d814e1e421866526414dfe019937ea70306b4241537f80ee432e8658888a6f717c4347887f10d54dc6072827ca6cb21149aec86d0be14d6e13c85e4a6af07440ee8114a647179488e838ea63f0ef4858530b9a7e0cba97dc28b0ab101ce0188072a5df0c749c648058a3a20123e3c6150f8d0d0618d8340a4f34bf493c52e39c5a4bba948c4c325211de614587789a4f19dc6934d678e6a359a60ec397183930ce2888c3298af00ec62b4c378a2a30da8ebc74523ad41ee983907a984f14ec6134c538a46314a14bc48b052d4b5e01d8208866700e419952998a2a45ba93fc039263d48e61469298a3eb037c91c41a3834647d2269c4bf09a535ae2918d6aa357128c9c04cd1807e33428c1c67725f5460617f92d6a21b07c485d50f18e9a228244dc317113522060fd88809f971d1c1884f7188624c2a6b5c03f065d251e18082fb128d359606c90dd235603fa6a6c015002e450a6a1c515111134f623583909a4f1424283904500520d4c22d4c058a2a301268fc53b0a7a1cc266cc665058933261228d7898e702bc0559066987f1d0c2d89183226130ee00f80130222033a613c5910a4a1432601c06503d92d0e16a821e80e74b8c039485f83fe0c842a590b690a7122c268482190420e841cb8fca90433efc1cd8fb890131264736479b8bb614323c9c28b01ae4a5426a476d81b2172c1dc44e18c3a196a25ec7490d410f8e264927e872719443534297834207020f5c2cd059629f20ecc611052d00362a781eb001a31341f18d1f036a354a006c1eb009214bc19c800d0a2e324a006c1eb270a4dec696935d1a7a003418c937903b2184c2c5879b03ee324a0ecc1eb0872319c9c2932d1aa64dec696935d1a7a11841b48c2d005e015c006885f0f4e0474207862b26f212f40ec83ed1992208c40e876d0ff6) (ReplayFast.packedGroup 6 0x52c401180ad29362cb40ac91e5253e265c4c7899d23ea2652a7fc34929fd4af695e94cd8692455aa06c73f09ae4a7c42281cb281951ce2c894678b821432a22c2390462017ca4a46d990ea1b6295ed2bd29660d244ec94fd25564f861469444a57b52cc1a489d929fa50ac955c73f25564af29cecda70051455e04d942296430a1c58c49d993b252cc6e7947328ce2cb48ab87390bae2c842678349017e4d0494494b500de4f842685157850e2cea4ecd4b31b9e17541a489d9047208c402f822493b322cc45889d9165b1c7ca5585bf19ba450a4ecc2c92812287a4e2d043032d118e09a840a8693118c1a4809b045e52cc29d8775a6820892367d4af04b5112e43f884f0d9e1a1a1a4d4b30af653f46e788a70aea0d24231853b0a9e2714837844b051a0a1c1688afb0eea2ce2225c57b29fa15d4453844b138b15ec2ba853b0e3e1c5c2c885c300424d0462d8c27044a190c11782b70dee0104417c4b102ad112e453853b0a9e41bc50e82d1165a0a243ba89d886bb129c4fa4349889652cc2bd94fd1b9e118c168857b142a153c309882f0af63a841ae8f99181e1e7c82e834907b50d76392836b06ba08bca5c845a86931c941d99157069652e47cf8ee500b20d22225d4b30af6373c231857b29fa28542ba853b0a9e4e7412b85910bca0b442e28725089627147869157069652e47cf8ee52987099c3d8539da9fa0b44453853b20de4e72a15d42b13b1334ea6182d119a5530e4d182cb13b551ce1438922a8e30c044e65467850e247a837c72d0e3e1cac38b872504b61bd410086430f36166c8375445850e2beaa15c28913794e76a048a1ca1030a1c58b4a1d939a0a2450e44638af6118c29d90810b2243a61e485e4965f0684597508188c64204a5982c90a9e0b4ca7e82872966373c1468afb0e8219940ad9405264222141808787167205ec9ce8143164d4206a5995032966373c231854f05922cb414489d90e8219940ad9405264222141808787143a05ec9ce90e8965b26f45969467273a050c4e14b2d937a27343bac66506024c82231c7750bfa52cc6e784631429282e41789c594162712231c5fd0592118ca814a15a99a2852231c5fd114e14ec2c885e50a4a16942a785c50e4a1cfc2318613105e0d2c22d815927da0a1c48b944522ea2c9a417c2871659184e39f947088c717f429d85910bca095c292854f0e3e171439295050896282c1a5845b08aa076ca1882f908c627644f1866505f64c82231c5a527d9112e39f84bf2102198c0ae942b0d1e221443e9091105e1e1c42784d1089605ec2318613082a015c09c811d28e6530aa82c5a527da2722a66c28d2a092cb61468b2c942b533450a4a0b8512282aa82c2871661373ea828dcf050e2cdaa82cdcf14351dd62bd87752966540e16994fda9fa0a34144898ea9fb26841438a40a99b0a244e354458e4a51143cd4775845a1dd2a58cc5b2682033c0b7949aa95f02bc0675229825610ea010c0150042033a3bad4b329fa0b241148774a1d3050c5014775a96615ec45385750a9e05c40fa94a70e5a1c7c39585c504b608042cd80af296e179428682dd053a183492e94cd03b60774a80908f056a0e443218645096e0d843ba94af17ea43a491494b0a95f401c7648efb2052404c7bf83190a3a14e42c280048eeb52bc3ba5501869e01b2a7fd4b329fb52d49a0c00f268153ee50b849f143d22ee16688ba926b0b2c49a54b3813252caa7cc0610b8553de29585c2a9eb0ad46d3c72d0e5604b46d3514f8e5a1caca5b94eb229d4a6e94d87dea9e71d1418854eb816e52da5facbf529d553c601f803b1cad53be27f85050bc953863a08310a7571cb438f872b04b64eaca5b54b3a96617fca7054eda8122dce17d8b72a9d74a245fd4bf5a5122ef49448bf4a9d31bc425a842b0569539e0958156a9cb1c7c38b84af29c7195c37b54e1a966537e2c883cd294e1792a6ece0b1f92536e1cc8fbca9b3056c16054d7893a43a2a6ac54306b1534e1448b18a9a30e6472d54cf8b624612a15c66328564b42a65c52326715326071806ca96752cca6494cb00d652d2a66c71f05ea52daa65c23329930d84a5954c79f5a17bc7d554c58a6a30caa61c077006252f60178e34a9671c5c396872b0e3e52f4119910b07ae0f34a52836f063e51a40ff94b30a19293e1668a4ea983147460b53218e824c82a5fc20104b51d660188759040952f638b872d0e561c7c68f83d729770f34a5985e4990b147464254b980ce52525aec6630cca2d72775cdb11dd64ce47564b5fa6022d7a914c73d0cca4e449bd888524520a2458a85b1166952de2cd8254a74f074c9d354a589de5292a5ad495046552ce2cd825aa9630a2457a54af8946129c9a154ad94c60a2451c54ab8c8644d295bd433256d524630e9490a953080412e5493a8ae524c3b085e50a0a410a70ace150a860dbaa53c53b0a8a08caa52c4f10bc92d6e3328b5a970706840cf8b82a947129ca50c49317554dfe28d937ea57f1cb4395872500da117419292bea8af13f4a2b54958e5a1c7c39587172929527e9d08bf6a93b16641c7549b8e5a1caca4cc0ad015607b2a4bc49d15694eb69d68830a92b442c112546da08651b401454938a76151411b5491a8621102a47c01f02ad5236a1882b4a8f70b3ca3d548b85a2522624e93a4a90f0b44a04548585a2))) (q (ReplayFast.packedGroup 6 0x3f5c756851d1dd527f618082fb1711276e09a84409163123c8da46df8d6a067c36f435d92e603fc1ae83d51346178c4fe88b11166178438f871722662e3ca7f89f528e61bdc5028485095a050c508889513ca4f5c8a84895848a0a748a2435d92e60f5444a80ff0b4a287c18085d914361d1438f8cd3299a1f9c3f0879110ea276c1ae89e493b7091417b82591af2066c05f92cd1421119e35981a10926119a44ac97307aa03fca4f89e5033e287c35a83010bc627f426285d914361d1445888b31346171466989db299a1f9c3ef87910faa4c0c38182eb230219bc502823b0522283412e943b017e38b40e081bb0cb212142498139274610fa36fc8950dbd533686e94f317f952d615182b4a93f091412d4b8f8bc244cc3219472942f02641174973971e03fc2ec89731346286c45988b1142e334c4ed874502b645d450292f101fe285c45888b30bc21c7c38b91330dee51cc242882f274a525617d89e492e725cc5c7512984f208ba4b9c97301fe039438085e1059224d489994730c860abc14f912904fa096410a91e6a2531c0413c8247010208ba4b9c0ff0e02178c2f085d90e3e1c5c4b98a7d17ee260c5e98745226651cc4178643176a2e1c37b82fb033e121418887e70f221f740df81a302862fbca728be092e703fc07287010bc6178438f874712e6096c13e82590b4a085405f80cd01965254a5989452252527c4af54b38e3e1c9401494730c860a7c15a812b0c515256a4a8d79005225ec4af896b090e0dcc26883af294b20344204973813225ca899c71f0e2e3f2e37a8cdd0c8638b24b9c0ff048a09e43a387010bc21c7c38b82330a9e15d4a528fcb0fce4244268848522661be437b86430cae25cca3954a58e8e176438f87170b8a44a471686430dea1bdc2d2848509a2211443685f105f62e2a9d1c3f1142147c63c684b6971f03fc2ec8b8f1436334c3a28a1f142e53ec268830127452e3e8f880ff0e02176438f809913b213d42928233047209e410a82c904b202fc8f3949525362e3aa4ac1a505ed2d860f58b60a3e303fc8f88a17143e334c9d082fd04b609144f251f181fe0264a4a809901fe529412e827923e208baa52c0bf04b603fc13c8245045e4a6c1648b8ea92b08cc13c825a971f2e3c39d928921ba1f9c848879109a252525c7cbfb177a2e3ca4fcfcb093a495490d5495a4362e1a49ac935118d47c607f85d9059208a49b88245253608ec8f8529b86020bec5c751f1a742527c5c38bfb253653ca3c1d4a513b103fea5a80ff0bfa533207fd1f10f0603fc169809b045e525400c94b704b147c6a598783114e52d407f871f05a647c4a388c2701360a7442882f496432c844fa550789361342a82c71709ba12b4a8140bd83b6078c05e9042aa0716641de838aa9d71cb4395859b04aa53ac05981eca81b0a34a0654e9895e1bca3edd20b093e1ce43ed54cda2ae1e0a8dac73b05fa068c8da92f6a96b03fc1315483818e468624e91a0a8e3080412c435d86ba4bda3c1c78301fe51162ff8262a85713cc4ec4703894a1c0a88fc735223d4f8609c817aa70f1f5492352018b624bda597d48324152c5e0e984dc93c712c437b4783a40252cc6e794fd163e278c146938729fe0a1c0ad82cf0e3e1c5c58b8b270e82031c251814302f6505c3c1862b217a1bdc92d84ad165d4e1e07f92012856098a4f1d3e129664804a7e8dcf0e822c7c0ad82cf0e3e28ec18082fb143a278ca7f8a03028605eca0b87810f0e18ac3e6888527fe4acca028291041e153c9c34a3b8cca0b3c990854f14754f86a5992011b9e1d0407f82630b4a2c7c33294fd059e17149bd854f05124f82a15c9d9079252929f0d4b302b60b3c38f8a3b28e20beca7f89bf1386050c0bd94170f0218ac3e693ff25660a441079387856a0bd41198043024e055a51dc15b059e28ea955c5430bc9480690094b31b9e2854a7e92ab163d4806a59854f1b9e2854a7e873f163e0b3c9c34d658c860ad258fd3e1285520be38f87170c861bdc392925d053a53a431440ffa99a03fa1a4c041019d03fea599201105e03fc1a48b1f0592511258fc021268252d402080cf00462cb403785d707a62c7a5eec4a70922128c5ee4b1f850e2cd458a8d65163d4806a5983492a0620bc2df825b015e4804a5b5503aa060f4c417550381fe0d24a598a17133e2864168830129c21f9c3c880bf240227c44f084a7243548069a0871f296a010406780af015a0bda417c349105e47c6169944494774c0490091f0905f03fc1a494b31b9e28ec50a94fd2682316ca5a806f0082540c41793e0a57b0a3495e482f859e1d044175503a9fa1d049a08c5b296a01bc02082d1105e50aaa7fc71f0e2e12c4a71482f82b605f4332871f0e2e1e043c387cd110a4ffc34582910c561bdc41782b4a81b0a1c59c52bd850e2c9a51dd4b3069203fc51d8a14a53f280c14489c294774d04a5a8041019e02bc1e494a504b627662c885c281ff53341a492bd0bae4a7ca7f89d90e7e02fc26b8845208e03fc037823881ff03fca0680d901ae0b4451d54ff85a653faa4dd49b019d53fe05f89d9257a175c94f82c90e7e135c4229047281a01bca7f540d81fe503406c80d7147552c615682af0c8a055a94fc349288a0b4c4ec873f09ae20fc40984cf296607d416492bd0bae174c38f94ff00de010401080cf2162) (q (ReplayFast.packedGroup 6 0x74a22853aa29f0b3454c453b87aa14ea8a4c0e50229429617d8b6c9dd7151410f45f38be62d72348c7431dd514ee00e82630b82164429d801d06ba03d49ce944928e24294448914914222e3c4398690a29314ec9ce835d0b221704a24871f0e2e0adc37b934d229e4522943ca31051228828a7c71f0e2e1bdc29d82b7055e04a49ce835d003a42942c883cd04b22244839947126ae170407a85e1048e0914a1882a30906141c25a81552966013c75091478eb236a2852c1ef274e51c408a914701c2038c072814f250e51b2417c82f16b91a467d58ea11b524f9c7cf453b85920d7438f8717229e14ec85286f522fe0b5c38f87170dee121437a85c10b22169429d854f003a0d742e2872526ae4e9ca388259079a0d9c1b0845b2556179483994c9048e09143489365296623cc9ad88eaa6cb055402646918e3e1c5c37b84850dea16442d2941f291a013409c8690a6b71d0c9b284d08d231a445739475145e1d149ea46918b8a45649f68843153e1a4456d514f8e4a515c00e8259274e0d748a782a527560d740f782daa29f00749d3935706ba440416d81ef022a03948a752ab8a8a4d6a8e2ca2705962a5a8b1c14327a941be55e8ffb859a2a5a6dbc1432901365e9d3876090e7150c1e085e48be721cc2f94cdd953a0b34574482f90e64f5a1bfc0a906fd1eae8b18d12803b0f5c3d58cdd06ba20bc32186570c96512400e906e905f51343d5c35d0b22170412b87ab0cae192c93594492a3d1eae3d585c106ba1c7c38b8725056e1bdc9a686a528923fec8e247ab84ae16441e6882f26e24a1ca3494ef184e1eac32b92aa9b1f2a2c1448ad08f5716441e68257105e4dc42f285c10e2e1eac8e2482f8b82547439681090e5604441ae8545278607b42c883cd0bca09940ff931f07aa095c2e080cb019a03d438f87170dee548433e82d70a16088c286804f0036183441781af095e11bc93581571b6e35fc6c78c511b2d36de3ac95231d6636dc76755239c763b3aa90c54527860444a248ffb269a4eae0c882daa747289c1688abca7032244794506f942241ba95fc11d08321dfa837c25b0b36080438b871f0df203340658e2d2746143412a949d0a86042408883d527564afc25a90fb270100762a2825b04f20074837551faa3a4dc48a4551d86ba192ca24864303fe15145089472aa370adc96682aea38b1c7c38b86f504ae4dc494385910dee032c066835d289245249a682b7056a080c16d81ef23894aae935914986de0f349554f6f8a423dba7fdc545276d38fe28d85151da9365628b851d0a463fea6c7cd8f1afa365401e8e3e9b8b00fc6dec537245d36de0198e3e9b13452429085231e9d360e2e08cdc9aff36dc6bf8d83082e36226dbcdb7084610646e24db79b7a106c6db55198c2218daa8bcf471ed2108c72254bb808e10aca73541fa976507c25a55158c1e18daa89c2ab0321544617d8aacaa1f2b9c1448a8caa1b23cc14488ccaa17145c82a550982ae0ad2a46c6f1096a52ec2418157291952ee37884b5090604ac09a82b4a94f015403954938e3e1c5c37a8cdd0c86450a734c2fb1cd14f1e9e38aeca8eb0bec55554578c9612f295fd045257d29261668a48a85f14742888ecaa73b1c5c392945aa26738d40bb8ea09dbf3fc4818841720412836101939c92cf015c02a8ede88c7189c231493f807635fa45dc51b1ffd0d7645d871f0e2e0d742e985d70bb20f4c13180cb04b61bd437c90b10402095432b8b2d096a0c949c0435d91760d740f7809505a60f340cb8195274e053c065825b045e09e4a49435d8e2e22ec07a871f285e17742f1870104c644cca4f825b0dea1be485882790c56192c242809907aa08cc89482c912ce0d742a78a0d0d1a2214848915905f624fa4b3c31f12cd50bea1788bb2897043c131542f9176529ca5d541781521eda4b3cf671eae259c1cb8f46a7471c7c38b86f519ba4e8a9f1c71f0e2e1be29d1c6430f354a1e1e69456a3471d148d191aea3c74a1c91b4b9f89162e7a734c19f24b12d86167941696b71cb43958a4da552101a0f5c1eb16c20b4452649779cd2105c72c49738cae10ea4b3ce8f1dc23d1c6cf8523278124be38f872528e922ee2c885a50e3e17149d182650bb217842f1870101ca22ec04a82d323c6508c11780bf2162153c1b38279042a033406594b3064a50bc1ea8851032a43cc241813927c624bc4c193ed130d24be3a082cd125e24a424e8b3f218124be497896712aa24fc4bb86650922512a45dd3a30bc622ec12c9073048a09e42d280f50e4a02641ea93a7046608bc2a7857d06ce0d84164845b16b625cca7d4b5d8e8a0c525adc5d90b8a2d749f6937b0cc62d6a5aec74116ba4c8434788852122135c17d8b84a9f737d47a38f571d1e537e1cc8c3d8a4630f249ac2cd05a2291a45dd3a30e02178c2f082650b2203d4858809907aa0334065825726e20854a598a110afa08a445d8973126a3ca245dc31f11764f8e7d08ea11f323c34440852327c522ee16888ba967f06840cf8b3ea99b192c15b53d78e8a17da9d1c5bf2745346e7b18f471eae346c7af5197a32e17d29d1c09929bd48ae9159176a7073ca47b286851ed14b360948156a36b1d0c8cd480982862022775d38322b1287e3a384d72132469a2f9c7450be50bae38382ea94373f643428fd494230c8418f836e941b) (ReplayFast.packedGroup 6 0x231c46288951f95360e6c19444912b176453f85e1118e2314a3990ad112a44b2856c5a50b8a4744146801d134519b605f82628cd31f5424f86b5033e482c17f930325ee442496986690cda42b2af9c23b048a1f6c52a55f1851a268aaf7ca7f2bdb16c453251698c1e04748b455eb894e2a0aaf4c1a707f211f2af3c4332bcb14bc19c55e388a60d62aefca65093a1354422886d108242f4aef4297a4360a5c52a95e1999229e2aefc289148622443a282c9013208e41e6854f14da172c2f885a5293e2954aeec263017e486aaedcb6314fd55ce0219572aa8b1cf43f187e510fe21b4aa2868e904b075c0f28190884b134421288251081576639d81a10926496297fc0d925fd415e1cb9056a53b0bec8d7819f25390ba638382e8a8871b0ca2152018e6e4802aebc0552bab14543dd5197a32e135285cd0b923e90a5630882df0529574e32586a6a4a30a2c2e6874324a24fda930d26102fd57462ca8390ab9f0a245a355cd8ace15cc28653efa7de07b2ae5c71d08b94d969b28abaab93118c7b882aea95356eca5455c78a4a56fc2e155c58a2a147c81755c39f323e9c20c8e4cab83343412f55bf89f213c42bf55adab5a3f7a27ac4fd09ea15faadec4ff09ee15faaddc50509ee170aa13c50309ea170a65cc74102ba32e4a1355b981360652adbd1430c1540867388ff108324082720d4670de937467208dd1036e37baadacba7093e2e82ad9c0fd273d56c69b49358ab5f14843e59514ab5b403420b900487db047420d860f07d956ae2969326ab53012406755a7834e04daad2c51726b248b46765099a7ee4264aa648358cea1152414c835105151aea35817aa8a7193431e850c969f0c142f08730839b073434e84bf098a2d3c1658ce4839b131425f8bc317a618ac38781cd0e0a514c1658b4eab2b06acaca46d180821b4293ed27d0db9568e3a7874b0cb556860639258ab3f0b34657559d89764b7aacdc1ad0d920bd2684cd4b0832342293dc301094a49ec38155998a4e196aabec3230a5655f2acbc04b067156560d38028ab270b5c0ca559187e24c7c95284570e3a19e40ed90450a1a0e242415207a40e0c42ac7d255062156360ee8482ab171af424151ed835a47b2ac4c6c10d8a1432a69d4d31771561e29084130daa54521f3c51f07cd561605c8390a91f0044a4755838a7a19dc2864bd58c622f5260cc0491831000e26284c10005560699b8c1eaaff164c2ca847aaafb16542865579807255e484b832e8707131426080a90b1e0e0a1bed3371a2d000e3fe905d100e1fb41be8003065d55e626284c12af155ee20e8d50a31b130425f84a887cf105c198918d0982130c30783e68da302c401444a98da212a21bdc4c5098216141bd5337898a130c99b557981460df2abbc03d08320cb4abad18d07d31304261811d07d155ce0958028aae319d4873556f80ae0d0aab6c2df04ce43baab5c46f0816101c33b924480ff01fc3b055698b0a0e02ab3c52304111d7601880cf01ea1d72ab2d36310054e2624f830123bd0ae63a8912085270ae410282930f3e139c9c455638c76191c3cd55618cba1c94163820f050547a62dc91e89a1b02ec6865037a06e0892aafc67908b54c3e19283f522b539d6290930e8fb3067c3ec920a9cb739d472d83951cc955760768222aaab41ccaaa838eaab7188c30f8730aab319dc398862308b9555e68990732aab03a483355538a82088a8c7c6b52416022c36e47c98c32185c39841d98c22048c0ec87c907d5339e06f918e99c7339c67181eca4571d1c91555518ce619c428654678b76519aaa7c57d05aa08e22fbc5cb0bed4b667d38faf082e3e62081d2d9020555361468b5ca33346645ae55478aca551aaa5c649097955265b2928316010e1e1c383c6aa8f15c485b55458e1a17e2201c63b097901f633a845a80f7100c241400180fa000403d5541aa822a3c14389b6a53f4af494f55438a8e1cc2aa0c28d0512269aa9fc75109b954f697e802922b6017c141553b93720a3457646ab888a1aac21e4f61a5b20402723cf491ec2106472355398b3a0e2aa9bc71f0e26182aa9ac5610ada42daa99cc4104b554c6389871d0d4154be32586faaa5b15ac2af90b6aa57158c2b790b6801b00346ac51cf8e8a473c18755298a46106408e9316aa4f149427c859321a615fa9cfc0570bde14449cf53158e864c52a90c11d02363dca720c1b503723902a8fc52d0b8552ae05d8d15257200a2a25c657272944461259110a557166c9554e3f8a4638fa45dc5a511754fd635e93f4a84b1ae4a5553ff859e4ffa92ec6c924b94c7e33b9424914307c445051ef8ba247ba110c54b0441460e2cc931ea0cb05ac8c14e158642419219ec319067928465088e14a6cb0a24543401d803a4d94a25539d8fe20caa9b2c01d06ba4d949ce85c1011a548432b8339021e0f3404b951eaa4b3fb471183992025548638f87170dee0d7400e9365273a025c15b934d021e0f34a8fc25920e62244a6fcfa11d42380ca6f8f98975f3a1461e8f228d071a0c5d7551d8c960b6aa77c2fb16dd52ce17d8aa4a91b16641c55481816e0bb409881aea88b2254716541f9f7a30f475653d5830a07b29b2c01d06da4d929d5c24704b14d961ae801d012e1c94a2b82da97b3076c23f4b03892212745ec463985f62c0a29dc51f007a108c43b8638803b))))) (q (q (q (ReplayFast.packedGroup 6 0x41cc13f4d618492096a6adceb31d8e106471a4d55931a0a345184d4f819e098a69cc0b3016a168a694cd951c7e3ae42888eb68c7718ec323850c99f33b2c3428ece99ef05240c94cf19d4231447cc4ce383aa064a66ad28320e5333e0b58458998b39c42119030998742044f94cb39c3e105c7144c9b8a8e19d41ac487790ee18da3bcc5010ef1039e27082ac81c3039c070838e99333b941338f0c88030c841a8816b08b210042864c6398e6033a624cc3d1d41311e2ec80fe98530b344d44c018a5613825c4c263015e096a541c5bf04b529f6378932692931bc4a7b48958ea219d435448798e921bd438e84bc8f97039414147c78cea11623dbc74b22d91e7612686c705f11de6124908687cb015c18e905d0eae0f9498d44df8852137a3b7c02d2b651b5e2ce8471072118ce2b595508b1b34348c8838c8b1302d41df838c8b0f11c4a9c44e7844641840319066806b0e947ba839f1ef600d472583a71efe413c1b39179086a13c42798cc31f020da41b3858d06320e7c29a8f7d1f0a3a646d185890c1e02ec9b793671e1100d627383a70b0e00d22c6c35b1ef1161e2138f7e89cf161c00983390a5213c400f84e7073e16262c48f808b0f16341cf83a70c6600d627380351d323df40fb831d023a161c1ad93591ef2015c9f3879f01861d5a319cf7b07023dfa0b0d35902c21e9a2c6c4e70a0213cc19c8011073e161c2c4c35b1ef23a647bd838f2aca0ecc67b458786ce3e02273c3691b45137e30d838188d6102a060c0d9098a553494687e728fe03020a8c1e303aa02440a8819081831f9443687e710321ddc14687450bee172c06c8511076e04042c280c10b6e4144ab4433389324d2214ac0c70ef10a4e25391cb024216943c4938704b507e61658289105d04860cf82ff0381032624993d881430a344dd409fa04e17bc8144005800a33549958d39013e353c67880a118c60aa46478d612b0e148462388788143027c6a781b719e1027e67880c91ac2001466a932b1a72027c67f81f91ab61b4c0908c63191e183c20d80a083f303240fc809f19fe001466a932b1a723584307934d24d6318c2078c8f060202820fccc49000a335404f8cff0366318c090cccf09e645e2064c00519aa027c67f83030c3a0a8c00995e68143148401d87cb0c6d00166478cf10522027c67f80c9196604840028c63056a00ec9968c4901420a5426f87b6800b33c465982df013e33fc18f811f0e460c0c38d934d086a356c1308d75211214742c3932d09de13dc2948e411ac2355430886d30a6e252400241218242353c67881b718c5048604f8cff209e04840188c290272353c0eb871b09ba33c40648cb305be0a4408f872306060c146b082af0dee1b54164818b16162e2452b82670e8e4982090cd4f03ae1c6c26e8cf1019232cc16f811f03ca1c8c18181e903be0a4c67182ab1ac21bdc308883d0a421b543d28b8910ce126431b40c999e2027c67f8303060a345469480c9007600dc6318c4904ae31046ad84f10a3a081c3d190af22f2353c36b907481930c141818d151a5204846ad858501910486182830319e20a4404f8cff04ae165c6248255002206e46a7934d2bce0ad2064c31b19e20a4404f8cff023e07e428e882d0412353c3d480c91ac20ad4308879d0a6e4cf46aa40c98a3a027c67f932d18920e7c0d9838118c5027e04f8c8f1506335401f852306060c146788121019208243d387f5052a32cc68a8d2907320cba14ac2090f3e1f0c82c80a105be090c3e390e109ce34e469482990c3610a42358117081504866478a8319aa33c453e8d5b013e00fc193811f03ca07a40eb81df189208f412b8cb305be0a4c1558ce2819306e46a7409f991e2a0c66a803f0a4629f46ad8c01023e0c0c1828d610c22326c67882af056a20f43cf87a520b21f0c433809f0d9a18dc319840f019232cc68a859704aa16fc6948cc507324d94169948e8193184416f82951c3643bc14c82bd057e16242c6826d024233e204fc03f107a1e9c3fa879f20b22a0c66a8523023e027c1998d2926da3264659409f807e20f43d3876f14fa356c1818305081e22546598d150b2e0954694809f198a0e6406480fd291e062c6144895881e148c01f883d0f4e1fd47e58d4f0f3e41645418cd505be43846948895097142b629286050b853f2e20e927e9937323c6248cf114fa356c12b8cb315063354308803f0a4620f416f879f0f4a1f1c82c88671a7243846948595268a4cd444a8c9b1a9d3266ab68cc495070c9c6044a7d94fa326253fc46b1ee10e06051858522be46cc3cf905f0702117c17f8f710f8e34e253ec305060634546948397187a323a44ac417083a34e42358d4e8117225454191d5225a022c53f8a8314ca0f5453e95df29112a0e04595f114fd29e600687c88997132c91d408b9466022c14bc74b0b7e15ec8b6408b9506022c53e8a79093e0c048988841217a44bc14b4a799506022c53e889501ca57cc833408b81162a0c1e995ee87b348cc151408b81162a0c39d8a652bd60c0489793d92bc24b0a045ca83112a0394833823b07b229fc8ea8a6514aa0bf454195eb2416022c90048c589e6170a44ac5d914fe178c5368745112a2a0c18088c514ca129c8e68a791992295496192f7017e22343ea924704b1231e14691d0918b176453f88952bda2a0a44ac71f0e2e) (ReplayFast.packedGroup 6 0x3f7c7f18db900ae3acc01880770ece416482688811a663c4c7788257045222dc1838f98804f0c8418f836f09ea05d40d182e108960a342f5802690d338a41cc9018804f0c8418f836f09ea05d40d182e106463afc6c88ebd072a015c76486f1004e1d86767851f0f7517ae0ba8321063e0dbc27a81a305c2112c146803f0a46082465587a70ed6009c2328dc727e2401a232c323064a0e542089010804f103c190831f06de13d40ba81a305c20c8c19280050de251cc01381e799660e644579018804f0c8418f836f0afa141c013802309fa005ca1b80cf24c20b4c3b0801d0cf6079c8e5444b8a060c7c19183251e8e3d7c7ab88ad072a3d9c7b190ad0de23a3c7b48d8918e10b862bd857d0a9e25544af85eb07920f5439e82e1129622ac2628465284e258414685f91ece21ac225886891473d1c61e8e8e88cb252c26288ab0bd64dbc4a88323064a0a347af8f5708ca418a0d1c17506420c7c1b784f50afa153c3a181a312be4fdc421887f280a24a22f5c5cd0b96242c981894a85c319743319433129d068e0ba874306420c7c1b784f50afa153c17085eb09aa211443688c30be2068c2d8898a83470c8418f836f09ea15f417081750a9e17ac26a884510da1d0c46185f10b4a210485e8323064a068c4bd91ed2bba25120d1c5eb09aa20fc40981a3124649448fa88b3079a25aa0d1c5eb09aa21144368743118617e441f8833099e4c0c451936d12d6068c4a248c38b9a172c4b59303124517ae242849b090e262c99e897a85c305d4170888521224fda170c2e10cba1994331943312590b860ba874309ae0c8418f836f0a9e05d43a186870c561a3c267832505c2103c24a92c31c7622bc2f584b4916f536c70545eb881e0b24190831f06de009c2818017064a17ac76f90ad275221440ab48af863e0c8c1928fe3082e4042456c31f06460ed67a383971ead0b86422886d02ea1d0c190831f06de153c34382e1076a17ac0ba8321063e0dbc27a857b0a9e17c42e585c9115a509c6e5900b1fe2015c019851f068a1ecc19848ada7524cf425781dd12c517ae0ba8321063e008c00b85af072e0e7c7ef8db91c1e015c3ae8eb2876b0c8418f836f0a9e05d43a186870d1e0b84422886d108242f441f862b097e0c941da8397073e0e6c7f38f470bd6213c232896f226e04e4453c30703850ed6190831f06de153c0ba874309ea15f42fa85f10b960ed41e6940512550ed63a184cf11450b86190831f0046005c1918dc11fc640047ab80570a3e1eec07a80fd263505d6190831f06de13d42bd857d0a9e0c8c1928959130e22dc17088af079a0f544b48983130205d44bc848706e613446e08fe320224004421805710fe0ed4343417586420c7c1b784f50af60c8c19291ed12860c8418f836f09ea15ec2a7857d05c222bc1ea898113060f344b48987116e2564191832509ae210c420887f217a1a3c34381751b823f8c808900100ae0ed628f84170f7505d6164819f093a0c7c19088a71fbe36e41da908502b205d43b088c2914f0e6490d42e192b2008c18f8017064603d4456898105c23d1c7ab8399019e37d2170c3c912d203644c388a712360b84166893285c31d041e48969098a22dc347932110fa1f3446789751266058c940876305220b840cd8e1d1285233e19083252866115c499815903c6558245bc65d0cc651f2453c0f504ca229a456c0f5130e256426793b907b621149819047123603d418f8323114e48547a383991ead22a6865807891470a3445988ad27ee210c43f94051151142e38e87130d4913d6190831f06de0c8c19288a30592234c47988cf0a160b2c45b9261032a214427a88e502a61c74471848311d20f7c7f38f5f1b863bdc7638523051a4ce227ac8f306420c7c1b784f505922374a1388db1fe23d9c6e58ecd2016148c14688eb80ae415246ec74928b5234e190831f06de008c00b83d70c0a353a451c54f11460f4c2bb88eb11ee1cfc9dc884310fe4e4446748a38a9e23cc46988a328fe42641e488ea91a723cc3a283cd07aa237447585cb2742135c42293ed10da16942fc825b2a1a091417d88d291b7236c2d888fea8ff237494688a2a8e70c7c19294459c763fcc739841920454f6638e86f4a7530c8c192958aa70f195c37d536f895a4cf29b6c01d23a94d9e3ed85a5108208ec85e825f017e04829a2c65d109d260e9a289830e86261a9a2c73d0e7e260299ec323064a348a877c6b505fe43ba995c0c702414c6e0678e18a5ef0bfc97b504b818e412a981c5e306420c8c07883c6919b228c14388cca5870c7c192927fa03a3fb420b902aa4c30c84192924782d2115a91dd01d1fda1064736496386420c8c2e285cb078e258a37ec0f10df947c627784fb0abe56da8e6c623080944b68968ab88faf482c3eb93de9eff3dfc55d51cb8dde1ba439851b3a3e212ea8c2c52b1ef12cbe17f8b2ea25f193c3535031a06226b2896d409157d43be24f9184a15f1d44354508188da1b2a697c3a3073234ba83ac4ef0b8541462c885930e6140c61438a869f9702b40674f858c360ad22d5c4ef0b553e069d480ce9eff0a344d64f7d848a09627bcce2d0a1a165c8334f0997be3ae6a048be69c971bac37784449c7f1d243544e1f8b22165c8d44e1b8c9e14c25c6c2fb06022e326cad283293a365269fcd3f0661368e0d08bac9b2b)) (q (ReplayFast.packedGroup 6 0x12fc172874705790fbe100809504b60f442d291d712fd0f464ba80208387070c010809504020f4417d825b1e0216fc144897e87a3070c010820128e2096c2df80bf05f61d1c04a82011e020a244ab819f2341070e10182010042451449e8203040200848a2809504b616942df893b128212741f740c98cae055a010c0c9004235bc2bd88a480430b24100825b28e20b4c16a81c3060224dc464898902b61d043328020847f1b6c18a4021812a080c10089470dfe0bcc178897d0d5a066c260823f12da00841e895ba8387070c49b88c913121d04a7086db92d61f8a0e1c73b0402096c2d29471017e080c9ef87e70fc21e4443a81c3094e1b8436d862b056a04e40dd819b033e0bc449d46e18406080435686b505e624ea0e1c2030386239c37048d1812a080c0ff82011e0e3c6c1338ee28193032447d88d128e202fc39d829311ad239e09c92c4819323ec18080c8857f0f4c25b40c98dfe239c39d80c8857b0b9c15e82bf22f5241606c810291970bec49e489f893e44aa414c48d113d1c06414889e812b0254380894c914b56eca5f409584020254492873b0602096406480bf121e242437f8293120902564ba80948193080412d82590b4a02fc06445f5a17a1f8418640958bea1b8c4828095122e1d14101819f05f60ad4157813905920c443f38791114922e635e86f68beb24941808095040617d49ef87e70f220ad409c88b9120a1bfc4878493037d22e6180819f114b06ec05f94708beb025410182c9055d025604a89250602245c04a89250c561d14452890f0342124c35985f4914b245c04a89250c561d1437f8905033e1ad44a785f5a4fa02fca544095812a232a174c49d225502561018201228a24140cf891712f21d142fa88a504b202fc174809511710ba617481bb217a1f8418882d10c96247a04ac1ff012a0b4c11745f5840608048a28905033e25e43a280f5051a0c4c3f387e50f2221b44848021018e4bcc1308ddd1bf606ec25185a505d2315c2fa4979840608048a282fb12090ba60a182e892eb0804541490d83fe3b72174c65712190b1617482c4929f129c48446ff835a253a371c20304024512370c6e30dfe1b824b7c0171b0525ae332815b0f0a1f3c43f817b27fe1a2c09c92c692d3178ca4e4963802e192438e95470979258605891da92bf17fc30387c892b3148c28a8e92861f1cec902830e92ab033c8ed804125d525466e89154929f080c10086c905f1253601094709297120c23e86bd09752516567940915a9250e5688933851a26c2496c1771b3d24ae3a29270925314942e1463d802e18f432692e2924715f416a891b813208e2485d19902f523fe28f833091ef1d3c8b648f3a3a6077470e48e98e9e4d2a1efc66f07bd23962e690b927ad234e2e688d291c71c7c37b48db8ea250b2469c20f04e9233e26088ce915300cc45448cf828651aa358c6b10d5e13b2457c665115d233635f9134918f1994166868a918740f470248b79eda415c7ac48b58e3a1bda459cff51c260e747f248af859e359a410c8211f9a3f041ca8fdc8eb71d6c03c48ab85a25532450c74105a2458a1efc3df281d21ee14482cd22ed1f6600e87ca8f8b1d344504793988e182a36cc2d127bd08fe2e8823e8b5f1b64420455d8b96231a192c6150649141e0ed81928a070b64adc44fd8e8a0a242fc44658b964d6a225c5cd0d210fbe2e682890d210dfe99f8312867b031c3c9432d86e621ea0dfc1a1037d07860f08730864b048c16f82990f8a4382191c4c309820fba190c1f7006e028c90f431f83ee14742c292cb0411082e1ca8f5683fb3f9c20a8e5683cf4a9c2258fe3073e383a013d5250b5e3f8c1ce8e0e8047404c8708f14802f009c01181e7002e378a0f3c02303ce38d40d98eac83cf008c27e81e703fa3b240dc8eac83fb00e41918ebf07320cb43f988670fda04e405183211d7a0c947638027090a082c767851f0c1e18d40fe8e99054a3a841b68cf883fb183c31b881b20be1f0c0fe812317fe0a64989833d197e0dfc3ec420b886e25320f3c32300463afc27e839900720c947638503063e445420b8ec91d9e3ab41548e990c2a048c0f3832f0fda1f0c17d829883cf146c28a8ecd1d961bc4856402389fa0c7c191832518a2303c20787a70f421fd48298d6b08ca008ca9281e7063e0c8c22592a70a46141c28186f1189e42b4a13867d1156179c2ae4023804e005e0118017041522b620c8e6088970e5c22548aba02a20061cc8e2489fb0c7c7a3831f1d6622ac18f8801063e3e6418f83211fbe009c27e88ad04ca0db47f78517040e1e7c8268d3318f63bc2456c8cd07ae5432455c31f1d660c847ef802711563e64113822d1de23fbc29c8517040e1e7c3d0904d20a634cc144855891570c7c400c3071f7917ae75f83991bc516be1ca83a31c3113d600e91a888970e9470c42e1873237d20d1c51b100105d66dc8dc1072e372a013c321063e0dbc27a857b02ea068c170844b051a009ca1385eb0b6226141ea88b4804f05d4190831f06de13d40d182e108960a3401385eb0b5e22ac7ef8db900ae415475948ab86420c8c1cb8dc12002015c0198077041a1e841048ebe8bd705d4190831f06de13d40d182e108960a346e5900b1fe2015c0198077041a1e84ab38ecc804f05d4190831f06de13d40d182e108960a241468323004e) (q (ReplayFast.packedGroup 6 0x34aac4d0f801a5262685c00d2ab51f2600687c89a07003481b4cfd801a549a67dc00d211932de0068d1e995b00349194c9f801a38524a0c00d1281327600692a89277003449d4c93801a48d202dc00d00b51fe600687f8990300348854c79801a41ea63bc00d21a5247e006891e8d33003434c4865801a2192626c00d20d51cc6006873083db00340f64c2d82862d82475c2fb2b1e454242ec00d2ab64e62397c9870d4918d6289863510ba156a266c49d0e5d1326880865a898f0b44915400d992613340068d53098e132463684b490ef017c11591bc899b340c1b484cc8e57183c43b44cd985a324c26384cd11d631dc63c8d5907b618146af8c0d187a31341cb872a98f3148c26384cd26f24d643d09053193a0f6a63bc4c7099a340c67d83671ab20f6c9ac85170bce21be3d0905310dd23ae6168c9301ea23ac6818cfb06ce4f9c6ac48eb81ea30b46498523267223ac9c24c6789e615fa622c031245d306e018938e982b37ec2864c0d874a30f25d8c03100aa01e25cfc53f06b1202e01b8e748e4f1484a8c472180a61d6a38cc03b245d00363938485001a1c8438c94e2891327dc24489ee8fdf0574970400d801a131c264872f29422eda397c48b093e2ec2395c4c9099a1fba393c00d0992202c282c499173d003600685051a5900361ca8d0306ce141469683951a0600341ad8d18801b00341b48c2c801b356400684cd098e0f6c07a93e7192514168539062801b003426684c90a0a0e2c696400d801a0e541cd872b0e32342c1b3860a801b0e541ce831b0bce1cbc39587210e321c9c3028d5926f231e427d8c0d06d20d8c622854d001a320412b8c9f1a1e07dc65685590b1e215c430884d0f52183c6888cfd22ce319a606cc4d1ab24de46068c1518ee145cad84c0d9ab21cac3938c0d270a083c2a6835b04ae306c6408cad0a2e099c82d4c0d9ab24de4397872b0e421c64393833b0a9a003464f855910c21ea465b8207181932de6ac9379193e156443087a91ab24d646494c79873a31343028d5926f20e542f38cb706d2320428b8c790ab132de1ca8cb719f734641ad8d02996f1814010850506760dbc296850d04ae18346ac9379063632dc0fd858f192630b428b92cb26b1327e2898517193d141667d84f90a0214144c04cfb8e32418c8438cfb1a6e0e546854cfb87420e6c67d508789e2141428083671505418e26484cd218a418a842c139087d418e6af83a71899202e26384c923560f445d044698ce619c4392898125f10ede18184c70e9a1afc6b343ab83420dcc1d5880b102620cc1db870908d141167bb86a4a08719bca074fdd8022006405b809d031a4f527e6c1532b253de624d93a49eef193c31f850c9edb0a1c54648778a4600fc20b88769eb310bc6984f1b9af20a8a187c6b309260c3a783c5b1105d3c062498dfc9dc7129c995433d893a0cf276fc90f0321300e0348c029c8315c42b2850c9c77031c8514e2d835a1b2496f840905e9387624d84d4801b083c88585410019386607780288397072c0be4e13a7d244026fec1a123164f749ef44e9807e13a4607437586ea0d126fdc4ff0a8214fc0368028983b3acc6c880331d9a307475f4dd18d7a1bd26dac7370b624a3a6c1c42b220535be25584dd03a61e326b3c5432a851c0638083de9a9f026caa74017802e52aa65fc0171ef132ae00b91848c77005c31d4ca5802e519a650c01723e131c600b9284971f005c5c74633802e18ca3bcc0170ef1315e00b9572987f005cae64c27802e514a368c0170da12ffe00b8e4096bf005cac44b2d802e5642581c0172b052a0e00b95b694f3005caca4a0d802e54f24e2c0172a55262e00b95469313005ca964987802e55424c2c0172ac5260e00b95349303005c8f4497f802e27124bec017141925ee00b9492817b005c05e4979802e2cb24bac01728d91e6e00b879a92db005c6134957802e4bc24a7c01724f1253600b92da928f005c971414b802e052a4a0c017211d24f600b8e2c9277005c9324937802e479a498c0172285249e00b90ec924b005c84347af802e1eba48fc01721a9066600b8198922f005c85b490f802e410a486c0172089020600b80808053005c014450d802e1432162c7e30fbe1f3c3ea82c4921305746da48fb8c4611b420648ef823e32940f641e183be078236dc4f30db50a2e39b828a865b123c19644fd8b9a13f2473c3012bb1235e08f8a7891a30e64abc48cb8d7a53a2464c74709ad22962a395e280ff059c03f407b834e01ea201c67108051bfe00b8265012a456a370c2d116bd1b7e17f86de8db713eca48428b8516493a356c2d126410fbe24d8c3e868307ec1a043d189462c0a1aec0ef2a010b9e165930085cb1d04a0242bda3224f3201acf77006a37f2137c2d5055d09ae9dc82cf12d6210a010c94d07aa00820e1c19f25e507063a6922081930ab406482ae8043080c1008021228a070446583d10e8e025417d89410b9a0a24a5f85a523350706100802107de0704541809512620a24174892683830fbc0e08203040200848a2809507a2250414482e9127507060e1809503fe09bc0e0826b1db9070610181ff04de3b8c0e182e705ca0fbc486874703fe328408f84bf004202541008289129a51c412d83d1017e23bc4ab835d093a07047768789268a472a137c1c307de234404a826d04de) (ReplayFast.packedGroup 6 0x4f9c6e3538fabf64e92650c02113121a7489a45d38e96328430585d32a493fe64c49528880302dc12a4025804a10027f4cff9271e3fa44bb55fb899e1274afd5601993a24daaffc43d193a1aaaafec645130123ee47d84449f8f3f6c75795a51f8d4e763a7939cabf71264ada55f9a6520ad2afbc25920e6009a9ced39d0c1534be67f8d2f047916be39c85af09a150e62429439099957d633a8e3e938b27143984c4998923e62af9c113021607b2265c4cb0e6157c600295ecaa97261caa555ef8e961be2af6c98728e61b9439840b981720e32af5c56d0a19578e7568c531f7957867438c531e65577ea8b95db9d1e57666288f46ab9b001434c55b78d7e54a2ad9cd8d187a36ba9f6c14f029200a29cec5d30baa4fb29b4c51b273a16d2849cfab1d42380c7728517212614dc9b452df80260f62769d2df08123b4aad8c20f043e320608f8c80863f0c6c18f559f8a424152acaca7908f9564615a8409288947a634a91e8ab1f14ac32d558d8052344c03d558ba5b607b2ac2ca792b09562600f8d12a3d334dc7bb4a9d945e0b2c54e4a9985962a6202dc05b23d114162828bab091a2e82282c49d0a09525e24c9496ab0f2ba45558e698e8239a2ac1c49115bd55e63e4865a9a333464aaf850caae719e42a643f582d60fd2ab6c50d26db19e49b65569a0aa3a22ab3ca3511ce28b2ab2c06902d20d62ab1c90f05b5558627784fb0cb5556e04b8890a9a353444bf555982920642aa8c90d2a55551e1008183189a012c0f6806d016e00a2aa1ca1f157154f66e5902d1d9a4f9c805553995460b345785535944e2ae42638abcaa5b3a3c6cf8f6527ce3d4a47dc8fb088154ae29e867aaa531d2c37a46258c4a0abaa93ccad055d549631d9396970f2fbc5e98b87102a2ccaa8cd34917413dbe28e8f6ea6bf24d49af54a9821a52a2999c2cf13514ace0ad93332565338e0f18ce2aa27078c83b8282aa1b01040ca5501a93208ba1fac3f508ad53a6693840120c9538e36386c31c81536e55586b515d553460238194a97f0014398468f8e7a1a3aa55c73f0e6a2fe2a54c107189a020245dc51f0a4622ec76c533f85f21b0c99f54a181620f1aa4cc5411a0525d60a78974a33b1d448ce549382ee54a2a48c395202d522633a88dc8d4b1c9438b86a4a6df14fcaaf486586061cc4432936ea8ff1ca40f2845aa8fb05340145473930e1a82221d32908853b4e3648ed2a8e31d2c305546f930e23a2613c5d3184e51ba96dc01925b551b60068358a8d7458411254679a1643ea0f4c1d703d20452a2dd4271a1e06baa29cc811a0550ce332959ea85b48d41195427822204240f6540fa7f610129ccc30504fe419c0319398a80b018c11153f181da052c0c853efa5060f6a9f6cf77272d4f5e3da836ea7ab17641328095060a1d3c4c387308fb71f6c55253cd85962a8a6fecab915be129c6fe53a9946a2bc4575948b157d4e666408222a723107c4bb538f92ee108c7fc43ab89220eaa9c2c2d3031d4de62c9936f8d861432265c4cb0cf21432714c4231c514db61a8854ca6b7281416689d2a69727d44ca82e713a14d161b783cb22494cfe363850c9ccb0d2c1b74dd9993a43ea6ead4d11cc9374e6e98dd9072e375299eca7305962d52995c42308423fb298dcb5f261729e4240530384ca02542f085dd184e4e5a980c16f1a1d16762ce8730a5f3094c28652f5998a3fc2978c1ed099605ba971c6950d361cc2970c5970a194b6e00f816ea5974ca422052c581fa378a64dc75119361a82961c9c50df1063e0ea81e3215a063a57ec0b301e5290e57e82cb14854aa600281eca54f261c3514a1b94363e32947d20f0e3a38fa942c0210e96260c37a527d8a92088a93cc02124e31d2c4bd860aa4cb48846d852619a6e1432927d12506dd3e267c38f89072a3e3a91ad34f06dd48ce4a584b4a44305dc727521f841e047c681520f8c9648163a486f4a3f300bc9cf51f7845244ea8fad19107b547c63e48cad056947a60b781ec85430a8428651e7930e247a8f1c6eb0f91472e1e383daa37f089c8df51bd8a2a4c2a8d5c18d030a343a8d0d46912d9466e6408224a3333524353852b130d461614d8028a2f704a401446f3922e1bca8b7c3030536343c014477b8ef64bd28b3c98722c7007448f515b849a168a23dcb5f08f545560d781ec96c704b40b74a4f96c6293caed4b5185962d427a8c90d08ad0c7618c831d1ea1450e613872ea26f14843078340a16b2d7c24050838b0a0c6c28c860f216a420a190c31900b20c8288acc9d005106a60d4910b834a00a2846c181030e4232876c525264d435616582d11691434e8f19130a19707548fc50b98e9e15e48b650b79af2118a856c149029e1bfa853c1ef01ca07b2851cb03256d1b161c286c52b1a0f1a847c2510352483a846cd0f23b5421e38a84dca0f71d348fb506baa26065a831c1f102d2064a73bc06700c607b2735c42b21c9397628f916e92ef25dc72e8e6b083a395272ec411082639724bbc9771ced41463228caaa06f02dc0f64fdd85aa1a9a73ac38f071a167423f47af8f5e24a270ac279296d359e0d682f705ea41cca1891ec9abf0d8c22d4c038a3a081a006c00d180535660068d669aa700347ee495f801a257a69bc00d20a134b600691ca9a3f00349f743d9801a0f625a7c00d169d29360068a4c9a33)))) (q (q (ReplayFast.packedGroup 6 0x247a4edc12913b517ee2fd8d1881070da40414f5d9eba170a812d03d1bfd3b06384920886eb1d24953409d8e921bda046d47f0995020e1318083013a0db4b2b8375079a36541ba955b06ea0274046808320ea3b04af990b32a353b0612c859729f13656839825886eb020c04e91711d82445caa083751a260ef46ca83bf204a474c15b82ad1fca190c1514375813a0db404183752caf595c35355f38de2009a1bac08320ea22441ba511786da020c83a809d05c2445c89786a70c964c9a88bc0832701283632588c58e921cba089c9871c7d042e6ca966a8107098c46280430272027416d9657141a0b24037836d272e445c04183d50226042cb2e87cb2cc9100e2018ca4918b027483a82db2cae28340108363056a0db4462808d01060f541e682592cb6110441a8b63000a57dcaf98a790969231604e8ec1118a5502506d677141959f62e095ec941b41d4b3a836d1d8245c416d9075013a2834b3e82a50cfe566cae882e0acfb027416d96572bbd2836b2b9397141a010c462c305272e0ad412c8597048a0f641518749118959ee71181b31cd959e600e8d2cacef096483a83cd20e60b8214ac73d052959d67a38df5074a3d9ab39c3032c2959c61768817902e0a8ab24d649146159be1ea8f7eacdb3fbc7378423205d59ae686959b1a2959a622d845502d6137a83ad07504c5319e27d8c66accf077483350238822408ab32d50f0e8e490c94343f787ee11eab31c289152507e65438abb144e07e454b565f86022b529cecf691e8e10747b15075a73a0274b2b9074a22f45c47608a0d2a81443e61e841d1d9d41d688b939d013a597c041836d02164e5c9b282831c3e49f4887945720e9598600e89d8acbf445c04e8f7eabdb1d24af6565da60e4c14626894eacb7080409a93292cb3092c01456578c963f92b2ac2592ca7165c49451e9961e2e8c5a081f914b51a6e34d91e8aca33fb461e8ec885634ca41584c0198020ab2b27c93d0505593635f867eac97387c8d4801d0b8559261688aeca9af2ecca048bbaa9573a1c61e8f328f731ee4640539d86d20b6c9d18c48a22f0da4451509386022eea7f2d4f71ebb165c12c4ec38a022312760c013222d3ad62228441095610326f3cbbb1e022eb26efcfd91c9e10847e949098442152c15e48018b0a4da22aac02127390276131825907ae0d8c8b887bd06da165c2de80210c0e379ca39895f130e591c03783d306d20f2c812805f013a004c01589810a664664164867d20e619446ef90fb121215546ad922f202a20047f7455580de0f5c1e9836d06d20f2c12c8de70cfa165c010919905920d8c8b887bd0b7a181ca39895f130e591c81289810a66017c04e802b0ca2377c00990fb121241cc2f385551bf248bc75949099212356c61e922f1fdd24265d08b9d1212296a6efc3d706da09642cb85bd0042181c6f39473233245c43de895f0bfe4b8c2df8363130e591c1e9836907964c1412286cb20e608ec22a846d004e1f6a2aacc510aaa377a6f3c3d722e21ef42de85bf0bfe181c1b482db1bce55e4207889119e1379e16d83d706da22442f382b7204a424a6efcddf0732379a758cc510bd537e67658c511fdd37867a78f5d073237e26efcfe518a23b0a2aac5150aaa0cc21cecde11d623ad41ce8dde9d630e541cc8de49bc3378475883a31d810b867ab82e11e8d42ce2078cf08b1f0e947664375a1663e6202cc0590b1e0dd265fc4cf29ad18f6010863c9957008465f4c27804232aa2eac5d5184d46862fe91a08f5f164c3d74db5891e36d2463c741118d4bf630e8f1a92df1b8c4b74c71a5fa31c25c7c021171d1de6278877899730b4465c46db8a021b6a4a3c021128d24960108924a14f1b0cb0746c58e7a52aa2edc5db0d89423e074908e914b0c1485346c18e7e44f2034c069114901ee360807aaad711ac21384f10722007c279840aa583024c0448021005132061078c80a4f71cec93d48e5851223928b4c73d258113ae20d916887cb13ac1f241f98b9a07e2099c1332ad533f62c88cfc92f700844bd47198a6e1c62b23c5bd00422604498854cac8b57ecb095171802245c2150c1a50541590e7f68ff30842395ab20d329049a50c2b1fc0bf047a58f668780ce9aa702cc6a94ce3a15a338ab1dc04126820272b1cc25b04c60104a57563793620a1c54547db8fb62ae292bd12d24ae4ea2a52c4830902109c25d5391875252942684feb882a4e447f55257894e4e94555819f24ad58d69d1912cac672ba41688a2e88df12ec25b846f088158c62418427216958be2bd8238ac5b342c22c562b9d4631447cd562988d235228a7d14f15a53e8e1cb8fa28543008415082f6ab0b56140f65627826207b2a76d4ed13f91f6e3ed8abe95332a645155045a7422ae2319c55f0c0616e43199044ac4b0694a135623899a560ab10c74f0d45587e2dc9198ac3b36941d28dacac372ed487e93a0ac3305a492287291a31585e54a82cd155d295e17d8a56a79b4f3451a561586020bec55856138946129c5f15257a7be129c92b5611834a24dab07c29d05e55836a1d8930a8cb2edca328ba0a40f1cec9034fc99f923f5c1cb8fbc9f8b3f547568db127ce3f12b05c6fb1ba212d2b04c4b708562d7c31442a1849a0a8417a444388860ad27e3cfc71b65581e280859f2a561cc2b02c90d08b1580e8138ec9200e) (q (ReplayFast.packedGroup 6 0x3b42b6dcd0b220549fe7578c511f7d408e25284a3157d104e209927e8a0b1414b0a96d68a0b58547e944138a0a10742094505a0463fca1e8c3d10a095b665d382fd16cd5b5e7ec841d1f795b560b484592da71c54b6756d19af2118c17982f10c464fa280dc5cd105d38ae7fa8e2b0732406ab22d6d1174156d6b2295b4ada32e8c84c89eaad975b2c1b756cf8e3a1c942654421854a381c21056cda2c20872b65c34d07b55b260638104a9bf26c406394de9d333b1c7408ebf064a3a62b49ceb11d65588e6bc84b8ac3f51a48f8558585ae020a67eccfd125142de7588df91de236f475950199d9e30f47f94fa58e3a1c9439484ca9f0b378c75983991d7d3b9e18283db11c21bf2209c4131fcd38a66288de307463b22703d0b72651256671483991cc2108c80c48e18b2a0efcac245b588c63e14205432f865e16d2319cee70c660084b0f8fa491bf0f5c2f388e11362237c5678ad5242e2a9a453cb5f090518d630786348c673b9c11b86330b7e229a319c3d312b218cc773823707ae54e466e8c2920de031c0ca81391c0d2566773823712b20f5c84a8fb09f1357ec2528bb692b33e942df8ee72d9202fc319823712b254e4b4981391c0e33740f8875309b9381e89893d3060e5b2a4accfa504ae444c77382370c665b241eb85e712b240c4703969312c2476c7c49615236240ec8909622ad97212c3f4921897c32d4c1668be0ad9318cc7739693046e229c2df83d302a612ea343c73f0d0d5ace64996b32c195b1e5c491da9c1336bc07e8e08ad8b245c37a5693832a18caa60c057298140de0599036831f063c142560d99265a4aa6fcad31cd22a9a84ad0951c054b0e01092c29f370f5c8184e0585962d5a319c6331c0a0084b0f86331f3531162998c44a94326ec17e89aa8c67381401086331c0a15e445346258c4a332aa08d61510413816702822f1121416e05594a09c5338a46eb4fb39b7203f47074edb804258324d4c9a9137626e44c689b50e6a09aa702c5e71dce3ecc7028edb079641cca6f4fb38bce256276dcee70bce3ecc4ac8e059b523b947cc8fab193238124accf231db63cb4742895928213ece12b8fa49e1f26d44dd90ef13553b9e3028fa4821702ec0854e079c0e3b9c1338f0e9f6326d4a0489ba9f4b08bc4534fa3860226ea7cdc237114d0cbe3f8832e9c0f3e6c7d88dab1dce381628a905a9bff37fc70283a3074a3eca702ce07074238127ced0f31af202e27cbcf9d1f2e0e847d14f9d9f3a3ecc1ca8fa4ad5759ccabc56a9a2224614179507da2220bcc14d82f70052076c0ee806c914f229cb5593d695130a1c542c2cd1509229eb62918720fa065409c96ab25d235241eb83d307965aa4837815315123374614949722b2031c42090bd114d5b16b5592e91a922244b54c3cb07ae5aa2329c6410ca61432b61d1112c295a46220844f2d21333e1519329199d2a268378cdd1852525c06391592092040492980d715115b06567949726915afe2589386956f2ae455b848b26913e5e7cd839b1f2d5af60fa963c9bff3e747cd83a71bfd5aee010891722695ac6b58898cac5b0bec5b3536fa6de1434581962cad73342c20256b78f925662b5ac30113ed5ace126850cad575aac0ca814f07ae1b3c1314ccb855e332c15b56ab8aee5aaab58c28714415aae44896aa876b0ed47b356af850e2a42b56c0cf0162093c2d156ab87ae0f2c1b396a99f323eb47508c492d3231441cb83a11f423ea4862896108d6570ab53c04718c55a962178454a523035c9485567896a519c4a545b38b660822158c2b1088150560798c4c94af0c0452b41af803606ba7adc92d2acd14a629483389bb30e547ad485d88823ad4a0a885c88a311446ec56a398a23e1ab50d56506dd5a7e100859f1eed075e0eb81e5032d472e1b091caa30f07548c34c29985226e2b4ec35300d95a6e6c58d9d98a23672496cf29125a3912b4cd43d18915a5e65b850ca27714a489d5695872e404a999c98d266626e2b49d2230a195a462208445089a46ca273c54109cd5a3e3988d590cf506be00c81af1ced01d601980748b3f166c2cf8698ad1b483c38e88dcad1707741425689825a0a8ab43d329087d51f60aa947cad0b1ed422a84570a924f0aaafc21d0442087c0b6955ea36b17348da542b87b250ac151425185e60bd4128910aad072d7418a874117ed21e632588789ccf395c73384111cd94bde2d892f683fb59446ad8c3d03f93b467fa8c531da1481e1809206a8cb51945304b8186020bec5c056819a6e24a2b2bcec71c6a106c76746a18d42342c7205509acae54229b4c4e326d1150e20185432bd959f62dd967cacff3dd47f38fe3064a3c4ab3bd4dd283d53562f194d4accb1964286565d9fda31447645657989a4092b1dc4bb2b6a5942b13ca79090557ce0ab8fe9800a3132041c083021e3fa2aadc021126d53e66268936a07b04b40145025856a04b609696269fd74db448b4fe9ac76020a700c657056d25de98187ca88433fa44bb84211fd506663728c810331375633f82ed04b1230e81e88c3204a0e547004dd39ba634f66ea839f074a394a1c0cd3d0a020e021c8c599072151fe22284b11d863ad2904c9eb17462e443a28904a2e73a1c6288f328b3b51a43e445998b32167288bc0452bcd05fe8b9817ea0eb19243534d19804e1414b28491f8042) (ReplayFast.packedGroup 6 0xb8c0fc91e126ae4e9c45280b30cfe440415291c083f3150c659842104ae0b8c4f6840f08064d5c2cb83cd06de53dc83982210b4a0b6c33e953103f235cc1ce8c51101622ca6b9cec3096e47942418d831ae642da6c5d3652ddd3466aa582da99670b8c20189ed27ae25dc16d49ed93da100c210825705c607a42cb820105920f341b7907310e632cca7b84bb2d82009c9b24cb3acfa0b6a4f6c421048a100c2cb854329ee274e25d85051fd5150e171842104ae0dbc20181e90b2e08042e08542880750b4210825713a6165ca7b89ed0466091c10a840293db108412b82e313a6165ca7b942d079a0b2412284bb1fd65b5cafb94ec93a7108417189d328592786b3c86ef1f49274e12b83cd20e61704119820101ca091c10a89470bda07a42e080e5128e08cc10b821526ae0f341b783590cee59e485a8d188d1f51f48f8468b848e100e10084028bdb1b6ca3e8d6485c70b8c39287170e3e1cb46de939b05c71084171933b06dd173e4e9828d16a90f0ea5595b31c1203f461e8ddc85c7108412b82e307863fa22c5ca8b15a248e44d843c386de0b8c3da93ee85c70b542108233041e047c171859704ae0804164836f22c2152c9a7824704ee0f0c8288403a8fa013415a965b08810f0e3aa94f707b60d2c1e195912c750f0e1ed834b2db612ec20996e0878309e49a7430984020774059867f22020a6c152804d1c310b8e1ed8d8b0d9a108412b820105920dbcb6583c306764cec1a583c1194a100c81e935123c64d3c13291d324ae12143778d2d1a1647c4656865d02724c342e794dd05c23e147fe82070f461f044f6828f292a0c244f084bf22b2210c41f887f0d1e1a2c2a885ed109e32cc7f18f751fce162c17192ee996732cc1cc872b202127b67d98cb3073203f46e045cf9146507cb0d94ef214a134c4218c7d051a20ac2e789eca61b5914393d6931d621c9c7f95257adc2009cb6b9651221e06e4707503d84664a0c7f4d54129f53a4e100879b29720a74a754d9d841e047c1008277042a091c81e4d8b884208042cb930d07b60b241b796cb069e0f0465286db056a05540a68029129e092c9a782332a825c0264fcec30b5614acabe89d9078d1a6e2d5869b1871243e8ed80ab2d4e50ec4a344219fd253d49b8825904660334065890f004202fc164836f021204446c5823d1dbe367415a8c9f2d8212ec2108d8e9b3b16ac01082c9054e53dc34d90712c2a495a64fc445088211bc64f4d8b80420b241558d8b2d8212ec6c796d708265b44b0a4d8b855604e407a80bf081e05340a98c61126e013c006819b2df236246ce8d8b1d12575474954f584b23fa4a7c802106de4584b7d810902224d3c49b852b29ea46a2a7cc2591fd20084a7c4d9da0aa3672a7cc20f023e4584084811129f13fa612c80bf2dd208f47f48233121e00842d590bf2a82577c34d8c39081e576ab74c2ab04b23fa4119890f05920dbc85f83db2a820d2c1a796c1008e05340a98c6102de5af27f4c36f07b646449a7490f84b25ba406680cb2dfe08cc2dd85c1004202fc1b78111121e08f476f85438a860b6a487c11102124dc41198021054a4514b79890f1b373fa4a1b490f855604e406680cb017e243c0a48937009e0014a13819b2e06366c9b2950f1b1e5444251874321815c0e7478d9f1b121d72b79d54b02a60b6ab74c2592dfe08cc01096cb217e5ba41ed8ca50786429cb798c5b2a820b2402391db015a5c040ab818903064aa2b80c40f22e648aca3a56ff8b825beab7ec6e50dd6190c8e756fb86de4d3c8c8964b07b55be6a8793650e8e51da85fd19126e20f6a79ac7bb1b19366e6c7950f26ca125485f41619d0e366c0188e871e7e366c0b08f3497672c541448bb29fc33f849f38dbaadef1d1447556f598a23d229fcca1529fa373c9fc8b1e9be3329448b86289bb7376c6288df09783083c08f49ff978227fc2ae8bda87870f0c1b7563b897656d4714963aade75504aef4ab79ae22adab60c4bb273a5b02981d3032de31bfc83353f19d2230f47a44ef3929a47826f4c27d03aa078c07493f083673cec72281b31be936f6b78836e901733446288dbd245e37a477984e51015493e55990930b965b92591c5cb0b9a0c045914eeb8792493a031c221043a3bac03183c697fb38641e348558b9a2152362c6c50e721d0c5fe4e1981d63862b78cd3710e61cc2a03c6db07e618a2986d6cb0ca5238e38b88e29ee712c43a690f1280e10ec4f196df03a6053435e86b91df2103236dc2a50db51c9e66895af1ee633442908209261a1c9ab77d22b214938a67148fecaddb04b41ec5583893a560a14ac9b515ce2a3414a8ae8916b1c5445a56eb8cca32f23d5c7ab21395ba632196cb194955ce3728643194a32dcb65435786ae55caac4c40521f656249fd51cf99023292840c5cd239d2b0656089b1251a2b42311c6e90c464202380c9d113ba27bc38089ec93bf0bec4ef4a078602281ab73cba3174a2d9c39e88ea90d316ac99388a686530ca477887b11fbd17ae29096e6865321a42f583292dcf4cc41044e07856a381ca2256e5905e2aeab71ccb722fd5b860139644abc7578c7148fbcadaf5b5c7e956df8042170448b86f6adbb0f242538bc897bb2f748f44ffdab8a148428b8ffc97932f9c5e4855d140d3fae5c095b524fd3b4638f8fea93c323ac4f04e2b9c56))) (q (ReplayFast.packedGroup 6 0x316c12b80210b76149485f8d150d3a0b5c4c585651c8207d404e8e552a8250dcaef4d1586c20f6c62d80210a4a512463382db0546345441282b50dd655ca68ac021029e25845fe45578886009412c80210b760f6c1b08d150d3a0b5c4c58e4103ea02742ab92831c1219fc96d931f096a0ff47244557859241842ab827918ed345612c852522d6512466a928306120f1a66accd51a293a0668683c69cfb45a426a4e0984b20f6c1b092831a2a19fca7585ed81660f1a221c021004a15a46528525122e0b4c32181f50886095c62d93411c1239f4b6f88b50e3617b4a0393009cfb00940108569194a110c12b8e0905a607d42928e559caa1b6c6b24e558dde4d0462d8021194a190c48b82a523b610ac05680ab1be224bc39492f09c13190c169822918b650dc70390bf1a3f4a7caef444385a607d401080250ad232943218525122e08a42dd82591c123954b6f88e3116a110c38d9407029a055468f4e559c12009416981f5004215a465282290db6096465286430b7614946b2814d02aa10ac6f8892f0e522c0c68fcc710cfe100400c80b31a3d382601080250ad232943218e5511c6096411482c91c1201346b2829f265231c4a228d152dc1382670480249cab00940108569194a16ec25a8259045238246b2932927de392668a8401129538261698229291e4fbc33f4def91463ecc61e92c51b21377638486909b7b24948328dbb8dfe09f26c9c279129d360e10a80289afb0a7433f4d7395e2127c5744cb3abf2110264dc0b704b1304694a84d0956f3c0c6288e7c92df03f44b74a059b7631446c9496f9bca31447084873880a511219eced109950a5655e833d1521038614a8ab8804b21cc01280e103e20dbc1e489270b56559483549278de2448a477c0c7137121ce07083d5004a0384439892712de08ccaa081f10b4a0b24477819125d6545c0b2947f13db2a2c80d8ad091df08ccaa08d8903e2060c0b891db015a02ac68788ef191e306c608496f90e60094169954104b20dbc99d94fa90e70094493887304ae09f4459d0ad23812296863828290e7249c94188730042038401281f104b20914123907311660c1485688a503e2060c626907b22a9249e43993d69167013476f4873a8460092345d40d13ed162e539828d133105ae502828d17c9009607083d50b1605ac01295bb0d1602fc12b82330a563b0c492954129ee08cc15382ab20e208f434d840f109358548b9468b8d16162e07083d502d6162c070823326820dbc1e48c9b05b5162e07083d510e622cc01280e10b4a0964aa082c91092162c20791731bb63e8c1e480c7249d162e11d95410592162c9ce95170972243e152959a90933454b0a884891670094439816b04b24a0c8398245114b5854b3b4849909252aa439c16b046521266f78f3307323cda345c0251fc918462d5877482d705ac91a442183e645220b5c16b27ad0d0675682df98a23ef20b5c21704ca083c08f80252b7603847758ec302d60b7c34d94f7054e0aac828957d081e1604124843d261e00ac1a083c388223ef47598f131fc6505c7ba43419bf2145421042df82d6038477583c907aa0b5410a8265004a56ec345840f088a0f0c152947d04ae322c4878c6b0a1e21246fc8fbd1fe63c4c7f18f7525362e3430882df0aa20d02424cc51084200cc6c8468b82d600940708ec307920f5434582b510920964439888198b60a8a439d213249a1372424c257048a21245c095e28d1705ac07083d5004a1a2c42fc40304b11a2e1e485a504ae09144248b81075e3f4c34596dd1c1227aa424d39d2dae57dcb5a9651221e3eca0b5c0251d86085c107811f2b7605ac34d94f7054e10a4abe840f049218da311ce49262639520b5c0e109b6136477580251d860f241b783d505aa085c10a95bb059205ac255909d0786095c62d86230e3e2764287880b081e099415a89270056120a405c40f054a10ac31b468b98a23ab231bc63718a259fc7de46379d323ab2311c3c3081e0994b539067129e110415a81dd00564ca4b06850f090710442108eb31fe63c4c4248fe2884331441988ebf26ba3a02208ce3518a2395a1e1c68b04b105ae761820f09723324208955702d60ebca8b948f23b653ea1d7cb8122e505aeaab84b91992121476183c30e3a164c3118ccf08b20ad40b58139286e0eba208c72504f2333c12c82b50807316ca1b43c39992047c3989557089a120c0ee90672dda095c15a8139075f0ebca6e83c326950ebe94d82e3971a1cf4146830111d6279a160d073223907e64b7921c804b0384012951d0b761d3401085c1029751cc16d40c19ebe10447a3402581c2009401085bb0b820dbc439823306de1d34775935102950096070874d0b7617042d282c9004208cc10b96fd194a5b7c24284ad0c1a08cc1078021060a09943a686cd07aa0dbc1e48eeb10be5b3c01289e3099607e42e28279017e50dc2da8e071aca11641488159075e0b043e8881105c62e8c5c880c113d50ebe2e7882f16a90b8e1d882e318a20e76019803d1af90b8e1d783b12b8a314419887ed0fe6416443388810c6e3a0a0fcc36f00420c143a6825904663bac13c814b90be132a070c2c90842080412b859705c6100c0fc91e101660e748f080e32382052c8f091c126ae4e9c452867f29ee3b0c07084bb2362446c2a1cab70826363a1cec42104ae) (q (ReplayFast.packedGroup 6 0x55a04ec0252caa023603683d5004a01b4046809d0d3a249c16d409d83ca4d0462d8257017e0094036808d00421d342dd852502da1a5c2b2898b013a278c256820b051e08f48748730851f0b5ca1b420b8a9e0b248c88ac121420c146dd827d008e078ca22840706c217ea0b6c1e504ae023403680250a4a1694164917f22d6512429e827f2a8205b47b9820a82db05b49ce420baa8227b20f2c02500da00840f2898b0aca1a5c3a685bb000a1cc4874806d004a02340f2800505921a5c3a6802113161cc42f1869d13c6153c560809d09b60d8412c8279048a09ec12382650b8a12b468684850b76390430685650cfa1b3429285a505ae0a3c2318a4d056a111c2fd820b0272056401583c30d363b84b7287b11bc217ac745469bacde355414680c72a222ab462180f8878726dcb7b89aa851f51141528df083cb01b4012808d22fe1494a2481e522460b6a0f2c53d02db0014696408d80da0f540128569011a0084652825700da316c29285690042245c3a682d30c86429c4f194371c0e577c2a18340811b01b41ea82d300da00942b48021194a190c29289170e9a1bdc256848513c615f411485bb0d9a05b4396830306c202340f2416d804a09640368569004232943218525122e1d3437b84ad1a1a12144f1860d0afa08a42dd86cd0a9e169416483c906c20f0c2238b0320ca132c2fd84550b8a17940b685b504ca07e41238029027200ac147454393be0a34194c2fb16f90a3ea7d828f283e37bc17d89dc851f150ca6e8f85040a1e8c3e0828f06524412147c0c7051d150e6f587b11c2d0a3e147874126f6199447589ce878700941b0806d079209642b48021194a190c29289170e9a1bdc2568d0d090a278c2be82290d9a153c0f281f92c3e04e4a7d94fd1b9e32e450541e584b23434a7d81e52b220d04b168eb11f66277a0f2c2591a1a0b2409c82a5291e439433f826507863e1466881e487875b9c6f7870083cb3e1439382052b5a1e7c826807b9a663824778406d80f60094371807b004a15f43aa82290a860794010811102120d841e180cd0196243495b845700da1ca4b0043c3800a22ca0f2c1e500f6009416982d72b8d082e58194e883cb150c03d80250a4a24a44ec8c5b0b2607945f88c7683cb150c03d80252b8e24a401082290ef2164c2c0852513b24c9c76182570592302434d840f18b60d841ed81e5078e45cc0ee80ab05ee476c15194ed1ec6082c1e1469b98b62fc401094370d36381c94f95b5185f5bd47484c098eaa316c5f888b30a4a4c9c76184bb096e103c1f88f1b0c6d2fc605f8cff047a323c6369436923f2edc2488bf091673b0ca95968080cb02cc03280f28ec30094371c00519f91a7e45982828c53001469b4543804a01ecb2a430991464064318929e83cb28543a3855681772e041a0407b80f602ec01081e50612009434f869d1316027203dc0bb061207940128543003a418401086e90dde14942dd86f1019a032c05f83cd06c2322c851869f0d2e31dc720823d181201ec21586288d3f04240888021019a032c8bf956305b655646fd454384ae1494b2540bb83ca0c242dd80250a4a0b240f493a726ae02ec37186bf21e6440412287610e2a1a7c37786eb22fe14fc1e6907308b6467c866843b0a851d8665b93bb2d6502ee18481e903ca009429280bb0d2e159400e891e817707a429282c922d645fca24853d0f9634b405d44d79b1e35c4a8c40bb8cfe096405d80271b1641120f2c309004a08a40f284d70dc6095c87981db034a24dc329c3612991135e0f2802506124d5c3718569288632921fdd229088907966b280250ad2135c0108ca50a4a245c114830904ae4dc406680cb01ea16ec1e6811102120d842f290a303ca103c329843b07f624dc02787611fe63accacf8db88ec331443b08d9083cb322c61794c903b6079424091e3149a0f44209965c985f008406680cb01ea24dcac683d11c92047c67f8c95299630ba724d1e3193a04b445a86289acb135c1848d65079a322a716cdcd082e370a704ceff082e3bda6b2c6ef004a15a426b8021194a149448b82290612095c9b880cd019616ec6b290a3079a179403d840f1c1238a667f8c51191d3826207810902221bbcb768d0b0c6d01ee25a807b2b1a53240ed81e52acd35961b08024925f103c31b44d7804a0c241b083cd26ae4e9c0f485690afa08a4292854f0b4a0b240108259122e329466a892f09021f6433f91a10022007c8f18ef3116a5b7c22d87331aca103c01383412c364294a77916909ad3596a4783d12b2234567149650925f0094114825919aa15a40108ca50a4a0c241b083cd26ae4e9c0f4857d0b761b342a785a50592121437886ef0bf61f6433f91a1003e32b46859567081e0d04393961b214a39f4a7745eda506096433f8cd50bd9155e50a8dcf29fa09ac58f444381fe53ea184c443004a0c2401085bb1c82155c35f82572c1d155e22186bf060600941848c7707b6178c1b080210b76155c7204309925e110c012852528924874aa083030d7e45fc65b903b0dd614f4696853f07b60c248ed95de8613096490e830905b60f1c8a990cf1c5a3432497c0250452110c01083db06c215a4652892f04ae429a497cca52506155ea21925d053a190c2ab81db1aca24bc39288e308b639aa2abc259061249747404443888600942ab93412aa6) (ReplayFast.packedGroup 6 0x136426d84ab10b901ee03d80250106089c02d8ec30b560264010806f059205e431594f7187255f415385810b2e1de4207892f0852135c8b98ab70dc6314471881b71d2105e6012808300f6089c02d82c90126022404c802100de0ad41488179265204d4b2d96a91af2253c2da871d11f6357c0ac95df1b9e53f458f928b19b105e615a8099088251140bc825704fe347a0bcc2590d1602ea03dc2ab0272009404180930112089c2f580990042016c03785a505920a9403d83dd18ae04ac635894f0612095ca4780ab0162103c1e3820b1b9e53f458f815b02f21e0441392d110d60792184c02501060224049807b0256253c15280990042315c63582270bd6016c2d282590bda042ca7d82a504b2042c1908309081e17ca190c321253e10acafb4321881e539a03dc2a5004a020c09c82270bd6026402d806f0b4a0b2403d82570daa09fc00f948f015602c46358bf108760f1c1ed84db1a1e0564190820b84163cea190cdcf29fa01b40bc87850fc61b6203dc2a5004a020c1138259021653ec02d82590b2e170c28782a5004a020c113810b012602242f580990b4a01ec19085f3acee096401085f30ec221ae180806c8be747a412296d886430a947c28eb11fbe3dd47078fe71de23f8c091832080f70964207807b06120914a0f8b8d051a5ad203dc2590b2e170c2878413081e17cc132807b26d63e12405c66502b641fa3e6ce9118a63d223e0ca79114d1e8e04992c1048e36ea3b0d3ab28f90b0616089688e4f523c36a4701a9ee165cb1f82588dc73a247a28e43282e3c7236ac093019d1a2e125829b25810c266e783090d1517cea4794e7097247b433f44d7a9fa373c58f866502b61d0483f4405800a356219ec7492be10b8699882068367593437b405b80b60b5c02d802505aa020a02dc0250132016c396833d030a0634048963d0366009404c833d124e016c0c695050f8a026c0c583c900de0b2420295412a2e0b84904440583660cf489180250132016c0c6907b0bd61c94922808701221f1404d82590bc200843968d5304f6135a19ec1b30bd60f24012809900b61c94041822701260cf48c180cf1f0202b407f946927ea53fca018405291e17cc68d433d80b606cc2f58025067a020c07f8259272653ea19ec083044e00842e0893d067a022404980210e3e1c5c12c827b048e1b544ab89e28dab0f242e0893d0e3e56342f0871709ae2e3c37b44d78e4a170437884db16b625f46f8433d812636f48328247258106ce012809900b60f6c2f1833d0316061404d818d01225504a4d81b2889312d452683d11c8e135a19ec0250132016c2f583db0bc6177c8df808301fe00842e083db0f3618341de83b329f6095c02cce8f1ea63d1c7b28ee11eae3c140fb83190a2a14dc02c405b804a026401086d50e9a17ac2dd85c100de0b241e4805b0316061404d818d124e1f14048961920f6427419e9517241258fc170433d800a250cb5c944480b71b541e48025013200843a685bb0b82020c113809301121c9c22486e3019e316c3688bf1015602b419e93f500b6519c26d8d1a8dc7096483994fa88931b54012809900421d3404182270e4e024c2dd85c1000a0cf42248257019e316c13f92db1a1e523ca3394fd253e136c0a18e66889300940418227013200842e085bb0daa1d3419e85eb07920964839872700de0b24b3b86e31b9e53f458f8a0b02ba19948dd87810f9a209c66c844905220f7438047278cae3dca380c0250106096404c808907922bf4049929f0e02136cafb81fd0556104a380c74d09ba1bc4a8446e3813200842e085bb0e9a0cf4132921d050607740ea93f521e21374b5c84850de21b8ca77962d051a1c02371cf851ffa081c3cf904d0a8601ee03d95ac8dab009404c80210bd60f6c36a8083030a063404880870dc6001447046e3804a026401085eb07b61b540418087031a02440c28ee7078e07740758e19004a026462d867f0d7e4ae236ac00501321b54044809b01261b8c0f196bc8dc71b441e346d5844e09642f686bf04964aec96046d18042316c368409981321a6e04b80828bf7190c65245f38de2577a2f5c363004910361819624880f53bc17d828916010f0e62682b4875f0014b4042e59c62314c72142e3898a4aba147c43b07f610320b6cdcf29fa2c7c0ad82e5110a21f43c387cd02f64fcc9ff409da69e08ca036d40d1439009601283d500d90236214932e804b05b40368025011a027434e82a70c56169416489291872165c838840f0a9e0f2414783c322e50a3e6e78b1f0cca0d045c6873d1646220a0b6c025011a027434e95c7045200843bc8928813b009404e857d011a1d8204ec06d013a095c012808d2b8e08a401085250b4a24a476193270ef20a3c0b684451c0e4a7c1d78d7905a63d1c6288bdd1d2105b69a08c5b0ad200842a782c923b6011c0b680ad263610ec911840d05c63cec1e1cb8d07922c8c2f942e3a3b602b49118c5b02da103c11482c91b9e111c09c854f07920d8458f866505c60f0c0f2c1e518a23c447db94c31dd10f0e5c68b230e7a17c4435887f0d121b54a0682fb13cd0b8e1718fd2851f009404695c7013a095c4948525264e08a40108779051e153c16982b50522577c6e794fd163e4ffc3e6887d05c90a3e62d880b02d9082e5c68b23105d079673f8e7929863aaa0b6c04705a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc1468bba82db012462d85f2802f1844010801726124e5cb3e85ab004a14b416a805f1686170c2cb8ec3061205b412c82b52a620124010835b20fa2202070c28d2a21017e2e185ab1d861de4aae8caa802f00941b4802506ce088c02f816d056a06cc31681710042009429682c9066e0d6c41291c121c6005c12b8de92a82058407095ab13b2170c76183c70b26499c15183db03e204b2070c0bf004216943e290f307b64ca421f84850dde561c62d821b07b1005e0b880210b4a09642cb85c30f8a0f6c941954101c2058410d801702ce0d7210dc5c529ca1e6cb72958328861a44a88405f83660094316913b0446083c08f816d056a086c02f8c7b260a49f42a285ab243a34b4b43421b841e047c10d825723824d04140421b804a14b412c85970b861f14010833721c60f6c0318d0d213612bc83c8ca52cb6086caa0895080c71ed437e80628d1f0da41b382328c5b0b4c0d9c1b30c230d9c01241b385b600940d9862c8753033c62d80ad0546457417b41b384461b541d4816d0042009429681b30c220ad4347874d1902316c8ae41b38daa088c1d4802502da14b47ae84b10e9a0ad412c843f0366092c99446d5844600941d4816d0daa0ad419b852d0e5a56ac4ec85ab0e011cb619b872d087e238c09a8c190be51cb6107811f0dd21bbc9a0919a8dab0cdc29683db0daa0962380c225003617ca36ac0210b2e0ad42e181f51d261b5421f965b0dc70864a1846d5841e047c37486ef1a5a32048f884cb0cf50ea601283a90c5b0da411943a9842a085c012852d044600841d4862d00921a3c4ec8c628d1f1d3448b89e28c5b088c01080250a5a0c1412c8597048e09e42e1850d0e9a1a3a1d4c02504460cdc1d4825723e90ea60b681f5056a367412c4223804a14b49358f5d07521b540b880250a5a0ce4009801124d605b401082c9056a088caa08d7d194a454c87d862d1d1d088e2968339002249ac3de85bb0b4a07e419c800f00260ad415184fb04460114994802b04ca05c4010869f2daa171447194d5090a1c04b7286e329bd1c064a186e3acae08143cf87a7209a1dac3718d33176236fa371ce3d1dfe211c77b46d587520b6a050c0a115dd0ea616983a88c5b39147b488471ebd0ea6012852d24d60ea47ae43ad96f22e2c2ae89e4875300942968339008a08cc009800f24d605b401085a505920ad412c915d0c5a1bbc3a682b50466083c193835b07b60ea499481f927f225421d4c95127f207e437e8371056a0a4436a96450b16173c0ad94d90fa21e1c408817b075206d41d646d59bbe18d42518499214918d6736902b08364072316c20f023e466c6408bff04f247c22f9c02106b62ff41ed416d8bd6054c0b645edaafe170a0b6c02506ce00942f5842f0bda00849cb816d18c259f402582a5029a19f4207852d0b8616ac2cb9071260655045a196151e7e3b7479c8f430a6e18d2241d541090517b60b682da8bd734c401245e5842a364a212c497084911be10a894e878b253c112416d804a0a941e2816d0ad24d34010852d1eb2135cad5846f125105b61e28229004a0a9416982d5059215a42a7934d004214b47ac84d712521de40b644d7916a37c2237c59709050f161e282a5004a3d6423782571832120e7828f3b1eae3c7c1928f5e88df4d34224cf3b1bea06e47b14443842a1d821e2c3c506d200921e2c2d305aa04e41648233041e0f8c10a83c487c753f458f92b31b9d0f16012804b269a008429683390ec25a9c47189d880b3001465b4025804a0db402c43c39ffa571475d85131d6d005e12c85ed078e0bbc00b42c1800a327213dcfbf18a63aba03dc0211aa62bf488a405b804200a46a98dba80b301ec2c8872d0e3e1c5c3928025013217ac02d82c90b563b0ca7b805904f61e0c8df82c1031606140c6809b0122491489084452a824c8c1e293fb03da3f2c22442c180b6009413d807b00b2020c2c894f7272e03fc9ce95da84f7016403d8717004a026401085eb04f606140c6808701224484773427b80f6016402d8025013217ac041822701261e8c00f85e305821644a7b8ec30e3e1c5c392802107f64adc1ed958909ba104c0ea8c5b04fa09145c0967680b3016c03d859129ee4e5c02d807b0b2253dc2d5802500b2062c0c2818d01360f8c2f2827b07864c8a1f1c72d07920f1423781ec84f717ac012805900f61c9492280910136021c0c681850316016c4ec850f0b2253dc761872d013200841328ee707860f8c2208eb518b6327413d95df08863dfa1f1c025013201ec02c809b01220f0c7c0802500b601ec02c8185031a021c048802104b21cb4123827b00520f8c25c43c38e3e1c5c63c43b3974a296c51d8b4080b301ec2c8805b0b56009404182270bd64c8c1e1825729ee120c3c180ff07663da47b28e8f1ea63d1c02c95db0c5a30da241c09918b61e8a221cf8529e2081c241879f12b241349f543c3804a020c02d807b0b2253dc2d5809904b24e4c2218083044e1cb41e484db0bca1e8c13d8da70785110e1ed85e3088505fea7e817f14290c86983821d04ee32744a7407b804a01ec184c2d52b09082e2cb868b18ba0a8a03dc02500f602440c681850316026402d8701004a01ec04d808700b616ac111818b01320084aef95411efe4a0c13f8779048a555412b961529b9079601086d118b62ff20bcc4450792) (ReplayFast.packedGroup 6 0x133c362477980421de2101c20322f5209e10092e08cd31ce433448258316551a408c2cf12d5203e088945a8fa313cca7447bda87257ea3c7cb5f2c611e0e2cd96068f03080c8b7476180424142364c6c91acd1cb60108bfe8e5700cc8de471b95c6122c57443f387e655b2380c5250dff15a428646d586c2116a026c2b5009a46122c5c8250b151836010896d239517cea598ab3157615744d645cf88a607b22c5d0e306de4baca3645578e9a12b445c45438dfe24f483344e98122021c01443e38e2a3e921e2c0b304b10ea6b5482a287173b0c665435fa04656d2170c361078d00de00b8037056d05fe24e904a816b5854b1a93a9094e3e3a01bc037002e0b841af80b505c2005c01b802102fe14b48bc805f00960abc09488e30dfe020c833894f04ae013c7509095228d05fe05a82e1002e0abc01b817f1d8613a20bfc0170d9a0abc0fc932902fd02d61708037002e02d41afd5411e5102d60a982e1016a005c1af8ec30976332c66483d11f510d7e0a982e1016a005c01b835f12863ca2170c0b5002e0abc0948037004222440a781531a62453c1c59541273a12ec25a86ef0dd21b34170830324ba4444b718ca50052021cb6542e19b12332c3068c671d1e4e0c1708f68871700dc4488153229e34c405a801706be3b0c25d8ccb08260914b68435f8b8216ec856830502a634c40a782af025200840fc83ad19964ca463386212daa104c1b78d2d07b60d3ca6a418fad463a6a0b5cfed1c463d8c6e3902b1d92147c9134037806e005c15b82af1d8604a4151816b0a861a2c12c416b9d8604a415185ab2682476c12b80ad0716488c4948230806f05ac05a8017056e34c40a981f5081e17048bc88e3085e012c36682af025216948ae86f70e661c6c0c7825906be0ea42ab8e851e6237b479380372b5d0ea66ce8c7086bf0c9c0f5935f093a4e441b885f2831f34c40a981f50096476c12b96bd2d4e0ea405692db09f64c7c681835e82ff3a847d78f990e563e9a0b5c58b04b202d400b82b702d6055420783c5055e04a409c818f1e520f8c03780892582596c123843b1b9e12143a0817e87c70084117820f0c5a0f8a0c7c25903ea07ac9af8a4f031e1d0c6ed855707b63674941458b802e0adc0b58155078a0abc09491db015a095c8798bf1016a5af400b82af25b60ea4994867708aa0d2c1ed416b816a0f142e085bb0d9a005c15b82af025204e4010951b286e1c0402186ef047208bc2b4820f2862104c36a8f290b1605ac95985ce8dab07ac9af818f093a37947088e2f0e5638821e2c0b5002e026c42882b7029e517404d85c10b760abc0948021284608bc2b48ca528620a741e282590c5a4d1c12a462d848e360a1e2d34112c20f144a584b511c5150eb2a8238816b02d400b82b681f71c5458b40bd86de0f241ac40b5817a03ec05a80171d860abc274c12911220a8c7949541211e09148ed825881f7005c05a80bd1d8616ac07d80930112546c1b6802128fa005c157812904620e2e151908f044903ee00b80fb0471063e0638cd281f703ec00b80bd1d8624a42cb82af199640ec909922323b6375207dc017055e04a405e8ec3190603ec26e81d104723b0c2d580210aea25b4b59942a81f7005c11c80bd0042005c1b080fb0856055449485931d86320c66588b322223d4207dc0bd002e24a42cb82af025202d4a1b8258816b005c15b8021017a16ac76180fb2b8e005c1c5871b031e024404387130b4a054c0a48d31005240ec2748a7919f602d426c848089d3446c25c841307922e0450d89ff17922f1c5d288b116fd063e0ca818f286a34c20c7c1f10792063a1c5d121079202f407d95c703e2005c76185ab00420adc641934d029e054c0a484b9031e021c8468a7919f61bfc57e8258831f5a840cb40fb817a3b0c010801703e2026c0cb8167032a517466589752076092cb119120817b17042dd874d0d9a169400b86d522461f141e484850dd212b41c5862d017a063c00b82b71e52572407d9540831f1694366874d002e1b543e29123090a1ba425685bb07920e2c2e0862d017a0f2400b8021056e0abc0a781492b9203ecaa0818f010e0db40149383222241bc564961715222054571418f83e2065c0eb910d12fe059cb71911114220f6207dc149029e07c40108305215a5b54b7183ad12fe3bac07d8247031d0eb60108087211a33ec64d802881f7065c0b38a10817b07c41e481710042026cadc8239045e0abc0cb81d7221a2144a298139029e0524ae4854f06c239dc1488159252636744a780bd0b8a02fc07d92d91e52150c185cf951f0e3a6c3958f8a81f71d8418580fb059a173a185cb83060e0c2c0de83ad0f121e3c3ea886d111617c45f940fb8e5a03ec18382cd13aa275c86889ce81f706f43c4878f101e21b407d83b109d20b345a344e98e7a17c207dd5ad1c5a015c07d84e919221d8a3b0cd891b3e3a3c01882070f4e1dac6118f528e5b0b3459f46d58e9a1b544f186bf002e189236ac72d004216ec2e080170daa005c3a682b7055e04a4698915d1e521bdc4a184ad2b924b62396c0210b76170400b88910dab1d3415b82af02521b54380c2af056e04a4a8d948f286e010c3de8259045e08e42b4850d053a385465646d5a2ba278a316c36922f206522a2d4a3123d0d761a884548447004c02594b4843727dc24989ee8367)) (q (ReplayFast.packedGroup 6 0x2d4b2387292c7a096403d805b022e0fe42a28e2b02c258547df416198a214543bf8e36816b17fc98286cb064257a4b78404d896e10a4ad39627129e1c7439193050a1500be1e9802e806f558499788a6805f005c15380372b36151425b83030a5600842ff895f11e6260401795610d2a4b8c026964726da3f4c1ad91cd2476597a026c7b5043a4d841b7402f806e0c0c00b895f054e566c2a28c6b2ba212dc207804d21c60bc417a82570e3a02d4b23835b1fa628140178fa2816b12dc2a287b5016710041584037802e14ac30385ff01660b5c01b84bb2af24cbcb398c5919ea33bc20a88de806f05c42dc83cb004617fc00b8021081e1914871898122a600dc34f9615016a0d041ad842d02c211f47e99583206102d62078079068102ce2ff8607002e14ac02684bb0166585446f90231ca23abc7ed8cf51dda1c6433e95788167013425d85ff0c0e005c2958021041e047c46b9579130219f42a5961511be408c7e3404d802e194416d40378d964d1403c842d08f900be4b7891e804742c46ca4017802e008c2df80368047005c01081790bce00bc05a857b0112026c049804d056e0abc10180b305ba1a2c14e82591af226044b0948f0a660f4c1b4840f078612dc6fc8cf10ab207ac42b84cd20b2008a059c0b502f215ec0268231056e0abc094820f023e181c4ac404d805e02d4049809b011205e4010816f054a0f4c0598303009a31ac122947d03ea0f2c44040b382de0a9409c80b5005e089c1648093013602240bc857b0b7216f400b802103ea062c0958c5729ce1e8c002805d1db60fca02ec05d0166343c12c418b86d2062c21d84131fd5062e25d840f00de0d0494d8a5713fa1d04921416f816a00bc1138093011205e42bd8021056a05bc345829d2d521c741b1964682df05e41e9802f056a4ca41b48441288a12ec7f540b5805e020c0488087016a0abc15b8129040605ae0028091211a0f141d640b5805e020c0438091004206340c58185056a02d43c0829b2cb2096205ac02f0106062c15a9329012205e41e980b501060c140c2818b031a58f41b49445088258ea05ac08303160ad49948369288a1104b1b95b5170212ec79e404d85e231ac885402f82f20f4c0bc802f2c5e00bc15b82af025205e42dc85bd002e008402682dd06060a744c089310a66158405a8257008e35e42a1909f091243340b5918702a64d0469882810c6505ae4488ea11f5e3c347d091371f4d02d62b08259048a122405a81531a624d1431940b5912242544d4404d856e1ee415b82af0252013430185fd125e34c421a88910169013615b81390b4a585450d93a91ae62abc39d86de805f05e401082c902de0c0c01782d3009a095c8538d791302454c0b581898312011c0c1963c82d7110c15a404d805e0b4c0b8816f059205e4010804d054a054cacd84bb1a620f440b5404d84b2092c15a90e3053a0bbc4c0856122a6110c2248355069a255c026444986de0f2c4ab4443896e433421f83d10c6a2512017c16f02f216e4010848f0af608cc2218257214e35e44c0909f0432152c1b7926b005e0a94635947c805f35e416e84b70a8a3c5473690271d92371c80990e1005e435c3f5444382f2123c2bd8233041e05bc1648017004209647be809d06de181c2ff844302720a9469884352b361124158854d17ea133447d42b18562580a221c303056a47c41778c81130105be0b782d308861ee60a98d3113a5110e0b882b526525854423416f82f216f4010848f0af608cc107811f0886095c4628047019e5af462d934103ea523c05680ab02de464c04e8d03165a1ee2221c48f02f215ec2dc85bd04b225a4164802103ea110c25d8d3112960dbcb28933b004d110e119820f023e110c04e80b306de0f8cb524969891e231615a81790af6231411949598bfe0f62247c01705b51226aaf936c880315347b140b384aa1004059958a85630ac4507848f13e10ac61588488891f123c50c48c5841e047c01086070bfe47c41ec8981003e316c46246cb841e047c2dc86070bfe47c44c086cb1901255e83994a4929757ecb099464925f0abc3198ca707b11ee630387b8923f35c49f848fb850e28fc9598af88c1b4a2424e8bfa8a9b371c07e8e228a171cc42a68b5e890f129c24e8aea8563126c2438a1282f300dc00bc0210a1623ec0bc85bb0b821d2400b88b082f3247c49485930a4a1594761882713b215f42858367004a4c4415892dd0ea219d49cc81792a82096479d91db2c2a02b491142b186ce14942b28ec3104e4c9c49480210c1a0f6c0ee80ef01d6488ca3e82b0923f005c353450b8042142c47dc5bd0b7251ba285c0170a15231610b867e8a17008428585bb0b822312285c0210a1616f42dc8577130e5882285c02111061a9c292805f2a82142c1b3836d2a2e06544968a2a8a17142c44186a70042149402f95411d8616ac41382591e765b0c8ed48479fb23f3c75688471c9d07f6a0f81fd170123862968d31067202440ca40e781ce0ada45cc5bb23cd22ce4ec960d285522c64c386a90aca450a03cc433189d00263b5800900f1222e7d48e0307463e62441c57d0d4d2206a47941502ad190632086e50dd6473a43ec2d116a11b469a086d08a8b13342a2486b83fe5bf242ed0731f3902de05b96708cf30f5cb3045df8042593a1aec67906b90d5e2ef83568d8b) (q (ReplayFast.packedGroup 6 0xa1c58a4179a53e01b43188dce82db1004b014161897e130c2628bca81e700143e4407986b6580a017d2890c1a2ef200bc021002e00bc03c816d0042005c017852b0b761b943758161030a03cc49385bf02f1061631d8987169d03ce00b802f02c2062c03c8891060a1bac2dd85bf0de214ac2d2886b0c862e3c0fc9283124a555412b85f311860ce496f80f280f3005c01785bf02c201e4493817990d64fba0b0c02f0b76005c2958021030a05e40108017005e06140b68161030a062c4708161005e005c2df9541030a249c3788f292bb6228c7b1849519b9062e00b8657005d06160b082d7005e058400b85bf004a413c29582a70cae190c93583390022011433f90e30991058600b802f0b7614ac010807902c205e631d89870aca38fa0b0c079005e005c010816d02c105be11c823101123204112416d8b7621ac32187010461058601780790b7e55049c04079802e00bc325802f002e16fc012802105b616ec295865710d6190c19c8701012608ca02fc01f0542095202ec2170461010631f8e40805f010401780170a563b0c2d58c39104e05ac03c825900ba0584aa7405d8082005c295802f1d8616ac413816b00f209642e182a920e230e42c989d900ba008402f9541043e05b40b7908d2c2a32ea0b7c67d03ae585434c8f331e7e3a1c6e28edc82db005c01780410a563b0c2d5882702d6217c03c416ba4d6096203cc041005e005c61c852b0b86164c76185ab104e276402e8259017e08f434c80790462553c049808904b2318c11240ef94c60a344ca4079805e005c29585c30b26010461c8ec30b56209c02e80ef04b202fc156802100f2564c043809118b60ea2077c02100bd01e60419541125a289c51a8a21131a0a2c518404180ba010403d80170c8a103c017852b0b564c9c4138079086205aa03dc36706d208e203cc05d00820ab403c843d026a005c017852b0c8a16ac413825913b203bc107811f00424d0403d816d24260a8a0b6d341044a03ba03cc05d008203bc107811f005e005c2958021086e170c03c82ad09f2165c2c884d904b2316c9a0807a81df08c41b6822e80f70f644599211044901e600b84370a5600bc2e1859704b2017415684b718b64bf2020c0170c8a0174017852b0b4a16ac4ec85c3104e01ec1e4807904b20104216833708720da4abf8c63032a55044968a27144228b451888e51451010629586450b56209c2e189d9081e01041548155029a41c4b7895411091010629586450b56209c2e19327081e008402f8259268202fc2c980212a8245ccb0a922323625aa488881d1008101e603d80170a5600bc2e185930c8a16ac41386512b8e103c02e8021086e01e426d84ab04b202fc9a093b70ef255048b996152d524444020c04129a23d6a03dc0170a5600bc32285ab104e194499389d900ba0f6c8c8825901de05b40b78431055a04d429589d9264e05b401083db00f605e4041809106c607920bcc52b0b56209cae3836f06964bf4355416f8a5619142d58827264e103c21e816b855218da077c0170a5600bc207802100f210a4aa09173096e58540d6886880f703bc1a78c9e80bb00bc012801700ba49ac7f2405d802e00bc012852b0c8a16ac4ec882704b2017419b8c630b561dd4347405d805e009400b83370a5619142d5882713b2096463182a7085a56ac241402f802e017401785770c0617f400296b6805f01ec02e802f0b72005c29580210462083c08f919912be196a0b0c09b0e4d01ee02e802f0b72005c295802123321384079807b0106021c0488161029205ac0144161802e017401780210b72466460040f39a620ab202ec01700420584017801700ba00841e98337085a413c322898106ba03cca2e823904620ab4044820f042e047c1058b632d7a0962079c017005e017482780f306d20652079c01700ba008401785b9233210cc82788911f1a39340db8fa880bb03cc2bd8021002e00bc03d809b011216e432289810462085c1e9820f023e05bc21882a9029a51f41ae81f518d601720b7c0f30af600bc010801700f608c4322898107a6085c20782ad0416096462d816f25fa12dc2a2927f060e576a0b7cc5b25fa12dc2a2962a82c31584afe40f38042005c017807b010619144c0915302a616e41e9840f07960ab401180f3087a43348d880b481e716e4011840f085212dc8f680b5ac2a0d0203dc633041e047c02d895f1301016e2b0804d8a960dba017c017055600ba01bc57b268a08ca017c02f05aa01340178017004214ac32d86190c2e4cbcab0857b0b72181c2ff83d30796257c0f088d710ca008c01b820f09661a3c69781fc809b00bc2bd8021002e14ac322893107a6260420785b90796008c02682330d1e4db41b180890126591c38e805b261601ec35540b3850e2c4a03dc54518b6345202dc0210852589c25b404d8042005c32289810a9200bc113857b0a96516410c85b90796008c1e982a7268a10b421983372b2a1b2c2a28c6b019e02ca017c0170556005c2958021005e1a742b086030bfa26043e4861b0c3219141e981df097611fc2a296ab19e900be0178083010e02441e98017061214ac30385ff07960da41b1804d000a55e2026c5b90106008429585ff0c0e58640118185031a0a9c322804d00b60c0cacd8c6b11e603ccaff405b810610f420785b9004606140c681710042) (ReplayFast.packedGroup 6 0x9aa105c0c70379075e9a48ae683232aac5628a8d102a2b7a0b6c07305b5053616a806a80ef01dc87b8cec80d701ac1b383d7004a075a035c1d703220f5c2f581d7032201ac0a6802102aa253410582a507ae03d412c84f7004a08cc31693570b2e59ac9a68f5906b611f42e191012a5a0f5c07a816d1f8a0ea424e834105f617f21d4c3d7080d082e0f9811483af098c035c19107ae01ac0eb86110465075e0848111189a0a94010804700e60f5c49b84f7004a095c0ab8067043210d421783a909ae17b4407406b87aa064415282c900d608a41b384cd0a9e04240888c4d0042011c09c807307ae03d4065893704b6055c027810b081e15d42b48361079a087410581d7299205640ed83f701fe104c23d87330e261d5417a86fb090a12bc4758603170e504c52a460380e60f5c30185fd1709180e309941314a517f61448b0488f700843c196b318810fde09c8073293e1f2c4a38725003a58241fb89fd14ae1514a09406b87aa06441528233021204446268021008e01cc065893704b601ac0ab8215043259ac19a847b22c112563dd8a0488f7008407a8435085e1bec23d848883af12546288f348323075c1a7819089ff13fc958967a89ff393c70581b51fa5064613181d703220d3e1eb86108323075c12d83d50ad215d40108229056a59040c886fb289a1f2c1b3810902220f341a7844120e6076c45384b48323096c2b48575056a59041b384cd01ea13fc1b08441097656d47f68191140917ce010874d2d89162e880959b096d120e2c2848284175a6c4b3820b2ad1151e1cd8fe28a1f2e8c1448b0e8a0b573c57a44ff9c7235fc02a84fe843b0d4c10e44ffaa4641546bf44f78a5a0092209c413187a3bc499c8db888273acc73d93c11b210a7e5aa8be5147629ca0fec4270671075e20983d7004a14b4119802107aa0b5433c81d70b760a7c37486ef13c207f214fc41307aa08cc16a81d70b760f5c012852d056a008445a829f269e0f3401184ff26ae4e9c8cf845b219a10fc27b833889ff14b40848111019a032c935812d00521b8c21f429f8b760ad4296823300420f5c0728217042a592c4a3943104ae091c14f9357005241e427bc35b066e123e1e8816c83af0f5c012852d0cf2008407a85ab2a3e1d5476188271c3e164c0eb919b02d64d3c0078b2d096e12262a2960288eb0a2458d444dacda123c2f78cc48827098c0888109046607fc2098215204a24da209c2630222042411981ff04b60ad4096834f00ce24da1d6c05720110d0624e8340843b2434a6441ef8632015c9fe41978a6e084a0c8c7bb00ae015477a4183889a151c30f867a82cf391c617416582ca33da04bcd0d04b501ce002809700e501fe35f80758e9a1bd2039c07300fe07bc0cb81652ab6365a039c07506d2059c03a90e30322565c28784ef1a620d6c1ea8021027207bc09381dd03360b5c169935704b602fc49b8825009e087c12282c902e20f5c07a859100e615620b3c0750322059c8e081091a62098a0b3c19103de07b48f0816502ce033449b84f7067101d61eb802505a606440f7817101ea025c1e682d70c0602fc08480cb019a13fc62681830556008449b81ed099a013c10e835322a649149238d2706de04cc2bf8ce127d2141403a421d8336013c1e683d7004a07bc04b82d709fe096c83982ab099a060c09c83d5032205c407a8489293e08746338dfb22060eb426686fb082601d65c08074875b0f5c633819b032212ec23a872d0e6617cc1eb8025099a05c407a807380e651dca3a421d812e06440b883d701ea45842c885f30f960874230801d09760eb2244c3d5012e05c41eb80f50bfa5b342c884b3091113fe76f84ff2b7a162a301c3d70bff009413145fda0c2194a2f9cab9292e43022c8c74115da1d0c57443c58a3a0f122acd4b3208915367a48ff50bde3fda031cd0d00c511d623a84b48a93540411c454396b20b345f4450b96820b345d244cd91763ffa035c1ff00d600a2176c12d05da0f6222ec3e308b912ce9b294772a1d01d624a807518a2363224acdaf0eb23aa2247d43f1fdd12267708d9f294e3a3a039cead00e636c21d4d0710751120e28c85b70fe2422a239c3a118a501d603a80330fa511861d0949088932e547808b9a888711cc05c443992c648120c8c153032110067b28e8f2a16367a1f9d365093a543a1e2c3c51daa146476b43c58a2e144c2888ed887871d7476543ad9df6371ca538ec88753429c2864191812e07bc0c881650042059c49b93a686ab54c4240434f83da04b405b434189222fb2190c4cf093a1a0a182c93702290bbe5738ab90b622baa16ec9ad136e16c44dd42b18926127c56f42a1849a096a145c9832a6d00de01b82a5002e0a2a01bc03705a605c415083cb07a6110422285e7081e005c15a826317121b6c9948c892682033c466824d214200ac25b82b10ac215b436442b1804214c41e1850d0a6637e469f821c806f0a8400b802108820ad413186db191200dc2b0856d0a1a0934994403787a64ba493c836f11d25a4401b82da8543005c12d428b84c62e24140d1db056909fe127825e84970e841cb8e62847b3d3c6288e96844f3eec2308fb8843b36e47598c1b1de1082e4b387ba83fb32040eb41f5800a5a3a0f2ce7508f907868c9940504fd077e00291f083af47c433d9260831b14acabc418b93e2)))) (q (q (ReplayFast.packedGroup 6 0x47c45c496b804201cc3ec936512da17cc65d8f2112d64e8a4b6c7d926ca008403983030d7e47144b596e30e9a1bbc3758f2b051e0f446bc91b1079a41ca4b5c56522cd25a64358541055e0a74652496784ae05ac00b8657069d257e07289468c9b19342b886a692771d1439d8bba92174cd423585010b12102c61d8c9c91c7026400b48df874a138a461c85d13ed22d61dd8c8a91170e7c73047938ea61e4a1fbc3f7099521761438b1a90930e846ec480d8bba2122391d191013642ec8928b9f046d138e01984e28c4f001484645cfa6a60a3466144bd845a020a259d37304a91256010893b12fd10ee1b390b28803173c39843fb835a0a8a1d8c14d04710d3e1a7868f116a0a3c04c84bd076208cc5e0806a876322d425e816c869f0a3c83a868f11c602fc2d2809900e60f5c07a85bb04ae032c8d4823907aa0f3446f859100460d3c0cd859100420adc09c947d0966013c200434f8042103c879919f2b06064426882b7108251f4406804f07620c9cae28494851f1a3c29285bb051e0d3c01080cd019602641b083cd06ce042401183fb0876428c1579431219a37ec0ed919e851f0f5c308868f0132257c45a88e3051e1c4c9d3935706c20f341b38e4b0876116c391909b0c4e427417a88c312151c8e04c8367079a4d5c01085bb07ae329438091950a8212043e5885d0e46222c9b247239bda3c847958f23074617ca147c68f11c600842dd85252dbe1bdc27d87230d7a02649d3836726de0a3a4afc5bb0a4a1a3c010895f2dbe22c42b4869692bf1a3c2dd85250e920d9c21d86970ad250c4157469780e62242347c95f0d1e1a5c37789668d2f083c08f86e90dde0f5c11496e30d2e59e24b3c20f023e1ba4640802112c632924afc0210dd21bbc3478c81194a257c107811f12c70074a93495f8d1e083c08f8099029a052a347c40f0dd21bbc34789630b8200842dd88b112ce02644af496787ae5b8c1b38e2892c71a3c1eb802506ce052e2e085bb00421bbc039814a8d1f0f5c50b868f0049257e15b840f00e603d49a6889112b336a47d58ee52bae3e624abc099129f00140a6494d803a47c2498ca790815242e2f98f8c8943128490048fba49622622f9c2fb04d60c045b98a510be643f447d82d72d1923ee1358a5106022dcc2f990fd05ae00844a648cf802e5a322f9c26b14a201cc4ee88fb29de0a3463e82cd2a9a55141358a510a9e455ca5944078b7e49e2135c2fb0be6005c20394b305aa43f43a08c7d13ba233c13590a4919f101ca598c7d02b60b5487e82c906022dcc0e096bf16d658b40a188cf2566035c06c820f2a9117ce20394b318fa0b5487e874104d60f54852440786022dcc17d840716ce195c2f94407828624c487e82d105f60c045b9894f0b7e53bc4ab890b051a101c4ee87d9041e4acc63e495782b631f24a7c93121fa1d041808b73129e18ac32b962d185a31f24a7c94f06022dcca2694b300420adc15782630252096c5c48817126e08543e5494f856e24beb6382628be724c487e817106022dcc010894f0df61ee44ab854f0be6277415b8263171204e406694bb197258145b445f3a9660c045b986fb090a0b442bd85690aea53bc2f9828d125d255e1808b73126243f4168895713ba49e415794ef052255343f187cf27fe31f24a7c94f002e255e04c82392965253e49890fd05a20d9c624493186022dcc0108931129b17042dd8a0c92630c04b468b72925f4d2485249278042192c7fc45738ae64a3a3c0c78110f118c632583d50c62005c43c463187aa005c318491f8e92192c2df8979226a262430548fba9660c045b985bf0af649e2479c01704c62e248ed819491d30ad432a894691cb0f5c00b48e1ada6115246fd3652a69235e2118e5c918b0e949bf48bb81ea24dc02790549167229c25b46998b261a62108c537181e1e84829879f209a148c10892fb267121be28b886f26b121ce28b886f25ad1cae02b85ea89c717bc288872b09c60cba434d1ab22e1217e1dd836e90931aec8f94847ad2a40a23dfc7bf21bd0dd6960808283331d240cc8374904b24f4a5b4815a89a51c23f8c27704b515ce01087490ace15ccb6247eba89e4ee23e9c0050efd1ee638a93d88c63008431847a38dda1b9c3258cb70afd1e06010898b241d1dfe37686e70f925a5a3bac017270d1d7612493988e53500c43947279d3e0e5c75245b38a3a16ca125ce5b049639641cd8e528e330f5400b46e383d2053236fc125284d114622881ec831b1bc40c6403787ae00da365d0af225e261a364c5b11ecd0dce1b987731026469234ac37323491a0e2a786a68cff005c30546538cc60b4465e46378b963c1a31ac82f0fce1ddc40c93b5020118c64c592048c5b0b2c57a461f8cae232a2eac5d52541184e002859e8bab184ca108ff08ba70f4c1eb80210ba649c44dd45d38ba60f5c3668c291f61174e2ea80210ba517561eb874f0c16175c4d7916d134e54dc01089bb07a626d489890d310820dc485e85d5135a12ec1b989b3090246c40cd8f0f29420e7c969461387460e84713460da406367a301c4af270d11ce20f84728bfb327426f45ed89560fc46b784dd0e3a502a0c9d0fb220604bc0c945eb80624b9226bc5bf004911f64e88995147627d223dca07050e10be1808b2a88271bf41e381dd03aa078cae5945287ef0d5c5af43a98e7e) (q (ReplayFast.packedGroup 6 0xa1c4ee40b387ae1ab43e886c30a9e099c461856f0ac60b443a0814d0d3228ec188865d0e0e198433187e30fce1f7c43f87dd0faa1a340028269081e179c01083d70d86053407f940903161d4c3988b5f0166124c0ec9206816702cc4f741d98342462c8db81d92106460449c42678d86153c1eb8021029a03fc133865d04d61a623f7c5bf25d2099a3e8c14d164105b61eb85bf0e96509493c8263171205b462d91db05460ab2134c3d704d21ab43d7c6c30e1f15ec8ab46ad94720a1c4ca426987ae053413486ad10ba0f4c0c5913110961fa436c8b208d5b1b0c0a680ff0b7e1d2c2bd860a8d331ab4590426987ae0084361814d01fe27d416882690cba1c5434c85bf0c16153c0b685f326411a661eb89f513d652144fb4269829a0f5c4fa89eb00421b0c07f83d313e2099c4fb88af13a1099e00285bf0e962714305414d8d320a2401086c304ce05342e7807314c5099e34c82870d86008416a826726a615e4b1442678d321ebc18086c30512008416a867d07ae1f449ef87e30fce1f7c3e787dd0faa2d1c0ad826716de0c0c66f8e9b04d23c2c12b824d1f2620146018585263a46e47c88bad24ba30fa134c23b04d235e46d181ce84cf067c905826704d20b1c38781ce8fa31a6414483d705962d1a3d7c6990512008414386c30f5e4d4c48f89f68f5f00841eb8bbb0e3f1d2400282d5051e192c00e85bb0b8222e42b392a68d331b0c34c89230b9d1b0e7cd93648d3302540a643fb800a149c21b843311ca1bc476185ab0d32009400b809912be08bc36182ad022204241ea812d243e0fec25b4699800a1bc429386988d87026437888e521da149c21495bb0b564d5c1ea88b280bf008428682550d86017a20ec41d1ce51a664a495c713b21a6213ec24520ce09f410a871f1efa584417b477f851a4862178c24505e2077447d477d99f23a82042c085011e06a23abc75705a20b3452547579c0a29d2108cf631fda3bec6e38ec90422409a380c5d927351bfe43e8a4914d91bde042808f00511b8e65b86a88d8b5a14484466b87ae01cc51844358ba626da1f6c3bb21610fae02b853923f90e0601b83da86f3295c0a18b80868b1a7c16d433f9fe21b4c7f9431f8d8a134213ad6432656107c81541fd800a58f203bc05700ed051e4728024827b192421c411d8b9a09d2054cd991e463c947968d4300ae14d49d940a7aad6109c19c801100260e02005d015073e389480a839700163fba004c03b1a224c5c00487a6814b1a3ca1b400b8dc601249968ecb000a40bc0058e6f086a0da41ad868f1b9240240ab805702e24b9a005cecb0dc64cb48178005009207dc80a831b007634443cf87a70f4a41743be876b10ce047480f842703fa0da484484ef06b637248048057001602943ab80a906ee3c5c9bb83431dfa111c87d801b1876327413b8224814b3724804803b027a308a005cecb2012015c80f905d0076355c0fb90150636002c3ab811721f6111c1a384e510b23f52005c057001602941bb80a7028e0d0c1a281730cd646243ca411d9d9640541f6841b06f2183c08e803b03ee0c6c688831f0f3e206c3ab83eb067e0d6c80446e3a02a0e6c813440d881a316a185c1691a1e0c2a36fc4d90dda12ea347c1270dbe316a1f6cceb07d919e600294a887e714041f9428f8c960a3a334c6f10d1d0e1e1008824826300144a040eb81d60e1a05bc131016d13de2de84f680470f5c0114641897e19a231dc02120f918468bb9682865f146c1974573804258322acc0212d65123e01096a887e714243e8430b80e62552128c02104a10c0e1eb826300460962147c2d50ae507a624f913126ce43ba0b6c56f0b7e0c0c46692c305421dfa0a6c4690af20b546a4414b83e2514208fc06f0a9e08e203dc5750dfd008e1ea802300e6165c12b807b0b8624a427b86a7013207a41d8938c80f7007404c802304ae170408f81e9076205349ab822f0f5e150441383cd00f60a3c089907302961bbcafb414b8dee342c919411f8b82095c03985970402020c0f4811f2bda15948f3411f80e60b6c03985c104ae020c08f859103d2008c0a583f32a1e4a1c15b813911221fbc2cb8201283a3ea44f08a9a829701cc12288911f1a164412b8073010607a42e08023296651d415b813900e6165c100849d11d628943f78fa913c22aa208fc16d00e64e0203cc4f70b85008e04c80790046165c100811f0dca1bac12b81e9196e329431d8c6723c608bc1e692aa823f594c01140798c22008e08f823904ae4d5c2cb89490e3253dc08986e5079a008c240958301ea01e4013411f84ae4d5c2958597004a2524a7b86e50cae0ce438c83cd06b600446898481091d044e2df8113004a0d9c089811f0296005c03985c10b76008468c41998b7e259c012414b802e02640a5834f00421904119414b802e026432b86e2823f16fc0898025002e0264935811f046621ac371411f8b7e044c01285c12b2e2ad400b8073144e0f5455c88090de2052a089c01700e602642dd86cd0226510408f857d0e0208bc32182af12d206649af82b7265217cc698830a8333005c320828e823f005c48d81138b8216ec08f8021022616fc0cc93650cf10666010801700e602642df85c10b761f640fc964b0332095c9d184210ab119e600b80730e3254d208fc0170b7e17042dd8679004225ac107854122d6) (ReplayFast.packedGroup 6 0xc443f187cf0f0a03bc0ad802105aa05b43e5820f042e53647bb829127c20aca0b6c09922510566165805d07ae03a449d814d06221f8c3e7806b26e2083ca6c8291016646a42ee85e101de00847bb826e829b0174059806b04fa17ca077c2cb00ba0f5c074893b00d60c443f387df21221f540779371047609140a693b907aa099a0a6cbbd24162dc2077c2cb00ba056c1eb80e912760c443f187cf0fc221d43f387910fbe083c17394d9058e2ef4148870d12ba01ac072826511f62dc432083d5176903a602e80b300d6008413e85f301d213d43ec83030476008c1078215017e24dc147807326be0f5c03580ef14c6022c52894f30cca067c3f187e70fbe03b43e787910faa05640b182c30376472452e82910272297c1ff95a681df01cc9af83d702b60b9c0778b71020f067c07640efa9e609aa076c7e30fbe1f3c3ea82eb058d03a603580b300ba09f42f9807309ea0c0c01180bf051e4d7c59e8a471692067ca7087e70f22486c0dd848502864e1c5a0405d80ba0e04074806b00ba07e42f980b303b20b4c16a80ed051a11f2076c0b303b20b4c07782d508dd03a6074805d127606cc0ec80b300d60b4c16a80ef020e27444fa86d906020b9c3ef820f250608cc19780ec820f017405981d905a603bc16a8475051a424c23740e980ba24ec0d981d9016601ac11492830ef224a416982d5293e03bc2f980e903b20b249ef87df01da0a3423a8b9928c62dba076c9d113ba27d44f989e90cca0b8a074c05d0166076403582290ef224a402e80b303b20b4c0778143029a04e4035949f04521de40108b8904c6033c02480e9056a191403d40e9854e4b2a02ec3d301d201749af816d090a14142f9806b0bb2179c0598021052e041c3a085450622005c2bd83cb0fbe45b4a9b87d5207e252c19a855f03ba03b428781e528fa0fe415b818b066e00da2afc0b300d6464c4a3823b20e61ef4133450f83ba03b40f28481265e0e3c1fc83f1085a13e496090c882db0f4c28285f301d201740b68bb526be4e920b6c0e90a0a17cc059816d14c228ec5a2416d8a0a17cc074806b0bb2179c0598021274250641648995117a2304528921702da299a282c0b300d6527c303850481d302cc16980e88a0b16e42de85d9004209148e9911303ba085c28688650c424cfa02ec0b300d60b54002802108d215e485c874f0bb21a8c3e4805d13010e0623a89d0858b190c32a850c84fb0394010827c84d72d1c1738bb884d3194435241498afa05220ecc06b03b20e044ee819f13e61d1407480ef04d209ac4e882cb06221f8c1628785052214140bd80e901de04e40a182b30ca20532282c0b301d211f21c0c0e901de11d4165838088eb0a345a3438181d203bc035828d168e056c1c087e727be2eec0fc826b16de337ca7080f9177204e4a66438181d203bc059806b0f22005ca4f826b16de067c1c0846f94762ee21c0c01701d203bc059857d051e0e4c0d9870302990cbe122908f0692005c12e426982b627420a4c63d0d4d03a61348195029202cc134806b045e239410a80e92326091c15dc02127d903a603980e9219609dc8ee4269813602ca083c10713e9099e5b6920b176d05365d1828d13d5052605995b900d602cc03981e104ce2dbc5a381390292053c0a9818b174617142f18b99098a053449d8281036505360358b8f0299099e03580b300e6078414689dd13a21d1413381390292053c0a9818b0be627ac2e285e313d213141348281029a27da140c6b5288e1294475915105761c42134c19f00d618ac5c781b30d6a506a133d5b90165078603981d9802e527a0c5c46f18e102ce0c581e1016619f49d181d915724e840ec80b30cfa099c089963484cf096c03582450be507860398f7e83b359bc0c5c18b07a602cc33e906f0e9644b20c5c3d7002e01ac1e585d90c160d9c1b685e7031607647d68da91f3200cc19785810b0a55547d041d99ff602ca0c5c00500d6176430585610ada00840c587c903333584286418b80d6176430583cb06ce15842b683d707a60e0455c82c900d6527cb5d85f3271d02ce0598abd031615dc7bf418b87aa0664242818b157e078455c419983162afc0ec8ab9033207861808073238a4e920ecd19d1579066655c849f157d062e0c5801d000a062c55e80b300d600843e58541235209242b891e683172af4059806b00423dfc2ec856b0abe26249ea824903c1053600b944c820f2ed45b88bbd12ba256c90b40b3957a02cc08383d5020e01cc8e2912c820f3dfc035874f0bb219fa059c0b3020e04363a585bf0c15041e0598abd1efe01ac8d4802310f102ce55e806b0bba1784010952480d702cc0cc850f000a099c0c581d9029a02cca6987410b9e1b0c32b8303019602040358239045e153c1079040810300140108679020e043481280808333062c0ec814d0166534c16887410b9e01cc361840f04ce056c51d83030be645d461680cd176618ac03f81992a35099e05985048317062c05984751775076605985cf00e652b20c5c6cd0166173c039814d29a6062c5d981d90512298c16894d683b3521c51c418b81660f542e7414b8ea6052a059c7af07ae1b0c35680b30fa20b440a688e50f2649e40c59409118502ce1eb826900421b0c47285630ade02cc1318b8905421434322829d050102ce1eb86ad04ce230c05982fd1602))) (q (ReplayFast.packedGroup 6 0x358c2e28417084634ec6328627297517166288c908b7b0dec84b888e807300e4625459f897e14b41e48ba08b3b131425f816107e22f0a2ccc4c1098612fc5d483f11755165e26184bf175100e603e80391ab9147e03e8d5c807300e41ad836706d2345c2cc8d568073340428f83611a2e00e427a87ed20ba147c1b684d71855147e6ab8d010072147c2cb459998561dbc66345979a2e161427a452d898a13042618b93172a0fc45c8451f8a5a358c28f88d10b2e01f46b184c5098255ec6ae8d2b08d60e941dd8b948b2f358c28f88d1007201f426284c111fe1fcc6ae8d2b10720e948c683bb1aa211ac5ca452d9ac600e41f38d3a8a4b4cdc26b8d4706da30921fec46d297d0c1e02e8cc680fb1494183807d0b2a0d6c2968369098a12fc00b83cd07aa4e9c4b2816107c6116a03ec3071ac614942968369098a130425f8017079a0d6c1ea93a726ae25945e781611df2229c3c7807d07fa32945e18bd517a50c1e0a38ce519e60c1c6634471873234aa209c3e325490fde17383f708e22d7c236854b082516163d993368a4b358c12b8525195231d400b810f182600c441e879f20be0e0c660857988d2322a292c017098a12fc087852507620f541e68ac48a4b131426084bf08d214941ea8bce8a4b095c472846906ce149406680cb1af20f540398021098a12fc0b08bd116ee0d84486845705120bec59694e724c602022b9c34f24d5151e40f83e889eb146c67444d7898a130cab7437b872e0dea23dc50f056911a61e6801688c311842a38ff0885f211c7f644218f6e4ba48d943b386ce5a62186c4f10a02165c1758a82809b013405e41f382d2357c85d41af9b1e250c1328080825b04b4b1b81af012a04b4040929f08d207cc6a482d5035d07ce0968081035e58dc2bc929e825b0ecc51e8585025a0f241e98b1d08422c9a096cb25025a0c343f39091119104b60968b25085e07ca210c0810842270a096c42f164e135c3f39091010206bc26a8485002e54bc096442f835e18e423d842e89af06bc5ae8315164e1cec595863908f71afc2df920e876706bc6a78a8a839735d41b741038396040a0d7c3b3035e0f4c59241af965202040d783b3012a135c51e8a8b0af648aca0c8c470fde11ea26bc081035e135cb1b922a89af1c3c1d9442182b22c3a1d9cb270102270c0d783b321322c921d9c1af03e72c9c04089c3161e05641e48b1c835f2ca41668af6825b2cac70e8b0e820f13d401187d903f20394039808303e610840e08d9b035e24dc09682ad2a3a0ad2040c0811516041c1ea8ace820f2ad4039810707ae2b443a2849d09aa212c3f48a990621041eb2f82fb03f22a9a040c4d7020e09f4072807317020c0c3ec80cb019a0a7ca8d808104520ec214fc6550c86251a083c4d701ca01cc1eb827d0ae613d43ec801d0476008c1078303051e033408381f30e9a366c6ce81df11d1041e3ab83b3053e53cc08393a114e1041e0838b5729162d4a083c15b1476041c5bf457389ae0f54491807304fa0f5c3ab8f090eae56d41d9874529e61f9c3f0909110ea13545f192f716f5135e491859901322ca49dc884310fe135c4a7862b118e2bda26bc91b0132153c1eb8b270e8a01cc51e80950ae60b2416a894f16522bdc3158527054e4ad444387e916ba0c4418186390196033418083392686135c32191010542076c0ee81a5182915ce2b9859987aa2c922b9c573165650240398a3d05a215f4594457380e628f42b9858585962bda2b9c54f00e60c0c066951b0c56192c3f58b288ae31cdc967456f8d7648f228cc51d0a323a9a2b5c67b297d0c2e31586fa800b00141854567800a242a2b1c0050dc5157e002868e8a9300144b143f7800a0fda200c0050801125600284948a1f0014b4443b1800a0ec2282c00512991146002845089c3001481b418d800a0632265c0050f4511f600288e088eb00142fe4413800a104a0c4c00503110bb600282ec88e700142a4446f800a220220ec005117106be00281ae872300141c8412d800a04b21fcc00522c50f660028598870300142ce432f800a1a82175c0050f050b9e00284ca85c7001440742c7800a5262161c005284d0ace00292e2801b00140064297800a0f62135c0051a1d099e0028cfa8403001465641ed800a1fe20d9c28d143d049e3c683f117b1039e73395c302ee43fa02fc239000a099c100805f0b3e159c7bb405f800a566430b86190a4e138463f956104ce06cc057857b045e039c02394b1024a049c02f912904ee1cc40f691db03e61d52133c5271aea001413581b304cd09be002826b8aca5a7a133c5272ac2039c2bf8cdb03cb554c31941b3815e01cc8ed81b283b3393c79e8f331d0e11cc7a041b3aa1a01cca57418b9c8e1f320b6c41f0839056614685cb01b218d4aa6414d8bb2324c2b6856125f215ca052c005014903be0028869069103a6008801f031502ce9ff92c7118d022e14893fe80bb056402e406b85a2538202ec0e90116435403580b300b903a603580e9169502ce9ef87e721222d2488f83d51689022e035805d00e6291a035c05d00e603bc0748a6707ae053449d80b300d609f4528816d1246022a0b6c3d700e6298c332893502da1f7ca79416d8faa01cc035920b047646448d48a590b8a51e20acc05d124602ca077c06b02b20924059805d05960f5c074893b029a) (q (ReplayFast.packedGroup 6 0x22d46ae4147824606d401c8d571922051c69d81610399051e01c8147039b0aac6324147864e3144207841f031a023c0a38d5c8393000c68b41b59856000c1b18d1682c31064aba889a8247000c1918d1681d710c4a73408f8346425c1bd40038246000c6ab9337100632443d48c048007000c6ae808f0072131426084bf002e11a403983d502c22f3c53583f10399023e001808f00fa352c1b68c2509ae1ff440380eb1a4a0e0c12b8cb081d715e403e400386da03ac0018d01081e023c28d81b507420cac3f6905d0a4a16641e4852c836b103c0478039036a16f419887ed20ba135c6128429186106d601c843708623502001c0eb1a0230ac001851b09ae41743f688890742023c69d818d80fa35442b38d2a824703ac6804003898a130c28d839706f6000c82f83430fda4f2a075c0390a5e023c03e8d75085a34ea047c07d00720f74047932d1aa2413c6328369082a0f9c615408f9a0201f401c808f081e106463282a9014a335c0398cf323b625840578d2b064a32d2047c08f07d2043c01c8c650552335a047c81d0ff6135c99b8c2b06da355a03ec0390392023c03e84db01d634ec03e83d5002e06341be8c4b18ca35741d2957681d711ac2c48474811f023c0e4807d098a130c1e483d5002e151c5c8852d082e2e4a047c37d011e107c6a8408f831a319203ec4c1097e01f42628bcf18960f3428f8baa80fb06d40c6837d064e00e426184bf00fa2ea4075842908d611b42cf83ff097612fc2618ba9098a2e5c1a58953024629849228725078e38648e0808f1571048e25f84c5172e130c5d48b4512a600e43158705185a2ed455c89850afa0accafa40eb898612fc5d484c5172e0d2c01c862b0e0a2d149238a61106a11545da8725185a03ac5d084c3097e2ea42628b970696176c4a98039248e0fd4209852706ea0dba03ec1b506fa312c01c84c3097e0e94063807d07ae00841d183bf141101f662580c706fa0e940da818d064e00e426184bf024600841d18a09002e0d2c1338c6f1a4211ac1c28d0900fa28046b685270825048e625837d074a06d426284bf00e60c1c53583991aba048c01c439998960df41cc818d18be050c6288c86860f312c1be83a5036a00e418383850b9d0efe6ae85d70a56181c30285b907ed0e8e26284bf172e031c4fd41b5836a01cc1e6818d06fa312c26284bf172e29ac1e783a3028631a20dac1b5002e0efa0dacc4b06fa0e9402e83e3036a33321f1c05d031a31521e7c18d06fa0c9c26284bf0b3a10f45e143bf831a312c63781b51ad10c1e1be84711895099e1be8c4b07320e9400b8d34831b06340e4c37d189611c4183418d84ce0f241338401079e171409c8039055657040e0959b039206341df836322190efea478361112a31fc1c7418d879e0634ae041c9807218ac38584c503921c142618bbf179a17845ba418d831a0f3c2a38267077e00e415584010b8a13140e0959b07c629a45c08b4d0596337a1f1c5c52b360f3c13381c1031a151c1df813907c600e4315870b098a07243828a6f14ae506a1f1c267031a0f3c2a381c1098a2e6c01c862b0e16072493d43bf898a130c9768b9284cf06341e78547098a12fc5cb818d079e151c13384bf1689099e1dd83bf077a06341e785470b2e04e41be8327007212fc23f8f7108ee11e4075838512a6099c2c286752b9a4adc021885e84cf12fc4a985970072491413383e30a4e217a2c2c4bf176a00e4315870516c2298223fc3bb031a0f3c2a38597027200e431584c10e0a12fc22a883508ae491c38e81db08fe2fbc5b08a76880306341e785470072130425f84310802105c2c283bb08aa115c38e81db08fe2eaa2c2c18d079e151c01c84310802161420bc4c5098203ec1dd8b95024f17b438a812681f7115407d845688031314261859707922e4a1e7c4691b29098629586eb0c0e170a0c6c5c5007229fc130818d079e10046ae86f10b2a53da200cc4b1a76324466b810f05f3341c411418d84c200e41be8c4b0982130c25f818d17522fac1d283850796173a0c6c26107760ef401c8a7f086e04e41be8c4b0c561c1425f9669106a491c38a818d1aba0e945308b4516c22ed2130c1390b8a00e421b8a7f05f2105c8399669106a185c627826085f3105c2c384430bfa136c26c82f90b12540c20045fd80720df462584c5097e2e5c1d281231ab90be601c844320e6161c17c837d189618ac38584c503921c1425687191aba0e945c88b651736178617f941a882f312c20b81608b9f25246ae45c5855200e22c2c4c5097e2e5a2a3c37d18960e941d18d688a3f031c50741278e26049a20bc4c509860f541e48b93018e27e21bec37d1a010f9e26b87ff0a8e34ea1becc4b06fa32441ad83e71006135c68b43e786ce4d8c6ab437d86ce0d6c1b48c351816307c99b938b10050c8e1ad8d00824714ac4728a7c821f1854091832280fb161494c403980720da41b3807d20ba0d6c08795811869043e01c807d20ba0d6c1b384d706fa347203ec0390f3e0da403e8d631856357486d8c90807300e4680851f1aa2331c1d0805c8073340401c8d63021e30ac01985c518ca105c1f388d71a761fb4235905d218a135c1dd8d168b8b30ac019807d1aba358c1f38d3b0856159c6958c85192116f6019803d180d105e03e8d631aba3194695803d084616f2087c039021e) (ReplayFast.packedGroup 6 0x1374389903b05ea0d24153892c84370844216802109ba1c5c38986450cb201e41e4871906a21434a0f85f309fe43148ad421181f60d6c21e416b80ba299c1878a5e824f299c7808a5e81d74bfc10d40e39bfe43147cb40b5a1e2074c77c802109621d3438c86570de644e436a833480f312ac09340778e92232a027c03100ed00960059032802b02d438c801701ea026400a8025004e248c027836706b60e4c1af9602809f005c0138923004a00542d595bb1d86008c04c8073016a1c6412c80cd0212013c6bc854500f2546c2958c2713b24de410f95cd042101e600b8923004602641348393057e0d84a71821f0c75013e00b802304b204240668111004e009400a8ec300e6332c28786512be60ab2013c719002a1d5401280172b763b0c011807308d202d42d280270a9e0d8449483af04b2032c0669551009e35e42a2952b08ae5b4421d81eb0dfe1194527404f82120444039850f055a0abc075855f2afe0b8a013c025002e026411c80152b76008c03980f5016a1c6412c80bf0196033401382b72a3604e4a3e804f00f258546bc8545112236ac3ac8ea280f3286c9d493d315d1009e00b802304b2042400a80990e32009411c80732c6a1d542d595bb1d8602d4a7b958f0ec2164c314840f00f258549d484a7004d01e606680cb0132123cad8821d0cf5009e1f1927f1f1e36cc8279220804b005c012835b06ce005427b932700f216acadd8ec3013202d438c80e3004603d4013848881c7005c011802502d600541ad836700f2026407a80b50e3210b4abf8488815701cc1304027aafe42d40d38f1b1eb20ad200ac5c10b76009c012836701c60ce400a8223067a02ac9cb4223804e005c04c8073044609864a782da8447009c01280e306ce02aa071c657002e0d3c1814027804e0adc1118367004216ec00b80e30bf5088e11182850157008405585bb002e0984011809908d24e9c0b5836f01c6329430d83810c2e116415e40ab8b76005c1308023013211a406580cd24d602ac0718ca50702185c1f982bc850b009c15b42239c02009e00b8023016a088c013828504b1009e00b8073022611a43d5802712e60292142c073014a10c41a74223802e008c827857304b1038e04c82610dca0fa205ac0170132038c111934d016a1bbc37486f107d200842a48ca4816b005c07182230e3212ec2158023269a12dc2078437016a43b48f6838a816b026411c8d790169088e071801700461c6401082230a561bc499389d9096e16ac25d8d79081e10cc1fd8429114e077404c836f004603d438c82390f6a2564142961524ca0f8a1f4c059080a0dba111c2b701c7005c38c84f7004a4d34111866908660cdc21384b72b7616ac99387c123da229c0e880e31d8611ea111d34d09ee008c25d84b506721bbc3788d790a0a088a1f3c09b10a10f8e03983d70cd628d49438a27223228ba1e7c049002e1b3a100ce9718a63d3a0ccc60911ca1764010856104b6092401c82af0bb2080447280210ada15840cc43c7a93e295a1dfca35259228c21d5c36108a90e96180889e874717bc005410f82861264087439985a228d21caca3714850e461eb80170aee23da1c2c57b0469072692f81c887070174794406987920b6404d88db0a0615f44419165209e01a41b7437d80ba3d9a1bdc05d24550dd67a690571e890d660e8850686873db44da42bf804646a2159cd85220e370a004c513001109566d28dad2c3a35da0b3c0f5002d048e4a7822e81570dbc29781ca80b723942bb8554806f0d6c1eb801706c254dc05583d307960d8c12d933b006e08cc892809d0f6e016c0ed844f23ca151415f82b302cd016e210808f06c900de02d80ab06c60d0c01b90e305b500de1eb835b002e096c99d823b17120d84a9b934107a60f2c01b84fb06b2048c3db824523ca12dca0887da82471404a218254806f0d841ad83d30156016c1eb80171712033c01b825b267608eca9b92e918b64d041e58343024613bc1ac833506ea102c9f291e486eb439c16d4123aa6e00846a68a8328e2568c15382f50fb658549ed8820806f0f5c00b82c9006e205425d812312890d9602e88a280b70d6c1b1863300b60d8411c93b681570f2c1ad836106c60f5c1b2863323b6449405580af232608e4aaf436586b60f5c0c482ab006e02921a1c8e506c21552198ce3508463b3a195d4bf16be0e42192c0d907550c5e18b83191fbd0c8e3938e9c860f00c449f42b3811e0172145cfe7072e4042099c13306da0652099c8e5026654a4adb862482672394493897b0042149c321828b247e1f4c29e867b02d223940108133230e18ccb4e932d04fe4fb2099c71d02a60d940438187248e4fb40998d3908a10a2e3a58021130652fa140d49f2a8109d682493f6812b099404a893c84cf0a2caf7400380060a0212bc00310a9073e001879881f3000c07c41cd80061e520e4c0030f2d06d600181ce831b000c3b1416d8006225a0b0c003109d051e15384728247590c13a816d1cd9043e3a194011b6d023e230842e80fb36e46e3841f1b0900e629380f30a19000e0e483610006345c0a381b50072048c03e8ce5192234eca498c650552335c6079355021d01f664880390c3606d4091803300fa355c6a88429031a023c6ae852b189e19f4607922f0f3e14cc82f8827070632d203ec123187a01f41ca83a11a56))))) (q (q (q (ReplayFast.packedGroup 6 0x4864482928d105e3d843f387df0aa615442d380c510320ee46118767041a2134358865f02c10006513825500ba29940008113036617cc03f8a4726be18acb7541b38002044cb5f8a5b0382297c24681a1049a298c3a2805d0cda4962016c23b21be28e2000c001049a29844ca8a63117a230408981b30be6527c0168a38800322fc38f935f01ea096402e811301323cbc6cc8001041a1e846018e8484b309641ea805505aa29941268a630592017412c8b5d0fce1ddc4ca81c12d7e297c52d848d02aa02fc90a8e69147207e4528425994c20b241bd42558c62192c45f8113049f1d2421c960a849b0934164823506c909361e9837b14c108d61b3822186d208d402e8221209e4e0c11c8abc84430da4110423586d20d9c353904f0443065402e8239044108ae27c83d9114d088e7c495b4844324b4513421f8476472210dc5b10ae1084604c86d084031a6c0fdc0172c7103060608f6283c7035c92893f70a9e20fc86188d30469074e2e687730eee430c438811d24de17e20d4c5f3283d00561eb8014830b26ac1468aac82cf011c0aac05504c5054e3238184828f550411c822f0a82089209bc5612bd504d612682f28263186ca074125a5260914b45411f91ba1d24325871d0a7a1cb208acae72a224e92075c20105ca57843698e95279e3d32033c2d511b5018613681b480bf021c04881a88067110486682b4805b057c9fb4029805236a404c8383005236a4855802d002e3eb2016c327005236a42d2943d072e1b447d04029805a00cc02a8028805b00b41b38faa80533e647d68cf11892103c1cb83a1005201847d04033806601564728014804f23940134033805a0ecc7d5402d8a9e00cc01694c71e5100b62a7802d00663eb4037811f086a425402f811f1e5200cc7d680551dca153c0378f9906de138c1cb83a104423e847d480b12676163423586c4806f00dc1b740338a9e00ca02ac5371e5201547d68511186621843d490d91d41015675080550a2e059c82a40619f52159c4b095c280bf3eac6d48ea126b21e84829835b1f3e53147944033805a005a014c02d013236a41eb80f5002a0f341b38fad1f3200cc0148e03287a13d43fb8771184234148548f0c805300b41b38f9907ae00547d6851b013236a41b08f9f00ae0c5c1e680f51e5201741d083971f523e8422190b120e6431416185811e1a11ac01481fb1f4e3b9464c83eb0a721ec43dd87ad07c213b2016c91b005a02647d58da900c20f5c07a801507aa0f340848fad1e5217bc02e8ae7158e12748ac8fa9107e204c02f835b22f23e7c8fc8e4c80bf3eac79485ef06de3e6419d839723de3e8454791832676419a016c0991f5636a41eb8e03005a3e6400a8fad11be3ca2016ce031f5602646d4802d07ae03d400a835b1f5a3e7c9cf8f288027004c1b38cf08027017cae1840f002614a202fc135055900a602f802920ee0ada02fc52720ee00a403381e303a6076caa982c7128e1874156402980ce554c1b380eb024a017c033907703fe011c01490b3291d03ae115907703c6074c08a80e280bf41dc2a093c303b6074c115847300e6078c0758527128e0a7c32280e3002e017c12d40eb80e6005c83b8541278608ac0ca807320ee038c83b85412786076c0e9822b08e605c403381e303fe04c4a6890670e46464405885dd02a64c94075805d0646095409b80571f3d04de2f585210a323ed2075cd991d0a3c947b7872a81c7005c1d940b984d6138412e40358ca200d2032ca63132a4bfc52c403580ca3ab401a806506b6103c16f403d807e0e7201dc03d00764ec2032c065006a0d841b1802106a21c6432c86450556143497582db1ac20272032c3d5004200d41a883530e32019421b84dd0e261c5c32c864502aa51f428696ad04fd019601a8363217600841ad835100f20f2438c80650c3610a422784dd0e261c5c32c82ad043650c499480e301d6224409b814680cb00d41e4802106a201e438c821f0e3a1c9433b8065017204de32c82ad0a1a52042d14065806a087c22987250e3a084426c836307920d841ea80b500ca04dc11c829b2c29019603282970559019695482f72526019210fc21109b200d4010835108b2087c0ed82230c321b1cb324223a97e0bd417b861d0b36599210fc645199e0ab207dcf371e660e5c7a040eb906e02e41c6948d1a724aa201ac0eb0042196423e822303b64c7c1fa803524d20a8a01ac0eb0042196423e80fb0866088c0ed840f006a01743ce85f32bc100d607580fb086601e41e48719088e103c10f90c5049e3acc70780351fce3fc417c9312849f31442c78de2843f03ac010865908fa1154392871d01f610dc21982230c561c642d1821f0a9e0db422a871d0e321c942d1865d106a0f5401083d3016a111c2078249049e243401582ad05920964aed8c1d1d9a16c4036425998a208143cf881b0c4654843bd8f4700da373c39a8689110e1fa436c421f86de32240f340eb885210b403c83c90e3203ac13190c5011d03ae2188429044654fc21683dd02d20f541e980b500f20f24207805d26be11246f38951017e087c2f980eb04f5088e22b845b0852421a0a3c6c724460bd41298146843f01e41e490c50042191432c80b50e32088c0ed821e84473be422d850d0e3a1c948ad421f8ca200149af80210cb2017403c926908fa0f742188429024e) (ReplayFast.packedGroup 6 0x153c1318b8904b6016409b855918b641cc9128c41102e52fc18682b50cba479431585450321088e083826281f70db41b383cb07a61804304856d0ac223942bd90e304b601642ac90730352585407d41378c1218142ec83d70042098c5c4825b049204dc8ed81de83db191425d4059804216fc3a58561250a096c02c85d9049200e202cc5bf07ae4a142a7802104ce0164242862b130632843a5857b0c0252fc32e801d22820d0a0c8c01d03221cfc34488852122134202cc02100aa099c34e874b0dce01642428155017e00842bd80550c560b141e982a103da197400e91412b0d073695482c1126106ee353801c836307c483d41ad894e38ea0d5c2cf1015052e165802880d757ecb0982228047008c24383d50296008c253849100d62b920a5c0232046129c56a406b8046129c4dd80c7090e121403582b902962bbca9c815982b206b2035c9bb08be0a542428a35035606c4035819f156246c46bc83c920e506c64dd80d9035b0f24565406b82ba06d40c681cd0fce1e24415806b0376007409c8651087e2a8c1ee9042835758540d88cc92b362a4c1488aa3279a4a4203bc0170df5008e15e849d090a560c2518acf0eea1af403b876900460f5c573874500e628bc00e9633035a11a40d541ada0f243cc15f9475275901de0398a2f00ee0074b1983cd035641e48cf82bf20e620c487987e928ea01aa0d5cac507ae2b9c3a28073145e06b40d5947506221f8c3f3882b10320afc691837120e6527491b91a915190afe1ee83f125a22b6215ec491094612148918297145a2b341e980b507aa2b8456b83c913660a340ae8ac3018e036497f81b1039d0a5e38c81c0852b2b9403c8adc85131dfc9ee91b8850b0c04a9c427f912209b616d802882db21d40b6426b85b2220a0a9c74902a503be34d80ee83bb19cc2b1413d804204f2090c1dd024104d6363813480ef192403b403f807e0c1a134c5bb101904b6040812c84c30e042864259881e1ca212accdb08dd093602e9542843b14546a2420d801e08720e8c397100106f629387d283130a24840412183a20bb2086c5c10839041e0398188820b0f748424063a322018c941406f818e263200ec10d15da01bc1448a912a760184574812111ea007408382bf2d7d01be55e810d0242018457483d500c22ba40868aed1372005c0e08ae300de1e244098695037901be0308ae9020a005c0e08ae303425afc56982fb155e37dc24288ef13721afc0868aed0416496c09c8a33079201bc1b98ac8820b0184574810d15da04144dc88ef25fe06f61e48ac8820b01841ea8ae880df48540828a9100de438c94941279d824742086c06107a62ba2030c06115e20434557812715da1ad417f81bc824f04341068aae821b2af40868061024e26e41eb8120824f2a440308af101ae5abc94b410d80c22bc42678d7302420c041eb89b9024e44aa030c4cf021a16441268061137254ec12a92491992066c0e881db15c61c6c42993491082211416490bd208e224455e96c9041601bc8be4255821a0184576829513710186126810d15da018414481f91521018608684cf049a1a5c30887df218600748ea8a9104aa00748ea8a910fc61f3c3f3869700e628cc11d90f3228a066c1488aa129b2056c0304255a4620f34564424d957a09345698499155e043457684d5108242f412a88ef243509561268ad3155e01cc7778a32849b2abc0cf84cf021a164417d8abd093a452c9d2813905923802086c3d713721d1c12a810d0cae2332086c10d041a2abc56984990b7e0f5c4dc9349293e5aba106c74707ae08344dc410d859204320e2c05f0ab104360e2874707ae26e447a8979021a093412acaaf041b0bec106424da84a04dc934805f80be21420e2c3d7137228cc0e28ad3112205363a3913d10961fa40a1849924820c5407e814c841b067ca418abc838b1d1c2df874b0c3e195c1908ae3119a13443c58aae837b2af40d9c49b299d05ae39c9506829b210c4208785217a05ec0e281bc824f03d4a9d88f5002e09148c981dd2526484c0a6953682432bc409383d50241049e57689b91be62af2090caed15e22ba49c489b900e60c04b1a88911ef1044e31f864f128d019615b81672a3500b690c830124aa1c0a000c02d14c2017400092a314ce0c04895402d80ba000453392190fc221d43f388190eee0c041ea8995022600b41268a630e6e22f446083c914b201942e5855d229a1db48d180c50b5a308c29a90f9041a1a1435886dc822704841ea8113132904869af802c822701740008a67090a129452d92190fce20642498a5f005a0b241268a63117e1d4432683c92a7e22c452c81d109f246941b890b4805b000453381130cfa0f544ca802d14be124c090402d822600b452d865100ba000453392190fce20641ea8995049a298c255953f0792074452c928d234a153c1b88354824301740008a6724321f8443a87e70f220c041268a630e6e297c093816b0d66239c0df9109018a13aa016c05d0002299c90c87e70f220c04252802d14be049c0b5841b037d00b60008a67094a017490c87df21861f9c3c883d5132a06cc090802d14a106ce0008a6700ba48643ef90c307aa265438c824d14c602fc0168a510d6a470c94e402d849a298c6bc8cc90059044e532800114ce093453188bd118201741ea83c9132a296406c85cb0e6e)) (q (ReplayFast.packedGroup 6 0x2f92045ca7301d21f8c3f387cf0115019e0338be501d21f8c3e787e7021a29cc045c0df01162d540ad80d10369019e0338be70cea15f4a2b40678cea1b3475c806717bd043608682d90cea044c75c88db17bd044e16c9488821b2f943a080e90fce424408681f117be134424e80a8821b05a4169931881d31d0406f8ca327be0c4494f80e917cd037e06f807314e60b4400b892317c9037e1ea80a917be12740398a73010203d44b883cd178a174406f9159108620fc3c28813077248dc1bb8b5502b650740be8141027607ba076c2d5005103a60fc832881a3071c50180d7025a03645e2927316fa4a0c1079191047608542f180e9027a034401082fb01da0b249e4933d02264fb415b40ed804203b486e94e117ce2f94086828e8117067c0d08b7d17b6566c0458b54827b085c941412b936a127c4dd40e383122a32054c0a905922ad402e82d305aa00045d28b410e8208fa054c191025a02a40718ba30722142a071c13d000202a40a6816b0fce42440c38ba1156a064409680730136179c26a848500d60f448c395b907ce0f6c380906702ce41e4941812b0bc902a655a8191025a04f4000807313d6015402e81b1174602a49468f2d1722178c07882e1175e306407140a980ba04f4000807313d62ad402a81b117462d743f388190fc61f3c797809b1b32153c28882370442083c7918b4111524b5402b8b9d01521db41a58b90832301740c88ab500aa06c45d18b5d0fca21b42e687450bf2017409e800100e627ac55a8055032206c45d185cd16ba1f7c86190f5041e026c93641b180ba179c2bd82351e5a3cbc79193690439064655a813d0002026c02e814d02d61f9c3ef9091218606441c283cb041e339c5c84191830e2e849fb8ba2830f2ad4034850a82d701748d391af17420f4c5d1414d827a00040398301174e233c285413d80520b2c5a041158c563f7207cc291055d03be02a878081c301cc16b88ce805b00b445b40b9813207ea05ac0992c7101de04d80ee805b21241ba4017816a0c0400b8a3100ee2b440a18e4f016a04f405c8aad01c200b40d08ae1121e4f1479040e1aa82059c96682f0817302d400b8a3100ee2b4439d84a502864f1447540b5802e28c403b8ad1027a26dc05a8ae7278a053205acaef016a04f44678aef00ee2b4400b8a31028604f44db82c9153e056c05c954102d6038407c8aac81732bbc05a864b00ee2b442ab8ae1091a0b2405c86bf0e32483a05cc017146201dc5688143155a54442fa9150816b070c00bc13d136e02e400b8aad033e02d457385912a22074a05ac0b9278e02e400e8741002e544455680b515b6198c03b8ad1062232bc3f38aef0fba06c44148ae0802f005c57780b515b602e400e866300ee2b449e38cae802f045457380b515b602e400e8663027a05ac9e38cbd0c56005c03f411580ee2b4405c813d099e12640b593c703ad02e616b813d136e01dc56880b915ce12648ac88f111da04545568241030d045616b813d00ee2b4405a8adb01722b9c24c9159108620ac54f83df20862b841ee88cf2b3902e608a82c9057202d456d813d136e0f245638a9f01b2058c05c8187919e2bba05cc13d136e2aec063848500ee1b3439d83010972476405c81c8822b0b5c01440b9833e55046648aac816b02d40f880b90cea0b5c0f940b9803a02e4577807715a250cc54f40b9816a07c409e89b71576031c0028e0b2a2205ac6fa40b5816a2bbc03b8ad115ce126409e915910961fa405c9489278e184408a816b83f2550205ccae700ee2b4424c915910961fa409e82c905ae005c3088281022902d6573813d136e23b44789217155a01dc5688a9f016a0f74ab8801d278e4efa05ad131107e20cc2338ae100ee2b4424c813d0602061c895407780ee2bbc09e89b7016a2b9c55d802302d6210442590bd0fd23b8c55680b924322b840c3ccc92a8101de05a80770c9204f40108017049d01de09e89b7016a2b9c2c88191146201dc242818709a22aec422884b018e411c3f493c7242a45dc0708a8e80ef195c09e807683a7520c55d4191816a2b9c00e83a9153d02d60c8813d03c226dc5188abb03a6031c14b80b507922b8456d8ac70342057406c81cf03920384aa041e18f8a074a070c13d136e07e407041d381722b842558aef0172074c57040b9827a26dc55d8aef0602068405c92f30f121f54419832d158e03c42f1919123a608ec90641d3827a2aec18089b703a62ab466495411e79074e063873b052504f609e807303875924136413d87aa2b9c0e1813d03a62b4209ec1c3002a2aec01193a5027a0c0457741d38e8e19aca308a9e838701cc9e2419180462aea0c3c74700e626dc89584d12a8221040fc90bd1576070c55640b981ea550455d873b0046568203ac757229e026c05c8be10eae453c0c393c900ea009c13140b98172453c04d87568173453c3ab807326b6061c9e480b9059204b495e81e2830f15eca1140758eae01cc9ad828d0e8a453c16480bf00ea04b406b818183a6485203ac75700e60b249ad914f270a142c0f08df30a860a7c312871900e902e68a782c90eae026c117821500e6005c01095b917124fb2043c8e3010e061c0c080b927d903ee338850909e613ec1fc88ce80b315dc2bd82db11ca088c07d805d06da438c1e583d30c0218242bb856d0ac20b241eb80210af6) (q (ReplayFast.packedGroup 6 0x59ac01a823317120aac1ea801b0582089425991ed0ebe55842c58545081e153407c8c511d89004e1ea83d70eaa0534027809900e60994072802104fa07ac4fe801300aa253c01a82ab0606096c1198e4f022209e410a8305058203cc4a38659097601ac0408fd10a99004e0108099047208bc10a8027126e157c0094027813208e401383b2829b0f541eb8bf9029a0f5c1ea830100e629ec04c892317ee5214168806702a2253c01a91ff0dc1054604c843b047105361eb8016827b0b541c9412f85962bfa055c023269218dc5624057813202aa027c09906ce00541ad8057009e04bc1eb813d1d961df44ab80170bde3a3a09ec01500ae0d9c04c835b025e0f1407a814d027a37220a6c01500ae0d9c04c804f07ae05346e686850052255c3068016829b02641b3801506b6015c027812f07ae03d49f3900d0d0a00a44ab80170bde3d4a097c0f52a79013e1ad801506ce026407a953d00ae0d9c00a835b025e00a44ab809907ae03d41e280170c1a05347b28f53009e3a3a0a6d3af0bde04f61d69054825f0264164812e80af14bc02b8d7502a9015e07a809906ce00541ad953d066e10cc216814d027a3d946cf8f530a22015c6cf90551d1d04f607a809906ce00541ad904f027a54f402e83a702a2372471290090162015ca1783c282a303d404c8367002a0d6ca9e904f0bde05446df8d8510e636420a8c099209e03d41b3801506b654f41eb805d027a0f542f783410a220e9c1e681511c2e02c40108e75034e22ec75e415181ea4f9ca5e939e829b03d404c8367002a0d6c8278433027a54b402e800b073639846e091f9200105067b58da11eaa4f9c748413d9b8e39b48139029200e47e47b141278b62049a09dc51120da16ca097c6a7024708e400e4113a09e1a9a086c1670405042e04c8123006a08ba059c15b27c202ca07fc57b006d03f67278dd30be503b614d86bf22221bda073c03f041101f61e78262806300d41b6803100e623ca018c05504c60d9c1b68361006a149c01886930aca15f402a807d01ce36e46e58c51187a0e841cb840f1b8e370405280e90565039e02a802901da03f461e8c0f00461e9c3b587f501fe044c0d180e71cbe4004a4980e92009039e60787a70ed6148c628802900ae325c730802101d2039a07ecff11fbe530472b40ed8ca2029203ece8f006201541b38eb31d9a01741d083971d923afc8c180b10dae5732018c36706da00d4085854100aa00c47478d911d663b3402e83a1072e04347648ebf079a04240889183088641cc833921e806300d4014805506ce0db41b080311ea63d9c6cf95db00ae14742078c17014a3912018c03506da00a4085836706c203b46288c3d081e029401880fd1b9601f4159839701d2370207ec643006a303c3d3876b005203f407f4113a00e325c73640ffa016325c73840fd8a4e303c3d3876b006a1504014839701fa398464b900081fb449c12d4031806a00c401440ed81da36e2018c05506da0d9c29380fd006236e46e58c51181a103c6bd932f014a0aca018c0fd00aa0db4085836706c2098c01a8031040a1e9c3fa80550a8207fc29380ed18a2148c207865b265e029430b90210346039c02b8e5f29264012073c40f0bd6305c0738e610dbe460c058832a81db00c47f88fdf0a3a015c076875901ea3ef407f89611fda20b47f140fd80aa00d41b6836706c2149c6c88ebd1d66015c766851b01fa1eec462840f1bc64cbc0528d5a81fb03d407e8de300ba0436759851b07420e5c7648ebf01d203fc6ad8ec722664afc208410b86da00d4117827e81ff10dc20140f188624cba076cc171cad02ee2d8849b232d024607882e0811b260caf740358176149c34e8059006a0b4c2658c670cb610cca2495bf054e47dc039805504b603b40488151068a59acaa082e1011903b601a80551712098c03980ce8177055415580bb0a4e1a7402c91f7006a01cc02a82a705a60f3c2bf95bf2892454c12d80b9068a043462040bb855602ec34e8527054e01648fb803500aa02e487180ed18ce56fc13185df099254ca076c2d3006902ee01a80b923810236451967521620ed201ac367006a023434e80551146576cb3a83b5081e0f240764035811a0f54046805500ba096c0aa8367079241cc04784db09b212f4293869d07a647dc5c491db06c2008416d8569006a143413082c50c361914132824501760acc8108d5b0516147486c879f0f4e41343fa93eb034622b201ac08d0d3a015412d82c90c56153c6b082eb1b9e53f458f80350d1a056c94f88850f0e47aa046c367025e15a4114822d0af601545c4815504b6008434e82c90a4e153c1b082a70226042408880cd06ca042c1da808f027603fc04686570c86245c16286ed297e0bacaa88f51041a0732046c5270eaa023401cc0391ea20baa09dc95f0fb207b2089c25b0c560f6c1b2810b25060ed42308a150226373a097c69d05b5044e346913f09a5043621e959b0d5604bc206403b807638ca07cc05d05ca062c0db95e0803f11ac26f801f071903b602a90c52162070463f40e98852159a06fc3d726820792002c1f1000901be07a806f145a0c9451440d1a9c643aa033c067002d022e24e8c1080cf019c9e48d4f267a019e0688be50e8203a43f1887f00ce2f5c956862b0f9e022c1698b5501f24a02068c08b05b200a2045c08b01da) (ReplayFast.packedGroup 6 0x62c82d820c8077001432b8c8d0c86195401a80810156217c1b7818b069a061c01e805d015200ec09880c08077192c321803a807b01543258643011e00ee37681f4805b00f401f803a800b015412d821d0362195c646864b0c86195401a808100aa02bc1068387005a1b9c37681e5049209840028e650155001600282da805b02bc106821d0cae32343258035010201540168713244a1af40318005035200bc16d41a984660b6a031d23f015e1954321838701020824055802f00c500b602a923f054e192c32186550556195c01a86f90e9a02ac0ec802d2cd6449c017854b248a0b6a016c0ab04ce0d2c0d486fd005a092c0d38143036d07661198cd5250606fc01685f303b1087632b82a70c86195401a808122021afc7098899026a076c10e8241269e0d5c1db80aa84cf49dc0554209841252fa130c0b51712096c2598232813f545caec407d813e00dc00b4021804213a2006c00d00f9097600686ce84ab0034ad440878042021a02fc02100bd034601080d082570034095424f801a24ba0bcc00d02f1090601082c480830084020422b804208aa0c2c00d0309051e0068146838b00840e2423f80421cba11bc00d079d08b60068280844700341a14221801a10d203dc02100f5028600680a0837b00840de421d8042117210dc0210d95083e00682dc82a700840a941fd801a07f2036c00d00d908360068348841300847684205801a30a2101c00d2d6107fe01088a683f700347d141ef801a52820f6c00d266507ae010832e83cb008417341e380423dda0f0c0211c81075e00691da83a7003449941cd801a35520e4c00d1831070e0108986837f0034aa041bb801a2c7a0dbc00d253d06d60068cd2836300349a041a7801a53f20d2c00d142906460068dce831700843cd4189801a316a0c3c021122d033e00680ce82fb00344cc416b801a26820b4c00d137d056e00689a682a300344d6414d801a40e20a0c00d132504de010850c826700344de4129801a2732090c00d1381047e00689c6822700344d74111801a265a087c00d1349042e00689b0821300344e840fb801a27d207cc00d136903d6006898e81e300344e540ed801a267a075c00d13350396006899081c700344d140cd801a26ea065c00d13910326006899c815700341ed4013802602a204cce0d0901023604c804304a9021602b8081810a101c2bd8059026e020443b813301050206203808100b24cb42bd80de810b101c01089832269020647293e328e22394010808c80e723942e94065943606ea030c3d7008e2394367405791ca098a027c2d30051012e0639252808b008404280ed220100e616b8039032a01141b586a70726579201cc04b02260dac7e68528805f0a7c43587f0804f0cc475940259bba16ba00dc441035d004e0a18000801b004c006864b003601cc13f4015814a098a006c00d00ae0154009802107aa093a006c025055e0adc09480130042006c027809900e60c0c0328111126e005412d86fb095e5204006836f112210ea012c01301f6047c013401b802a096c0128569002a004c04c807304c6042c0848111019a08a40178473044a02dc00d80c8805f367414f82ae804f574c009402581320ec4009804f002a4f94a1680130c86257a009c04f07aa026403983d7002600940178303017e042400a825b079a248c839875500720ec4119823905560a9c95582c9004e0bc40ef82650352251c32c84bb0102208408783c680730f541eb802f12461d541e683030196033400a825b0222042c2b4857506c201849558d9d007101861ea83d7005e248c3aa83cd0606032c066801504b6044408585690aea0d84955921f024200e6085822900420ab415780f1007100be017854f002a02aa017c07300c228d401780250026013c04c80e52c2a2ac40718eef2cc62b541b787b512ed0396030802500260394075966301e70154a4f40eba692127455f40e580e64f32071c2e9157d02ae0308073004a02acb0a949f1526598c2e693cd125502ae039806100264f349d040618026127c180912b00ba004ca0482c9060244c4422886d005e00943a185b107de06cc31587090d0617c2017c01300c201cc0178a3507324ee442187850f9e21fc0598aa2805f004c030807314465022012c3d7002e0264039802106060444066801504b6009411c822f0a8200bc13e82a1243e069405b94b100f500be1eb8017002601cc5c6802f274a248c527402f87ae005c5c6801307aa01cc9519419124600ba012c3d7002e004c16482d5015600945c693a52832038a012c3d7002e02644a782a7055600d400a825b0026013c1ea80f504fa566c04e966b197e12dc0a0805d1d8a092c0128fe110e6403c1cb900281c70f5401740ab80e60f5ca048a8080270f540098aeb002605341ea83d70602039405582ef01c502ae079801307aa03949ef87e110ea1f9c3c88301029a013c0558cc905e23c847998adf056237f415382a500aa36d40df841901d502ae07980e507aa004c0a694db15564a7411d919101562ae2079c01307aa03949ef87df0faa05341eb950f00aa527c555920b0476097405f821b1571039600983d500e62a72035c5b10001004e0a689230026009c1ea807303d600a2013c099129e00d401083030466009c49b8219009e51aa013c099129e0c0c06681110212015412d804f054e)))) (q (q (ReplayFast.packedGroup 6 0x3643a28395041a0e8c0c040fd816a0652070d35f2b7241ba008c0551bee1d3437c86fb01c2016c8908011291e075c09d40118e9a448402a8df70df2070437d80e100b6040c12f8d0d244a0044af2889d01f9040e3a680550df21aec6fb80e12a6503f600980fc81c30154070805b0e9a1be4089818922460294081411384be1d3437c80e104c6091c0c481d70207457415640e180aa1bec00282628153192c12086430bba15aa04bc0a9012e0002068c00502a9025e0a1805d0be6228404b8b8302b5033602a860280cf06240ab405f818e5b247b080d301aa41a43ad402b862a1f8c3c28102804300acb3a400381de000c0108023157d0086001802100ce005c06688f911fa1d0c00d84d1225658540af805f01a24a4c54940218006071c1e480e1019a2b745658aa3157e03640b180170e8a033400d80c723b2073cb0a819b24d2510c010406781de2baa001c0030036019c1d28ab880cf006c00b80550d91000e00b83c900062acc6f9811280071d44001850109e618fc11f4003838e1b3415c806709721d440f881930042000c35492dd02560db40ed906a8043078410d40038ce61c940f881650036005c2e586cd0572019c25c84850ea213c40e280030272564c1ac8021071207fa0e2c1c52c29000e00b8737039216c40548a9706fe000c0cd8125154907268e88016838f07c433a81f280cf02e47e64037806e019a00bc037002d05e601b8178830b00dc0c24147806e051a0e1c0370bfd06fe01b83be837b00dc11641bb806e0c7a050c037014106de01b893a826300dc09841af806e0bba0d4c037041d01b601b806c834f00dc63341a5806e06ba0ccc037149d064601b81cc831f00dcadf418b806e06ea0b5c037036d054e01b81a6824700dc0d24107806e2e32080c037032103fe01b816a81bf00dc52040cf806e2cda065c0370195030e01b8b06815b00dc59840ab806e2bea053c0371231026601b8914812f00dc5dc4081806e2ce203ec037010202ac1dd807d0de2003412d80b50b4206f41b740818de212b404b407d806e0ef4a8184ad015501862979178805700ac02a8f66805700ac030807d01020e7c7ab8f69014e0d6c18e8f5f1ea6183c05680991d1d02b61b48d9e813307dc29a851126b221bc42d879e810308dc6fa402b846e37d403095e70056445c03e8511073e0d6c7478d9f03163d5c7a981f722be16a405383190a6a4f9c3cf884d1ebe030c1f2407d86ce3d92030c23700c237d203bcf671ed21b4c79d406fa706048a030c3a71ec5011e08380a4806701840238e010066012607782da8067195c01b805b00aa1bec25787b900c2011c02482670065018602a825c80b70154b5f4059806e02aa02bc0d7020100f602a818e806f055401b80ff040100de01b805900ad00de02d803d286a03fc03080df006e018607f804900c201342ec8c73019d018601e836702a6095405681c9046a0c9c07f88e50bce007411093830132413c49683cb00dd00f607f807d007a012499295e500ed00f6040803d07a612ea01ec061014a01f407f88e511223c8c7978e4d1e56107c01e406180c2065203ec0ff009a066407f804d0bb231cc06783d301020d7c02488e5097601f202bc057006d063e023825c81ff02e402b80fe8317367c747886f1ea5015e11b805681ff03fc02b41879bae222c7384177a3de1d94673415b8e8a0dfa048c5e30121054e472953682771b942b740038e76000a098c527099504ae278822a820309d4080410da182071c6084077a7060072039cb890219013602681bf00ee0a1c0394125a88649a409b404d809a06fa05fc01b0039013602c804c810b0154006404d80ee0a1c092836d026202fc0df8085009a07ec09d83d3032a088c095813927a104ee0df808503f604c4026801b003a080c0f69485046e063a098c057037d049603981be810706c413140778106013403b8a8d02b6006c00e8a892811020e04281be80ef0f4c0df404d95260a1c066401b80b606fc092804d00b601dc02a949f0612020c33e825b1b62006c124803503c63ab46228fd480370ad493193290035013603b8055293e0494041805b2c2a1d243258879241e1ee4a268dd10d720ad4a89813104b201348ae4125810601dc02a805b02ce0492098c7b50a7e1de445281eb0f8d049612e85fe81070d9c03b82d706b6016c02a8879014219f400b808300aa480c9d7805d0b62402cad2902c80ef061c098863f0c9e025432880772ba6054c315805b0f6a062c49281250e661d4411d813a82a7054c041807706de0c9c0bb418ba77a1aa49cc8249038505de02a8077277a061c0bb87510eba086a0bbc1530262194402d81af00ee574c05081cd010618ac01480170e6e18340bb84251539061e03b90ea82a704c403b93bd21d6054c3a881dd273209240f1415399c6016c03b90eb277a04c4315828323a6419c11d824902a61ed401c8c790e66194409dd615014206141af918e807300e41b741318d4e01de03b80c182ce02be02a825d02a901de03b826f056d01de15b85270c7e0254273892480c70a3407c404d93b606ba01fd359245a04ea01ec3a1015100ee13b8946800b015405a803d0076001432b81b1191a192c01a804d035100f601d81b10e9a195c646864b0c8619540028035224601dc3738a1103ea072a01dc6430caa00ec04080ab06c6) (q (ReplayFast.packedGroup 6 0x540788b3b1be62c62009c0131665011e0388b348073011c00a40198032468a012c08d0afa04f400a8039051a02342be867d025a01a40408099092e045401285b1009e000204cc08101de01a401c8015148a04bc84c408181de01a404c808d0afa0b64135850307ce43ac15482f480d3005401c80ef011a02040348b35013737cc58a4081807203bc00a8047011a0b540a580ef00aa005457f83011fae16c457a404f802a426424b828d05962404481804f0b6202ec34880250a26171c2e480c6809f005431690988073013c07781290072047c180801507de0482027c08d0afa045201cc08d0ea215f416a90eb02dd005601c8081001a02b402a808d051e032400a4039809e00e406f80ab0602023416a8a3b019d013e01c80df029602aa01cc0ab011a026c01c80cf059a013c04640398afa0b6401c934f04610266052809900da0bec1748b1a8133029405480cb0132029c90b40a9a712029435a830103660482038c0a900e102960b480c3017a029458540bd817a2c240068b050193010c04b40bd817a03bc58540c78c5e49d205ec0c302d202966f98b0080e3029459d401581de004e04b817100e2033c48e8921020202f40968b1909321d0c063817f002a004a05ec0bd012f0e5404b81012455025e038809701be28dc84c4097898e0b4484c80968087010c06440cd859a00a2021c0a90c56195c09680430d82210c43f88c70155010e0548657025a01c424c91df0086032602a8b89011a0b4c022c2b703ae0552021c08d01360234054945f011a0b4c154804318d6011409a82bb045e0864120404385f605340218af2815301c4052808121320b3457f407181e2029409480cb0e7a01540468263171204cc33282cd015204b436080711086153c4089157009502a6046865703ae0adc16983a90095010e02a8665059a32f40219348814b029409080a501963874421884b0fd2029439c80c901524862064c0f1011a0b4c0258811026502f6a2e808c8153040424f86cd0376210c43f818b0752054c0548665011a1a1c2a79156815318ac9ca8178814b0e9414680cf012f015404680b504c606c405583a901be0b4c0a34047808e2912048d14d07922c32046c091151a01540068a93002e01340464091809a024400e8097150a4d2204bc023150d024602683a501de2a4a046c6c9150d010602a824f056e010402a825b0c260ada045c28d002d01fe122810680fb06a47b34075a8aa016202dc7370b62129c02d4071a6ea1b02035c0f7031a05cc08c872080c31efc9fb405b835a21c444991ac8097012c038805b00b201ac07f80ed09aa20fc3ea8061019249cc0a0919105f6087a038c0ff00b603b403580f502a6112a025c04b00e2038a025c04b01de043a038c05b00d603fc07684d510961fa402a80710282527c07a887b01c901c602d8059000201ac07f80ed09aa20fc41990910e86018406486b7238e0dc403e816104ae17a407a8091001501ae03080c90916124c076800d021d018607f8071021e018407a830100d6475a038c00d01da03340be80ef00c2054c0da833280c30004030810f1992050400680ed093a03fc26a8841217a0154aee406180020184076805500e201e46648075028101f633280e480e3000403080ed00e212ac03e8cc9028101f602a807585fe05f407f84a111261e4439b85b1094e2cbc11d91fb243501c6075800101fe01840768737079204442e5807102fa01d40a086b505fe128444681610cde039203ac2451da501c607f806101da00042d883c90222172c18091d1032201c4071953f03aa0b540a440718602000425380ff0e6e198c66481410d6a05b49004061999207a40a0405b801a043c025c0ff000216c402580551fad012e02a82fd028203fc00086c901e6054a023cdf30001006606c85cb0e8a0a343f387df0fca1ddc40c886d229a0ee42fb80710a6a16b42d392750ab61abc42b816120ba199c1a3400789aa00648ef9349107e211484882fb059a430c43680068087121418540078e86173427e91b50aa61a0412b85830b6e218c82c904d0086090c00380db032e0472021c27304e2037410940198aa2172498a4015821a034c06a9069027e1d6a009c0c7011500462e58ab2801b0044006805b008e0552008c00d0022136c3a68013002a1b9c030801907ce026c1f490bb015211ca00cc00d002a004426d82a900b6336c05284ad00c21b9c03e864b00260154242874d07920064021808d04a2079c04b40198dce01f41f4822f048209a49a7803106dd004e00680110026015426d804b002a1b9c0b2814f026201d424a8019010e42ec05e4075829e076c0fe8262802b01543a680148097015400680110e9a018400ac07f0c4a1bd2009c00d00aa016c00a400d801a034402a874d056a1bd40aa818922b9003615b80110de2003400886f101fa012c070805b00221bc403e80130dce079c0d880310225012e1e480e1002212b402d9063002600a403e864b0de21bfc03a81450286192c0da8075088e0ab4231835d2042356c120942904d21e7c1ca815320ba012c3b990c3102605da070c0111c9a01f432586f101c2040c99681868207192c726801101c20f2402d80310c861b9c03e86f1095a34f46e981890b6a03f40814113816a02f63a683e90179040e156818903320a8c03a8891036a1bfca4f91112042) (ReplayFast.packedGroup 6 0x1c00c800b007e585401e944c802701fc009401584ca0052003c265000d00ee132809c804f00ec00940018002009a020c265096500fe34f8012807b2e3c0094039a506004a019d49f002500be132816a805b00049d7402b80023a22012c0011d1d008e0008eb280430004718401f80023a5a00ec0011d7d00661228012802f0004746400f85aa0b5c008400b80023ab2004cecd00030154004800101720044127819480130004004804d293e093c164802502aa096c002823b001d0026000801105ae3d9c28e8171002e0b2400480b9049e098c12d82b5000a08ec0d4954d24721f8c3ef80130f9e527cb0a800b1b61003e05087d70309002e60d8001003a17ac0288053206a06340cf8a9480030154127800100120ab2000c055049e000402a80190016303c3cf9059010a0b5400480b9004200d4119836f18a2103c8108183003e001463f83ed011e3f5c00783c10dbe0ff425c401f80aa079c2ea83bb003d00860058001010a015497a8c5080330154000837c8017000402a80851fe10006000803d0031000604280550172006400580250c56001400081750172021401694290032002c0108025000a0b541698db1004618ac0008c51081e0e5c015800918fe427cacd83788057021405c8d871b0203a41598c5080030b4c16a82c900ba00040db802b021206ac07d400b803202e4042802d28521e9c3fa82d50042009401a802f000a35ac00580b118a2103c63f885f071d00be05c8025006a008400c8085005a50a43d090530f4e1fd43cf87c305aa01540048c511a86068c207800518fe00bc1b783ed1f920ed41d18f7b186600fc08d84e505fa0a62017c02118a2103c01282d5003202e4042802d28521e9c3fa800518fe068c01a836f07da3982012c0090569008e3d387f5074235aa010c009004200d415a4021810a3fbc05c8233010a002415a80551f7a3d1c91a85ef04b600bc03f4019810a070a007cf831e324df480b4009810a002400c8011001e015415282a705ae13340d38043037a577a007c0190022002400780b9032a0aa402a8041293e069c665401980320a9c02a84cd040e1e94433800f00120a94a4f8d612652511403d8c510c420a94153944508820eac01240198012003c05c822f042e006430e852700aa358409b4019856e003c05c822f042a008a004c019002e008402a82a5054e00240de844d265211040e940218032004400780b9032a0aa435380650066022c17d802103f5006600780b90466085c11c82a700aa14c402382a526525114628836f088234a407387a510ce1e9c41d8b8904b64cec70a803b0c42077c02484cf0072136400c4049854a0a9ca22844100ea0092023c29d026e025412996672445010e008817126520a8c2209445022e2a9c98b82fb1c9d0096153805508123fcc7de8fe7067e5452007c00f054e0a94012804d013d0026a8b80b918a25a6c11e8e431e9600240b88010804b003c02a82a7054a010c04f8b8904b615a42ba80252c82276ca22816a808702e4a164039a6520034a228b80806702e4037400f80aa003c0418072801f003c05c81950021003e05c8239045e1504112800f015d009605b8125102d008e02a807280332084629827b1f863f0411384a8802b054c0c5810100da51ec0b54011807209fc00d8025002e011c8d787e70022010c55f4011802a09fc00d8039008e00cc33e802311aa005c1e480110031008e00b8023024d011e1808025007200cc00b8abf279a0562021c0231c75006600b805b11b246bc1e48019156500e613f8055004a006c03e4033804a005c019803902a24e2455f40398066015400a8017004a008c26a883f218600e416880bf225658540fd825b0476091486f80128073005c01184d510961fa402a954d16ba4e94026949f03dd00ce02a8025002e06bc0318f66804b0054077801d05a20124014402183f2061200ac02101de064402a8014804306440108a2f0002008c4489348804301540c8800d002b06fc7b34007800e013402a8f67002e004c0d4801504b608ec1429238802b013402a8f67000e06a400b80130e8a013418987df2186437c11d80d700aa47ec8ec4007809a015400980070042096c11d80148043003407c810b040a0cca00ac00d002e018466e9238800f013402a8013006600840a8800d0d9a007400b8ab9000e015c0dc824c80270234012803900960b4c02780472896009401c80130096010c09189111226047c03480150e8a04b457c82cd2a9a1f9c3c88777162a128c02f819d027e082a027c039004a004c0258043023e026c00a404b807201a40128097147d00e6034803900d6013a01cc04b001a00e2035c06b002a02341698029059a04cc6f98af480d700340348a45011a0b4c0668afe80d301a4035800d025200540128b3b11561f8c43f87cf0f0a0b440598afe80d700940b88097023e005400988ab0fc621fc3e7878505a202cc57c4069804a05c404b8069162a00940b8809700d2047c6f9801480d300543a28069051a01c43bf8df30602124c0d0828911ce1f9c3ef837f0636028c0628777120e01ac0484071802a01a46f98b1300e201e42558069002a1dfc3f1882b0f0a37cc146808105a22c44329815d25a205ec31581048103009458c4071802a01a4012812d1be6521458c406986020094078808d147604ca027c00d004a))) (q (ReplayFast.packedGroup 3 0xc009800900aa096c003800517120adc1568e1b002218fcaa780890d1601040134013801e0012003c005001e0e4c00186a70022553c04995e4800700140038013010e08e40014013800a140c001800785ae00160028055000e00940168198800b0014014400984620042002c0c1001200640aa800500aa096c0128007002a002c01680128033002402a8025010a000401680368013015400c8155000e009419a864504b60b6c11b840f0076008c016800903a2084400e40198032015419a800704b62e2415a86db13b60b6c960803b86de08cc01d802680330cdc057400780aa055411b80b500aa096c8ab836f0f6a) (q (ReplayFast.packedGroup 2 0x96c2ba856904520ad4b2084412bbe00bc019803900162e040068058800b000c01a808500aa001433e801b004200ac00f80770a7500160018035010a00040c7805502aa00140d28024800b11142208cb3266a06f400b80211ece00ac00f8077072e120a001c003000a01540038167001e0e4c0338262800f) (ReplayFast.packedGroup 0 0x18031000201545c48044800301541278003006a0214002800100aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37246 : (runProg 6 (evenMask 217) (s37246,get4 s37246 0) p37246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h14 h20 h32 h44 h78 h82 h86 h88 h90 h91 h94 h96 h100 h102 h104 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7771 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4885,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R (R Z5935 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u104 Z2891 104),Z6974,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R Z1179 u88 88),Z5055,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,(R Z6196 u82 82),Z2345,Z2345⟩,⟨Z3080,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4317 u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5445 u102 102),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u113 Z2534 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z593,Z4712,Z593,Z593⟩,⟨Z1896,Z5692,Z1896,Z1896⟩,⟨Z2700,Z6740,Z2700,Z2700⟩,⟨Z3432,(R (R Z7624 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R (R Z7835 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z966,(R Z4922 u20 20),Z966,Z966⟩,⟨Z2155,Z5998,Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z7023,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,(R (R Z5245 u20 20) u91 91),Z1280,Z1280⟩,⟨Z2365,(R Z6252 u94 94),Z2365,Z2365⟩,⟨(R Z3118 u108 108),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4363,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5486,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6595,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4748,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1941,(R Z5798 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2745 113),(R Z6802 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,(R (R Z7662 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),Z4963,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2186 u108 108),(R Z6046 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R (R Z7084 u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z249 14),(R Z4087 u102 102),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1362 u31 31),(R Z5285 u20 20),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R Z7268 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u14 Z470 14),Z4502,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1786 u36 36),(R (R Z5618 u91 91) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6659,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7520 u88 88) u94 94),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z4804 u102 102),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u104 Z2009 104),Z5818,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u86 Z2797 86),(R (R Z6858 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3547,(R Z7695 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5025 u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨(R u63 Z3023 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4227 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1453,(R Z5304 u20 20),Z1453,Z1453⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3202,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z525 15),(R Z4620 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5648 u91 91),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2679 100),(R (R Z6686 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R Z7553 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),Z4845,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2086,Z5848,Z2086,Z2086⟩,⟨(R u127 Z2850 127),(R Z6909 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,Z7737,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R (R Z7788 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4890,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2133,(R Z5962 u82 82),Z2133,Z2133⟩,⟨(R u104 Z2902 104),(R Z6982 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u100 Z177 100),Z3866,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u32 Z1191 32),(R Z5214 u20 20),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2351,(R Z6204 u82 82),Z2351,Z2351⟩,⟨Z3093,(R (R Z7205 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u104 Z383 104),(R Z4334 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1621 32),Z5452,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2538 113),Z6563,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3238 63),(R (R Z7418 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z603,Z4730,Z603,Z603⟩,⟨Z1917,Z5704,Z1917,Z1917⟩,⟨(R u49 Z2713 49),Z6747,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3451,(R Z7635 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R (R Z7844 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1005,(R Z4929 u20 20),Z1005,Z1005⟩,⟨Z2168,(R (R Z6010 u44 44) u108 108),Z2168,Z2168⟩,⟨Z2961,(R (R Z7030 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R Z4000 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1324 90),(R Z5252 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2369,(R Z6295 u88 88),Z2369,Z2369⟩,⟨(R Z3122 u108 108),(R (R Z7238 u82 82) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4436 u91 91) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨(R u113 Z2570 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4771 u20 20) u91 91),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1945 u40 40),(R Z5803 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2756,(R (R Z6824 u44 44) u108 108),Z2756,Z2756⟩,⟨Z3496,(R (R Z7678 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R Z4983 u91 91),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2212 u44 44),(R (R Z6082 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3003,Z7097,Z3003,Z3003⟩⟩,⟨⟨(R Z270 u22 22),Z4118,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R Z5290 u20 20),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4511,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1791,(R (R Z5623 u91 91) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6666,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),(R Z7527 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4810,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5822,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,Z5029,Z1132,Z1132⟩,⟨Z2319,Z6155,Z2319,Z2319⟩,⟨(R u63 Z3031 63),Z7159,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4236 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1470 u31 31),(R Z5308 u20 20),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2521 49),Z6486,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3211,(R Z7343 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z545 79),Z4640,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5674 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2683 100),Z6695,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3352,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R Z4868 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2105,Z5852,Z2105,Z2105⟩,⟨Z2860,Z6922,Z2860,Z2860⟩,⟨Z3619,Z7755,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R Z7803 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z4896,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2141,(R Z5974 u88 88),Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6997,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3875,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1235,(R Z5220 u20 20),Z1235,Z1235⟩,⟨(R u14 Z2357 14),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3097 u44 44),(R (R Z7211 u82 82) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 Z394 104),Z4353,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z5475 u102 102),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨(R u49 Z2542 49),Z6570,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7434 u94 94),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4738 u91 91),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1922 u102 102),(R Z5789 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,(R Z7640 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R (R Z7848 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4934 u20 20),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2172,Z6015,Z2172,Z2172⟩,⟨Z2977,(R (R Z7039 u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5257 u20 20),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2386,Z6327,Z2386,Z2386⟩,⟨(R u63 Z3126 63),(R Z7249 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4458 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1736 u36 36),Z5503,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2593 u82 82),Z6616,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3263 127),(R Z7511 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u14 Z681 14),(R Z4777 u20 20),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R Z1950 u40 40),(R Z5810 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2767,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2767,Z2767⟩,⟨Z3505,Z7682,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,(R Z4993 u102 102),Z1063,Z1063⟩,⟨Z2231,Z6110,Z2231,Z2231⟩,⟨(R u90 Z3007 90),(R Z7124 u94 94),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z300,(R Z4206 u20 20),Z300,Z300⟩,⟨(R u32 Z1413 32),(R Z5295 u20 20),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6414,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3194,(R Z7287 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z500,(R Z4604 u102 102),Z500,Z500⟩,⟨(R u100 Z1799 100),(R Z5630 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,(R (R Z6675 u44 44) u108 108),Z2652,Z2652⟩,⟨(R u127 Z3296 127),(R Z7533 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4829 u91 91) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2066 104),Z5832,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2826 63),(R Z6887 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R Z7719 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3831,Z146,Z146⟩,⟨(R Z1151 u31 31),Z5038,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2329,(R Z6174 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3045 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4243 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1494 u94 94),(R Z5312 u20 20),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,(R (R Z7357 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z565,Z4661,Z565,Z565⟩,⟨Z1871,(R Z5678 u102 102),Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z6710,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3380,(R (R Z7573 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z791 79),(R Z4872 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2110,Z5865,Z2110,Z2110⟩,⟨(R Z2880 u40 40),(R Z6949 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3635,(R (R Z7761 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7811 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z953,Z4900,Z953,Z953⟩,⟨Z2145,Z5990,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3881,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1260 u26 26),(R (R Z5240 u20 20) u91 91),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u14 Z2361 14),(R Z6222 u82 82),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3108,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z408 1),Z4359,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4744,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1931,(R Z5793 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R Z6794 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3463,(R (R Z7647 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4957 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2182,Z6026,Z2182,Z2182⟩,⟨(R Z2991 u26 26),Z7058,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z5281 u20 20) u102 102),Z1343,Z1343⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6350 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3151 127),(R Z7255 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4477 u102 102),Z459,Z459⟩,⟨(R Z1763 u102 102),Z5507,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R (R Z7516 u88 88) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u14 Z691 14),(R Z4782 u20 20),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R Z2002 u40 40),(R Z5814 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u86 Z2783 86),(R (R Z6843 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3524,(R Z7689 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5021 u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2238 u108 108),(R Z6126 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3011 90),Z7133,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4219 u20 20) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1440,(R Z5299 u20 20),Z1440,Z1440⟩,⟨(R u104 Z2494 104),(R (R Z6432 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3198,(R Z7292 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4612 u102 102),Z512,Z512⟩,⟨Z1817,(R Z5637 u91 91),Z1817,Z1817⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6680 u44 44) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3318,(R Z7542 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R Z4835 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2076 104),Z5843,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2841 127),Z6899,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3849,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1168,Z5049,Z1168,Z1168⟩,⟨Z2339,(R Z6182 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3061 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z356,(R Z4249 u20 20),Z356,Z356⟩,⟨Z1499,(R Z5439 u91 91),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6538,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3227 u94 94),Z7387,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z586 u16 16),Z4700,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1880,Z5685,Z1880,Z1880⟩,⟨Z2691,Z6721,Z2691,Z2691⟩,⟨Z3399,(R (R Z7600 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4877,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2116,Z5870,Z2116,Z2116⟩,⟨(R Z2884 u40 40),(R Z6958 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3642,Z7765,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7772,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4886,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,Z5954,Z2128,Z2128⟩,⟨Z2896,(R (R Z6977 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u100 Z174 100),Z3862,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),Z5056,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,(R Z6198 u82 82),Z2347,Z2347⟩,⟨Z3082,(R Z7201 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4319 u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5447,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),(R Z7401 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z594,Z4716,Z594,Z594⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u49 Z2705 49),Z6742,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,(R (R Z7625 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R (R Z7836 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R (R Z4924 u20 20) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2156,Z6006,Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3984 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1287 u91 91),(R (R Z5246 u20 20) u91 91),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u14 Z2366 14),(R (R Z6274 u44 44) u108 108),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3119,(R Z7234 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z426 1),Z4364,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5487,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6598,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3256 127),(R Z7502 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4749,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1942,(R Z5799 u102 102),Z1942,Z1942⟩,⟨Z2750,(R (R Z6813 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),Z4964,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2187,(R Z6059 u94 94),Z2187,Z2187⟩,⟨(R u90 Z2998 90),(R Z7085 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z251,Z4112,Z251,Z251⟩,⟨(R Z1363 u31 31),(R Z5287 u20 20),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R Z7269 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4504,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1787 u36 36),(R (R Z5620 u91 91) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6660,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3272 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4806,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u104 Z2010 104),Z5819,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2800 u102 102),(R (R Z6869 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,(R Z7696 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z5026 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2301,(R (R Z6150 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u63 Z3024 63),Z7148,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4228 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1454,(R Z5305 u20 20),Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R Z7321 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),Z4624,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5650 u91 91),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2680,(R (R Z6687 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3325,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),Z4846,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z5849,Z2096,Z2096⟩,⟨(R u127 Z2852 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R (R Z7743 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R (R Z7789 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4891,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2134,(R Z5963 u82 82),Z2134,Z2134⟩,⟨(R Z2907 u88 88),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,⟨Z1192,(R Z5215 u20 20),Z1192,Z1192⟩,⟨(R u14 Z2352 14),(R Z6210 u82 82),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R Z3094 u44 44),(R (R Z7206 u82 82) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4336 u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1624 32),Z5453,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2539 113),Z6564,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3239 63),(R Z7423 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z605,Z4732,Z605,Z605⟩,⟨(R Z1918 u102 102),Z5705,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3452,(R Z7637 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7845 u44 44) u108 108),Z35⟩,⟨Z1006,(R Z4930 u20 20),Z1006,Z1006⟩,⟨Z2169,(R (R Z6011 u44 44) u108 108),Z2169,Z2169⟩,⟨Z2965,Z7031,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4016 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1330 90),(R Z5254 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2375,Z6310,Z2375,Z2375⟩,⟨(R Z3123 u108 108),(R (R Z7239 u82 82) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4440 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1733 u36 36),Z5493,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2572 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R Z7508 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4772 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1946 u40 40),(R Z5807 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2761,Z6825,Z2761,Z2761⟩,⟨Z3498,(R (R Z7679 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R Z4984 u91 91),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2214 u44 44),(R (R Z6083 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3004 90),(R (R Z7102 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4194 u20 20),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u32 Z1400 32),(R Z5291 u20 20),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z489,(R Z4592 u102 102),Z489,Z489⟩,⟨(R u100 Z1796 100),(R (R Z5624 u91 91) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),(R Z7528 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4811,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5824,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R Z7708 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z5032,Z1133,Z1133⟩,⟨Z2326,Z6158,Z2326,Z2326⟩,⟨(R u63 Z3035 63),Z7162,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4240 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1471 u31 31),(R Z5309 u20 20),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2522 49),(R Z6494 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3214,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1860 100),(R Z5675 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2684,Z6700,Z2684,Z2684⟩,⟨Z3357,(R Z7561 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4869 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,Z5853,Z2107,Z2107⟩,⟨Z2863,(R (R Z6927 u44 44) u108 108),Z2863,Z2863⟩,⟨Z3620,Z7758,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7808 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z4897,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2142,(R Z5975 u88 88),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6998,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3878,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1256 u26 26),(R Z5221 u20 20),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u14 Z2358 14),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3099,(R (R Z7212 u82 82) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u104 Z397 104),Z4355,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z5476 u102 102),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6578,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4739,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1923,(R Z5790 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z6760 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,(R Z7641 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7849,(R u1 Z39 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4935 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2179,Z6018,Z2179,Z2179⟩,⟨(R Z2987 u26 26),(R Z7043 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5277 u20 20) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2395 u102 102),(R (R Z6330 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3127 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4460 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1737,Z5504,Z1737,Z1737⟩,⟨Z2594,Z6622,Z2594,Z2594⟩,⟨Z3264,(R (R Z7512 u88 88) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u14 Z688 14),(R Z4779 u20 20),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1977,(R Z5811 u102 102),Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z6835 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1064,Z4996,Z1064,Z1064⟩,⟨Z2235,(R Z6114 u88 88),Z2235,Z2235⟩,⟨Z3008,Z7129,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z302 15),(R Z4208 u20 20),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1434 90),(R Z5296 u20 20),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2477 u16 16) u44 44),Z6426,(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨Z3195,(R Z7288 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z501 90),(R Z4606 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u100 Z1800 100),(R Z5634 u91 91),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,(R (R Z6676 u44 44) u108 108),Z2658,Z2658⟩,⟨(R u127 Z3298 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4831 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5833,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1153 u31 31),Z5039,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2330,(R (R Z6178 u82 82) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3049 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R Z4244 u20 20),Z349,Z349⟩,⟨(R Z1495 u94 94),(R Z5431 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z7361,Z3224,Z3224⟩⟩,⟨⟨Z567,Z4668,Z567,Z567⟩,⟨Z1873,(R Z5679 u102 102),Z1873,Z1873⟩,⟨Z2688,Z6713,Z2688,Z2688⟩,⟨Z3392,Z7591,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),(R Z4873 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨Z2881,(R Z6951 u88 88),Z2881,Z2881⟩,⟨Z3637,(R (R Z7762 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7812,(R u65 Z25 65)⟩,⟨Z962,Z4901,Z962,Z962⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z7012,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3882,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u90 Z1267 90),(R (R Z5241 u20 20) u91 91),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2362,(R Z6226 u82 82),Z2362,Z2362⟩,⟨Z3110,(R (R Z7227 u82 82) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),Z4360,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6586,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨Z1932,(R Z5795 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2739 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3464,Z7648,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R Z2183 u108 108),Z6028,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,Z7062,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z239 65),(R Z4072 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,(R (R Z5282 u20 20) u102 102),Z1345,Z1345⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R Z6358 u88 88) u94 94),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3152 127),(R Z7256 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4478 u102 102),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R Z4783 u20 20),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨(R u104 Z2004 104),(R Z5815 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u86 Z2788 86),Z6844,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3525,(R Z7691 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5022 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2240 u108 108),Z6134,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,Z7135,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4220 u20 20) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5300 u20 20),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u104 Z2495 104),Z6438,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3199,(R Z7308 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),(R Z4613 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5639 u91 91),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6682 u44 44) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3319,(R Z7544 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5844,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,(R Z7727 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3854,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1171,Z5051,Z1171,Z1171⟩,⟨Z2342,(R Z6184 u82 82),Z2342,Z2342⟩,⟨(R Z3068 u91 91),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨Z359,(R Z4250 u20 20),Z359,Z359⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5440 u91 91),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u113 Z2531 113),Z6540,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3228 u94 94),(R (R Z7388 u44 44) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4704,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1892,Z5689,Z1892,Z1892⟩,⟨(R u100 Z2692 100),(R (R Z6726 u44 44) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3417,(R (R Z7607 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2119,Z5871,Z2119,Z2119⟩,⟨(R Z2885 u40 40),(R Z6960 u94 94),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3644,Z7766,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R Z7782 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4887,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2130,Z5958,Z2130,Z2130⟩,⟨(R u104 Z2897 104),Z6978,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1181,(R (R Z5209 u20 20) u91 91),Z1181,Z1181⟩,⟨Z2348,(R Z6202 u82 82),Z2348,Z2348⟩,⟨Z3086,(R (R Z7203 u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4322,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5450,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6558,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z599,Z4720,Z599,Z599⟩,⟨Z1911,Z5702,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R (R Z7626 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7839,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R Z4925 u20 20),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2162 u44 44),Z6007,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3990,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1317 90),(R (R Z5249 u20 20) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u14 Z2367 14),(R (R Z6276 u44 44) u108 108),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3120 u108 108),(R Z7236 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4366,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5490,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),Z6607,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),(R Z7503 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4750,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1943,(R Z5800 u102 102),Z1943,Z1943⟩,⟨Z2753,Z6819,Z2753,Z2753⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),Z4965,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2188 u108 108),Z6064,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3001 90),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u14 Z258 14),Z4114,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1364 u31 31),(R Z5288 u20 20),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R Z7270 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4508,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1788 u36 36),(R (R Z5621 u91 91) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6662,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7523 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2013 104),Z5820,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,Z6873,Z2806,Z2806⟩,⟨Z3557,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5027 u102 102),Z1129,Z1129⟩,⟨Z2312,(R (R Z6151 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u63 Z3025 63),Z7150,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4232 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R Z5306 u20 20),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7338 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4634,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1854 100),(R Z5672 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),(R (R Z6688 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3326,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),Z4847,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2099,Z5850,Z2099,Z2099⟩,⟨Z2855,(R Z6913 u82 82),Z2855,Z2855⟩,⟨Z3617,Z7745,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R (R Z7790 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4892,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2135,(R Z5964 u82 82),Z2135,Z2135⟩,⟨Z2912,Z6993,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z180 100),Z3873,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u32 Z1202 32),(R Z5218 u20 20),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u14 Z2355 14),(R Z6212 u82 82),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3095 u44 44),(R (R Z7207 u82 82) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z390,Z4342,Z390,Z390⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z5473 u102 102),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u113 Z2540 113),Z6566,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3241 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z608,(R Z4734 u20 20),Z608,Z608⟩,⟨(R Z1919 u102 102),Z5706,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2718 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3454,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R (R Z7846 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1016,(R Z4932 u20 20),Z1016,Z1016⟩,⟨Z2170,(R (R Z6012 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2968,Z7032,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5255 u20 20),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2377,Z6312,Z2377,Z2377⟩,⟨Z3124,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R Z4448 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1734 u36 36),Z5496,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2573 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),(R Z7509 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4775 u20 20) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1947 u40 40),(R Z5808 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2764,Z6827,Z2764,Z2764⟩,⟨Z3500,(R (R Z7680 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),(R Z4987 u91 91),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2229,(R (R Z6084 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3005,(R (R Z7113 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u86 Z285 86),(R Z4196 u20 20),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u32 Z1401 32),(R Z5293 u20 20),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z495 90),(R Z4596 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u100 Z1797 100),(R Z5625 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,Z6672,Z2645,Z2645⟩,⟨(R u127 Z3293 127),(R Z7529 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4812,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5827,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6877 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7710 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1141,Z5034,Z1141,Z1141⟩,⟨Z2327,Z6162,Z2327,Z2327⟩,⟨(R u63 Z3036 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4241 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,(R Z5310 u20 20),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z6498 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,(R Z7349 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4646,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5676 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2685 100),Z6703,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3359,(R Z7562 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4870 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,Z5863,Z2108,Z2108⟩,⟨Z2866,(R Z6947 u88 88),Z2866,Z2866⟩,⟨Z3632,(R (R Z7759 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7809 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z949,Z4898,Z949,Z949⟩,⟨Z2143,(R Z5976 u88 88),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6999,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R Z1257 u26 26),(R (R Z5235 u20 20) u91 91),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2359,(R Z6218 u82 82),Z2359,Z2359⟩,⟨Z3101,(R (R Z7213 u82 82) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z400 u88 88),Z4357,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z5477 u102 102),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u49 Z2544 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4742 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1929,(R Z5791 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2732 113),(R Z6763 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,(R Z7642 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1020 u82 82),(R Z4936 u20 20),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2180,Z6019,Z2180,Z2180⟩,⟨(R Z2989 u26 26),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5278 u20 20) u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6331 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3128 63),(R Z7253 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4464 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1752 100),Z5505,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2597 49),Z6623,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),(R (R Z7513 u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4780 u20 20),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1990,(R Z5812 u102 102),Z1990,Z1990⟩,⟨(R Z2776 u22 22),Z6840,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3521,Z7687,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5000,Z1075,Z1075⟩,⟨(R Z2236 u108 108),(R Z6115 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3009 90),Z7131,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4217 u20 20) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1435 90),(R Z5297 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2478 u16 16) u40 40),(R (R Z6430 u44 44) u108 108),(R (R Z2478 u16 16) u40 40),(R (R Z2478 u16 16) u40 40)⟩,⟨Z3196,(R Z7290 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z505 90),(R Z4608 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u100 Z1801 100),(R Z5635 u91 91),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2668 u36 36),(R (R Z6678 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R Z3316 u96 96),(R Z7535 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4832 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5834,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2837 127),Z6893,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3847,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u31 31),Z5040,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2331,(R (R Z6179 u82 82) u88 88),Z2331,Z2331⟩,⟨(R u127 Z3050 127),Z7168,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R Z4246 u20 20),Z353,Z353⟩,⟨(R Z1496 u94 94),(R (R Z5434 u91 91) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6518 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),Z7366,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z573,Z4684,Z573,Z573⟩,⟨Z1874,Z5681,Z1874,Z1874⟩,⟨(R u100 Z2689 100),(R Z6714 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3395,(R (R Z7592 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4874 u102 102),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2113,Z5868,Z2113,Z2113⟩,⟨(R Z2882 u40 40),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3639,Z7763,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3699,(R (R Z7833 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),Z4902,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2153,Z5994,Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z7014,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,⟨(R u90 Z1268 90),(R (R Z5243 u20 20) u91 91),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u14 Z2363 14),(R Z6230 u82 82),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3112,(R Z7228 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z415 1),Z4361,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5481,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6591,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3253 127),(R Z7491 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4746,(R u15 (R u14 Z619 14) 15),(R u15 (R u14 Z619 14) 15)⟩,⟨Z1933,(R Z5796 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,Z7650,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),Z4959,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2184 u108 108),(R Z6034 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,(R (R Z7063 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z244,(R Z4085 u102 102),Z244,Z244⟩,⟨Z1355,(R (R Z5283 u20 20) u102 102),Z1355,Z1355⟩,⟨Z2401,(R Z6362 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z463,Z4498,Z463,Z463⟩,⟨Z1783,(R (R Z5589 u91 91) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3269 63),(R (R Z7518 u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4800 u91 91),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u104 Z2006 104),(R Z5816 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u86 Z2792 86),Z6847,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3536,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5023 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),(R Z4224 u20 20),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1447,(R Z5302 u20 20),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6442,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3200,(R (R Z7309 u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R Z4615 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1847 100),(R Z5640 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6683 u44 44) u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3320,(R Z7545 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R Z4840 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R (R Z6906 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R Z7728 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3858,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1176 u88 88),Z5052,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,(R (R Z6190 u82 82) u94 94),Z2343,Z2343⟩,⟨Z3071,(R (R Z7188 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z365,(R Z4251 u20 20),Z365,Z365⟩,⟨(R u32 Z1504 32),(R Z5441 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2532 113),Z6548,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3229 u94 94),(R (R Z7389 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4706,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1893,Z5690,Z1893,Z1893⟩,⟨(R u100 Z2693 100),(R Z6731 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3418,(R (R Z7618 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,Z5872,Z2121,Z2121⟩,⟨Z2886,Z6961,Z2886,Z2886⟩,⟨Z3645,Z7767,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R (R Z7787 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4888,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2131,Z5959,Z2131,Z2131⟩,⟨(R u104 Z2899 104),Z6980,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u100 Z176 100),Z3864,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u32 Z1190 32),(R (R Z5213 u20 20) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2350,(R Z6203 u82 82),Z2350,Z2350⟩,⟨(R Z3092 u44 44),(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z380,(R Z4333 u102 102),Z380,Z380⟩,⟨(R u32 Z1617 32),Z5451,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2537 113),Z6562,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),(R Z7412 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,Z4724,Z602,Z602⟩,⟨Z1912,Z5703,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6744,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3437,(R Z7633 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7843 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1004,(R (R Z4928 u20 20) u102 102),Z1004,Z1004⟩,⟨Z2167,Z6008,Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3992,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1318 90),(R Z5251 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u14 Z2368 14),(R Z6294 u88 88),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3121 u108 108),(R Z7237 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4434 u91 91) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R u113 Z2569 113),Z6608,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),(R Z7506 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4769 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1944,(R Z5801 u102 102),Z1944,Z1944⟩,⟨Z2755,Z6821,Z2755,Z2755⟩,⟨Z3495,(R (R Z7673 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),(R (R Z4982 u91 91) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨Z3002,(R Z7091 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u14 Z262 14),Z4116,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1366 u31 31),(R Z5289 u20 20),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4510,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1789 u36 36),(R (R Z5622 u91 91) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4809,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,Z5821,Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R (R Z6874 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3559,(R Z7701 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5028 u102 102),Z1130,Z1130⟩,⟨Z2318,(R (R Z6152 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3030 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4234 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1465,(R Z5307 u20 20),Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R (R Z6476 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,Z7339,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z543 79),Z4636,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5673 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2682,Z6694,Z2682,Z2682⟩,⟨Z3351,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4848,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2104,Z5851,Z2104,Z2104⟩,⟨Z2859,(R Z6914 u82 82),Z2859,Z2859⟩,⟨Z3618,(R (R Z7754 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7792,(R u65 Z19 65)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨Z2136,Z5970,Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z181,Z3874,Z181,Z181⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5219 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2356,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2356,Z2356⟩,⟨(R Z3096 u44 44),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),Z4350,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5474 u102 102),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2541,Z6568,Z2541,Z2541⟩,⟨(R u63 Z3242 63),Z7430,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z612,Z4736,Z612,Z612⟩,⟨(R Z1920 u102 102),Z5707,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6754 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,(R Z7639 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R (R Z7847 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4933 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z2971,Z7033,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5256 u20 20),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2380,Z6314,Z2380,Z2380⟩,⟨(R u63 Z3125 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4456 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1735 u36 36),Z5500,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2575 113),Z6614,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3262 127),(R Z7510 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4776 u20 20),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1948 u40 40),(R Z5809 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2765,(R Z6829 u94 94),Z2765,Z2765⟩,⟨Z3501,(R (R Z7681 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R u86 Z1059 86),(R Z4988 u91 91),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2230,(R Z6102 u82 82),Z2230,Z2230⟩,⟨(R u90 Z3006 90),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4204 u20 20) u91 91),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1404,(R Z5294 u20 20),Z1404,Z1404⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨Z3182,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z499 90),(R Z4600 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u100 Z1798 100),(R Z5628 u91 91),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,(R (R Z6674 u44 44) u108 108),Z2647,Z2647⟩,⟨(R u127 Z3295 127),(R Z7530 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z4826 u91 91),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R u104 Z2064 104),Z5828,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2824 63),(R Z6884 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3575,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1142,Z5035,Z1142,Z1142⟩,⟨Z2328,Z6163,Z2328,Z2328⟩,⟨(R u63 Z3037 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R Z5311 u20 20),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6510 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,Z7356,Z3217,Z3217⟩⟩,⟨⟨(R Z562 u91 91),Z4656,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5677 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2686,Z6706,Z2686,Z2686⟩,⟨Z3378,(R Z7566 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z789 79),(R Z4871 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2109,Z5864,Z2109,Z2109⟩,⟨Z2872,(R (R Z6948 u88 88) u94 94),Z2872,Z2872⟩,⟨Z3633,(R (R Z7760 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R (R Z7810 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z950,Z4899,Z950,Z950⟩,⟨Z2144,Z5978,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1259 u26 26),(R (R (R Z5238 u20 20) u91 91) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2360,(R Z6220 u82 82),Z2360,Z2360⟩,⟨Z3106,(R (R Z7214 u82 82) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5478 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4743,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1930,(R Z5792 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2733 113),Z6783,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3462,Z7644,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1021 u88 88),(R Z4953 u91 91),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2181,Z6022,Z2181,Z2181⟩,⟨(R Z2990 u26 26),(R Z7049 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4056 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5280 u20 20) u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R (R Z2398 u78 78) u102 102),(R (R Z6332 u44 44) u108 108),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3140 63),(R Z7254 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4466 u91 91),Z455,Z455⟩,⟨(R u100 Z1753 100),Z5506,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2598 49),Z6624,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R (R Z7514 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u14 Z690 14),(R Z4781 u20 20),(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R Z2001 u40 40),(R Z5813 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2778 u22 22),Z6842,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3522,(R Z7688 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1112 86),Z5001,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2237 u108 108),Z6118,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3010 90),(R (R Z7132 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4218 u20 20) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1436 90),(R Z5298 u20 20),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R Z6431 u44 44) u108 108),(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R (R Z2479 u16 16) u40 40) u44 44)⟩,⟨Z3197,(R Z7291 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u78 78),(R Z4610 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1808,(R Z5636 u91 91),Z1808,Z1808⟩,⟨(R Z2669 u20 20),(R (R Z6679 u44 44) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3317,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R Z4833 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5840,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6896 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3848,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1167,Z5047,Z1167,Z1167⟩,⟨Z2338,(R (R Z6180 u82 82) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,(R Z4248 u20 20),Z354,Z354⟩,⟨(R Z1497 u94 94),(R Z5436 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3226 u94 94),(R (R Z7383 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z579,Z4696,Z579,Z579⟩,⟨Z1875,Z5683,Z1875,Z1875⟩,⟨(R u100 Z2690 100),Z6719,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,Z7595,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2115,Z5869,Z2115,Z2115⟩,⟨(R Z2883 u40 40),(R Z6955 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3641,Z7764,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R (R Z7834 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z965 u91 91),Z4903,(R Z965 u91 91),(R Z965 u91 91)⟩,⟨Z2154,Z5995,Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u90 Z1271 90),(R (R Z5244 u20 20) u91 91),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u14 Z2364 14),(R Z6232 u82 82),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3115,(R Z7230 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z420 1),Z4362,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5484,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6594,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4747,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1934,(R Z5797 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2744 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,(R (R Z7655 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),Z4962,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2185 u108 108),(R Z6036 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z2995 90),Z7067,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z247,(R Z4086 u102 102),Z247,Z247⟩,⟨Z1356,(R (R Z5284 u20 20) u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4500,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1785,(R Z5593 u91 91),Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z6658,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3270 63),(R (R Z7519 u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4801,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u104 Z2007 104),Z5817,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u86 Z2794 86),(R (R Z6851 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3542,(R Z7693 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5024 u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨(R u63 Z3019 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4225 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z5303 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z6451 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3201,(R Z7311 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),(R Z4616 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u100 Z1848 100),(R Z5647 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2678,(R (R Z6684 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3322,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),Z4842,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2084,Z5847,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R Z6907 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R (R Z7736 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,⟨(R Z1177 u88 88),Z5054,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,(R Z6194 u82 82),Z2344,Z2344⟩,⟨Z3073,(R (R Z7191 u82 82) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4252 u20 20),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u14 Z1510 14),(R Z5442 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2533 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4710,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨Z2695,Z6738,Z2695,Z2695⟩,⟨Z3420,(R (R Z7623 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4884,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,Z5919,Z2122,Z2122⟩,⟨(R u104 Z2888 104),Z6972,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3647,Z7768,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37246 ok37246)
