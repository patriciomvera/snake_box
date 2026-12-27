import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 666609713886167052) (lf 57349)) (node (lf 778263) (lf 14228414548) (lf 9003001997752602951730) (lf 778263)) (node (lf 1153027620231119008) (lf 981870486713958428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 9298140903429819285568) (lf 7852630117) (lf 7852630117))) (node (node (lf 79174032212100) (lf 3162451) (lf 108861583835156) (lf 79174032212100)) (node (lf 101716168335497) (lf 9297861653864642740240) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625501773) (lf 864783492532666408) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194343) (lf 9298122900026426048596) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 114360618450986) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 7822347307946563190800) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 95665565302830) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 12819333180) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 1135014318951071772) (lf 13959528528) (lf 31337759301653)) (node (lf 105565532897448) (lf 864793387331960856) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126020867820241098) (lf 131953610063926) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056383) (lf 990907373118521426) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3391797) (lf 108861046964236) (lf 1204363)) (node (lf 4362346525) (lf 116553870311459) (lf 8117504242315940200504) (lf 4362346525)) (node (lf 125908377182341) (lf 7822284264148849655836) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 138552290541646) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3178845) (lf 81371108605972) (lf 11476885643)) (node (lf 11745452171) (lf 9297942718657935556624) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 1134999473396219944) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 747672311309844488) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155233928) (lf 878304191582781456) (lf 107764085456946) (lf 936836693155233928)) (node (lf 64325524299797) (lf 9298140877041540218896) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 864791188308672564) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 884831) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 107214061273134) (lf 9002947947960004640806) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 14362001432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788973043740) (lf 8855301948771138011194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952513) (lf 666607514862911496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 7231925394598193938444) (lf 10000375941)) (node (lf 1368103) (lf 1080983768276009050) (lf 936852083834486844) (lf 1368103)) (node (lf 1035945575865442498) (lf 981870486714155036) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789388457) (lf 954876376337989708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3342697) (lf 7674728321559367811092) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 819734305072136208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513271052884099088) (lf 6863008546213539004462) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662547) (lf 1098983321566609416) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 107212048367632) (lf 127555697705016) (lf 14161436819)) (node (lf 135801968418983) (lf 92364077334552) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1080969471201902644) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 115455096930352) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 138551552344116) (lf 909834881834975280) (lf 85835946946058649289785356)) (node (lf 11658900736126696718364) (lf 1080980466318344216) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 17181671632) (lf 8855392020763685584954) (lf 17181671632) (lf 17181671632)) (node (lf 3326217) (lf 127552476479496) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 909804097791148044) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 1080943082922508304) (lf 1044942872938086468) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 9298239962830412316700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126030764498567338) (lf 131949449314380) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222795) (lf 3252619) (lf 11140464678) (lf 11745222795)) (node (lf 35737416572945) (lf 864770301345923088) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361361107) (lf 8043645202929371578414) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 909808494965243924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558232961156) (lf 113262784528408) (lf 13154222148) (lf 116558232961156)) (node (lf 66524279136281) (lf 105557411659800) (lf 66524279136281) (lf 66524279136281)) (node (lf 189121772027928) (lf 1080977167783411764) (lf 189121772027928) (lf 189121772027928)) (node (lf 1056891) (lf 107759388057668) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 13087801408) (lf 120953527566384) (lf 121506572181645)) (node (lf 1564859) (lf 7084333436405832597532) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 963875879145537600) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7231952413996934955016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 7674512144379207122956) (lf 155655)) (node (lf 1319063) (lf 14631329882) (lf 846777892263657528) (lf 1319063)) (node (lf 614467) (lf 819740899189112860) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 13825065036) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368641532036) (lf 3293523) (lf 120956211920916) (lf 92368641532036)) (node (lf 101166412513416) (lf 756683907336044560) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132458639373) (lf 11274911784) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 9298140915524447191126) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 12616958000) (lf 82209907429036952849055752)) (node (lf 1089971177395601554) (lf 9298086833846011674640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 9298086850338686091310) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131113) (lf 13288333382) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410069) (lf 11275624488) (lf 127558113624156) (lf 3825410069)) (node (lf 94902964506261946789871642) (lf 1080966172666970136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126020317460381850) (lf 963870381587398710) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058960071049406) (lf 120953527591004) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1597587) (lf 3408183) (lf 127552744914956) (lf 1597587)) (node (lf 10805813393) (lf 119859854393420) (lf 9002956965054864048184) (lf 10805813393)) (node (lf 1026937276495052932) (lf 9298023790048298139676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 14228062292) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3514795) (lf 7674647256766074994708) (lf 1155085)) (node (lf 15771984011) (lf 9664102416) (lf 15771984011) (lf 15771984011)) (node (lf 1071971074416656582) (lf 1080956277599633448) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153054011731804368) (lf 882780300131205128) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1812111379) (lf 13087408144) (lf 115460666966066) (lf 1812111379)) (node (lf 11363716799950966136852) (lf 783712100156669976) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 117112149942421) (lf 963870381587218484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 882796792805621798) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 107214061633582) (lf 891813885987192880) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 16912449560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 117660227125306) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8117396131735627300876) (lf 1105927)) (node (lf 56628540137479) (lf 138551552344184) (lf 8117477227315245695044) (lf 56628540137479)) (node (lf 8486466157489704943750) (lf 7896134290838605381660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 963886874261880908) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10537246853) (lf 3309933) (lf 9002893894868871446548) (lf 10537246853)) (node (lf 96218744414351) (lf 837748700628860944) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 819750797746552878) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315731) (lf 909804096918732812) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 107214061027352) (lf 108864268189756) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 819750793317302296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 14227767348) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 936846585403932722) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 13087719478) (lf 1044942872669356080) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1135024762163740696) (lf 12685107357) (lf 12685107357)) (node (lf 17181573280) (lf 1080966173204283450) (lf 17181573280) (lf 17181573280)) (node (lf 3326221) (lf 828737101985349640) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3260747) (lf 9002947933666353479692) (lf 1122313)) (node (lf 31339370061863) (lf 702640710196887568) (lf 9003002010946742485066) (lf 31339370061863)) (node (lf 44535388921925) (lf 7822203205952626606120) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314408036) (lf 9298113889528636407886) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892968591) (lf 3473785) (lf 107763280150566) (lf 13892968591)) (node (lf 11215908654132681310224) (lf 116557896908816) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605092909203) (lf 11677564974) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754132) (lf 990896931314827284) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1677910023) (lf 119859854393368) (lf 120959567364166) (lf 1677910023)) (node (lf 31339638497305) (lf 116553870114840) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278219) (lf 1135023662652096564) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 1044943978019749958) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 981890282822516800) (lf 134148204101680) (lf 8117288054694580748428)) (node (lf 35738222010417) (lf 7895990175650529263644) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 1135012667535753280) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 828737105475076104) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 9002677717688710758412) (lf 1138821)) (node (lf 1269903) (lf 983107) (lf 7748515317645549535288) (lf 1269903)) (node (lf 1663171) (lf 102265050841116) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 16107044940) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3227993) (lf 9002758786880050085908) (lf 2885902347)) (node (lf 1044936279962468488) (lf 6862972500923845558288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695823) (lf 119858042454056) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1135026961187274842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 878287698908119056) (lf 13959299120) (lf 88520417976457)) (node (lf 31339638579221) (lf 954842293893496848) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820693) (lf 8855401021365870575662) (lf 6241820693) (lf 6241820693)) (node (lf 113643749955258445950943288) (lf 14094426194) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 16375513196) (lf 1269787)) (node (lf 103916399648939) (lf 105558217064472) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 1135007169977614390) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 76974940848136) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 846753699786522636) (lf 1409359877)) (node (lf 1319057) (lf 954876381639639118) (lf 7305793462074738245692) (lf 1319057)) (node (lf 56630687883271) (lf 117658213859356) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 14362280022) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3260771) (lf 7674674278363839266836) (lf 42333143965709)) (node (lf 12617859212) (lf 963849490866274320) (lf 12617859212) (lf 12617859212)) (node (lf 1071970524325265550) (lf 11677368366) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731804368) (lf 936823495659749384) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 927848735286345744) (lf 134152364916786) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 85767007469592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 102259682132020) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084845) (lf 882798991828877354) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 1335348) (lf 1044936275599491120) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 119852807847960) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 138550948364346) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 101164197019656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 7453367388276404027404) (lf 4764803079)) (node (lf 96218610196615) (lf 79168327057424) (lf 936856481880997956) (lf 96218610196615)) (node (lf 99740291233317385855918146) (lf 7896161312436369653788) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 1135023662652096588) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3457393) (lf 936830093601931284) (lf 5301739535)) (node (lf 1071961176664260750) (lf 837748703581650960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 7822257252446690033710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 9932890132) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 107215269134360) (lf 12617351228) (lf 83418980732527781374738436)) (node (lf 31339772813353) (lf 95662612267032) (lf 31339772813353) (lf 31339772813353)) (node (lf 135254360342678) (lf 16912449588) (lf 135254360342678) (lf 135254360342678)) (node (lf 141304224719037) (lf 101162318291000) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230805) (lf 12483584058) (lf 936859778536783920) (lf 121506572230805)) (node (lf 139101174472861) (lf 756690502795198492) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 116561118134336) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 945830694041813000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 1098955282677858316) (lf 9739988966106397196292)) (node (lf 57728185999399) (lf 85771570872336) (lf 9003056057440805912656) (lf 57728185999399)) (node (lf 59928551710789) (lf 92364077432872) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 9298122896727891165262) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 26939175854093) (lf 3375485) (lf 127554489745446) (lf 26939175854093)) (node (lf 1466419) (lf 9664659472) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 119858445107246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 12819185706) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 107212853116956) (lf 114362765934666) (lf 5838921751)) (node (lf 66524816023593) (lf 138546787024920) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357895706) (lf 105565330604086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 945866978798223434) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615890572) (lf 1135012670153392192) (lf 8117459203021131530290) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 9297942725255005323292) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925283) (lf 927847084408291392) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 882780301003620360) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 97865930522636) (lf 1138823)) (node (lf 1564815) (lf 16912449603) (lf 7674755362948341383224) (lf 1564815)) (node (lf 11953868503918561476612) (lf 837755300651417628) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927751) (lf 117661569302606) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3391835) (lf 882786895388868628) (lf 11476770955)) (node (lf 10994736881380318601250) (lf 7822203192758487072784) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 954855485617045544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 860268901815189512) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 720655664502898824) (lf 89619861766160) (lf 884784) (lf 720655664502898824)) (node (lf 64324987412501) (lf 963849493148254224) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 9298140893534214635566) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 15570821224) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 107214061076526) (lf 7748569350945473429542) (lf 6107144219)) (node (lf 138001394393259) (lf 105561169854488) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 9298239977124063477814) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 7453115184498247565320) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3326269) (lf 990868890009862156) (lf 4630683653)) (node (lf 417827) (lf 963886881576763476) (lf 7674737350748855124028) (lf 417827)) (node (lf 12027736550504384708614) (lf 138548935098396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196222757368004648) (lf 138553095848026) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 7748479269057321205780) (lf 9887797112474035109892)) (node (lf 12617859212) (lf 100065222246416) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434513) (lf 963865983540690990) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 990866691188293640) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 981891930814890000) (lf 111063023042616) (lf 12013723795)) (node (lf 135802102669491) (lf 85769960259608) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 1135009369000722484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329235005) (lf 105015708942384) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 113260637044788) (lf 990895278289027120) (lf 33537050976269)) (node (lf 35738221977629) (lf 954876376337989656) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 1080966172667117626) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 111059801817096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 882782500026875916) (lf 11208302727)) (node (lf 100617059360903) (lf 9663873040) (lf 9002956971651933814852) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 8043744272225569259548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1135024762163740748) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 3195253) (lf 990873289130475540) (lf 9731956875)) (node (lf 62125695688745) (lf 7822284257551779889168) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020456222074355730) (lf 105564793733166) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 801722103908155412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 10939367448) (lf 114362363281476) (lf 117108525670533)) (node (lf 35737953558553) (lf 95665565057048) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839167513) (lf 119852807847988) (lf 5839167513) (lf 5839167513)) (node (lf 1153060609606975676) (lf 936856481008582724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638229) (lf 1080966176089964602) (lf 114356457701424) (lf 103914654638229)) (node (lf 516155) (lf 756690507358601244) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 12885884992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 7453286321284087955464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098951421956) (lf 3178833) (lf 97866467393556) (lf 9740061028098951421956)) (node (lf 57727649128457) (lf 7895909104260166680592) (lf 1044956067077619804) (lf 57727649128457)) (node (lf 59928551710733) (lf 102265856147496) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 1080977168320561230) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3473789) (lf 97867943788586) (lf 44531361882121)) (node (lf 63225878437907) (lf 981863889644388368) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241820755) (lf 954858784151928878) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 778288) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 89620667269148) (lf 134153975529546) (lf 14429642887)) (node (lf 105565532897448) (lf 954863182198259736) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 12214435894) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 945870277333106768) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1597516) (lf 8117504239017405317170) (lf 221207)) (node (lf 869299194305118368) (lf 10469408796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 8855401031261475225664) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 936823496532164616) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 6789068428839538032652) (lf 90117)) (node (lf 778255) (lf 14228676692) (lf 7231970454783723536440) (lf 778255)) (node (lf 1597507) (lf 1080949679992504348) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1080969471739166784) (lf 7315693637) (lf 7315693637))) (node (node (lf 756683911430455428) (lf 3195219) (lf 111060607123476) (lf 756683911430455428)) (node (lf 128105521160359) (lf 6420223621556246741008) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132727140365) (lf 7822284270745919422504) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 1080980466855444564) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429028706310520840) (lf 3408255) (lf 134151828045866) (lf 82209907429028706310520840)) (node (lf 133602945163411) (lf 7896134284241535614992) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045651) (lf 1135002771931103278) (lf 64327672045651) (lf 64327672045651)) (node (lf 1112522164304265398) (lf 13154902084) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910025) (lf 878297596123529256) (lf 134154378182736) (lf 1677910025)) (node (lf 12886417576) (lf 12482723864) (lf 12886417576) (lf 12886417576)) (node (lf 990912328639266970) (lf 12214796342) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023663) (lf 1044950569250971730) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3424565) (lf 111060070252556) (lf 1335435)) (node (lf 2214797329) (lf 116559171977292) (lf 8560226100085774745656) (lf 2214797329)) (node (lf 125358554259650) (lf 8043645193033766928412) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257831) (lf 117661971955796) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3277149) (lf 1098959680723877908) (lf 13624369291)) (node (lf 15772016811) (lf 819734300642934800) (lf 15772016811) (lf 15772016811)) (node (lf 114912858267791) (lf 8855392010868080934952) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 74773166424072) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155217544) (lf 864780748316999696) (lf 108863597101106) (lf 936836693155217544)) (node (lf 11363464596172608782356) (lf 1080943083460100112) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134705007206611) (lf 12214255668) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 16376127604) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 927848737299611694) (lf 97863783039024) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 14630469656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 864793391090106426) (lf 14832853205) (lf 14832853205)) (node (lf 2105537) (lf 6936642379230459625480) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 7231952416195958210572) (lf 13221601413)) (node (lf 30239724216359) (lf 1135026965952036954) (lf 1044938474891575356) (lf 30239724216359)) (node (lf 963883583311200390) (lf 1080949679992700956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582820) (lf 963883575726948428) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720901) (lf 3178861) (lf 7748515297854340235284) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 9297978747454954586128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884082704) (lf 100067235512366) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16443662515) (lf 12818939916) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 12348915768) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 927833887449874456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151175) (lf 105561169854516) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 120952655151152) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 878304194132918326) (lf 936856480001851440) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 116556286296088) (lf 12953559227) (lf 12953559227)) (node (lf 14765654176) (lf 954865383637680186) (lf 14765654176) (lf 14765654176)) (node (lf 3178765) (lf 9127690248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 9002920912068589207564) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 79172890460176) (lf 1098986069003436100) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 7084333443002902364200) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 1135039055815114828) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3408249) (lf 97867675353126) (lf 13892706443)) (node (lf 62126769446953) (lf 9298023783451228373008) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410819158163) (lf 8855301942174068244526) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 936830092729516052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 116561319460888) (lf 134153572876356) (lf 954848892909928580)) (node (lf 35737953542185) (lf 426008) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248285167640) (lf 1135020364117164084) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1056887) (lf 909835982755938374) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 105564055633984) (lf 1098999263142838320) (lf 121508719730837)) (node (lf 1564855) (lf 95667980976156) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 981890277923455040) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 7453313342881852227592) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 7748299120674179547148) (lf 286739)) (node (lf 1319055) (lf 16107462768) (lf 9002857885863061717048) (lf 1319055)) (node (lf 680003) (lf 8855256896282189807644) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 14227767372) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3342675) (lf 127553281785876) (lf 1138699)) (node (lf 127555698237606) (lf 8855193839290336739344) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551661581) (lf 113260972589096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 1080981566367072342) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 89619861536784) (lf 13153894448) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 7896161305839299887120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 8855392014166615818286) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 13557555274) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214797321) (lf 13087604776) (lf 14764834908) (lf 2214797321)) (node (lf 94905178124558541550665770) (lf 102262634922008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 981884780365316150) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 127550597431391) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9396125708) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 131952334995532) (lf 990893080339775544) (lf 12953329821)) (node (lf 1026937276495052932) (lf 10469605404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 138552693194836) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3162467) (lf 9002812830075578630164) (lf 15944059559947)) (node (lf 102816082649227) (lf 79169937899536) (lf 102816082649227) (lf 102816082649227)) (node (lf 936862535504150670) (lf 819750793317351470) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753663541480) (lf 891817738707189768) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422724115) (lf 89619861962768) (lf 120958225186866) (lf 3422724115)) (node (lf 1499191) (lf 85765396856856) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 1080963973643681844) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 945847187588923430) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 909828284765110320) (lf 12550627467)) (node (lf 1548349) (lf 113254932774936) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 119859250413626) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 93467615510536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 828739304498331660) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 702640708586242064) (lf 909834884116725828) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8043708243428550230044) (lf 1663051) (lf 1663051)) (node (lf 131957033566376) (lf 981901273039798348) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 702640716170477700) (lf 3285391) (lf 7748542319452104507412) (lf 702640716170477700)) (node (lf 131403384971431) (lf 7822257235954015617040) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 9297978763947629002798) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 990868890211549196) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 13086654488) (lf 111063291478076) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 837765192095219736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 14630469684) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245757) (lf 97863783407666) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 954870335600754742) (lf 107759387836464) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 131949449314328) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 9298239979323086733370) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 846751500763267080) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 8560280119092047478796) (lf 13745036271623)) (node (lf 26940786663433) (lf 6715317483540607893520) (lf 1098989367538319434) (lf 26940786663433)) (node (lf 59928820162635) (lf 8855220874082240544808) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429734148749317144652) (lf 8043744299713359953998) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 108862791794726) (lf 7600842263877932630150)) (node (lf 11216124835161333678120) (lf 117657408552976) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 133605361344659) (lf 113261375242286) (lf 133605361344659) (lf 133605361344659)) (node (lf 134706416615636) (lf 990873288258060308) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691192343) (lf 131954482479128) (lf 127556637229126) (lf 3691192343)) (node (lf 66524279119913) (lf 119852807651352) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626206978123) (lf 1135026961187029044) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007711) (lf 1044943972181205062) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 6936804531906789441586) (lf 8117414157133615939732)) (node (lf 96716463925156082222497824) (lf 8043564128240474112028) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892515) (lf 7896134310629814681664) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 9002839845076273135624) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 91268860657676) (lf 1204357)) (node (lf 1564827) (lf 1597560) (lf 8117450199120411656248) (lf 1564827)) (node (lf 1728707) (lf 837755297698627612) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 983116) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3277145) (lf 801722100888240148) (lf 5033517067)) (node (lf 127555698237576) (lf 7084333429808762830864) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535523139655) (lf 131952670539816) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 1135039055815180400) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 756694357259911184) (lf 14093533232) (lf 114908697043081)) (node (lf 64325255864371) (lf 9298113855443775946768) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 9298122879135705120814) (lf 7852433477) (lf 7852433477)) (node (lf 2056315) (lf 14093639762) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 107213658980392) (lf 828753594659766310) (lf 1946378259)) (node (lf 103916399648923) (lf 927847081589604376) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 8855392018564662329398) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 630578717843881992) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 882782497342357516) (lf 4630585349)) (node (lf 1581217) (lf 1080977171206242382) (lf 7674728343549600366652) (lf 1581217)) (node (lf 12027736550504854511682) (lf 119857237147676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 138552827412566) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143932933) (lf 3309923) (lf 7748461254658811691028) (lf 42333143932933)) (node (lf 1540266) (lf 981863889644191760) (lf 1540266) (lf 1540266)) (node (lf 1712209) (lf 95662612316206) (lf 1712209) (lf 1712209)) (node (lf 140753663492304) (lf 945860934235734024) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10403094675) (lf 954852740864573456) (lf 103366441533496) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 954848888546885656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 954865381221548084) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 891806191083634730) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 1597492) (lf 101162317971504) (lf 1286173)) (node (lf 33539064504349) (lf 131948912148504) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 954865381221695546) (lf 139103053717661) (lf 139103053717661)) (node (lf 3318163) (lf 103363220307976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 7674728317161321299980) (lf 4765048839)) (node (lf 127005338443943) (lf 819734300642705424) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 99739700883462732043010058) (lf 8855392004271011168284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 981902372551442508) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3482023) (lf 8117513229723985657876) (lf 5301723147)) (node (lf 1071961176664227982) (lf 9297996761853464100880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 8043618181331607306286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 747678908379611156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840614172431630340) (lf 1335320) (lf 134153036005436) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 927837185984806936) (lf 31339772813337) (lf 31339772813337)) (node (lf 135254360244374) (lf 113254932774964) (lf 135254360244374) (lf 135254360244374)) (node (lf 141304224522429) (lf 882808887433527356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186381) (lf 13087752250) (lf 990902974870536240) (lf 103914386186381)) (node (lf 16980091037) (lf 92369446043676) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 117660629778496) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 990866690986606600) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 91269397528596) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 702640711807500304) (lf 1098992666073202768) (lf 57727112241161)) (node (lf 42336231399437) (lf 954855485616848936) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8855419053356566134862) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 3391869) (lf 11140956198) (lf 44531361898509)) (node (lf 32439284441139) (lf 138548129792016) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 131953073193006) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 11409285162) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 120959835799626) (lf 12282159251)) (node (lf 66524816023577) (lf 864791188308672536) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 864791189114060854) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 622627) (lf 9002902918560800620594) (lf 270363)) (node (lf 96718788228421268019740704) (lf 819740897712701468) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 8855392024062220468288) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 9002893888271801679880) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 101164465455116) (lf 1204359)) (node (lf 855771900466610318) (lf 16913031292) (lf 8117477220718175928376) (lf 855771900466610318)) (node (lf 11953940561512599404548) (lf 9297996768450533867548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 119860592590926) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3473755) (lf 909808493555744788) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 7895990169053459496976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 981877083783921704) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 666607518017028104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674566190327676371080) (lf 107212047810576) (lf 16375513136) (lf 7674566190327676371080)) (node (lf 33538930286613) (lf 9298122862643030704144) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1080959576134516782) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 15570108511) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 878307492130979886) (lf 8117504232420335550502) (lf 3959644179)) (node (lf 102816351084699) (lf 622616) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 105565599039546) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105597) (lf 630578721870413832) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1044912086343614476) (lf 9463472261)) (node (lf 1368227) (lf 116561319755860) (lf 7674755365147364638780) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 927827290380402716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044840) (lf 16107110512) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9887797112474236461060) (lf 3228009) (lf 846758101054357524) (lf 9887797112474236461060)) (node (lf 1540236) (lf 819734302119346192) (lf 1540236) (lf 1540236)) (node (lf 62127843418129) (lf 981880382318608430) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 1044940126038065160) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 114361557975096) (lf 14161207443)) (node (lf 101717107859607) (lf 1134992876326060056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 12885426228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68726792364093) (lf 107758515421232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 113262784528436) (lf 1044938474622779440) (lf 51129237020685)) (node (lf 68723839311925) (lf 963883575726948376) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 102262635069498) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 114358336749576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 9002893890470824935436) (lf 13355786375)) (node (lf 127005875364007) (lf 79169937670160) (lf 8560280149878373056580) (lf 127005875364007)) (node (lf 129207314800843) (lf 981870488727535644) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1080983764853276748) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956871) (lf 3228021) (lf 9003001981259928535060) (lf 9731956871)) (node (lf 35737416622097) (lf 7896071233846752313360) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410953392339) (lf 864786791067549742) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 828743701672427540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 5100822552) (lf 115461874925636) (lf 85771907383428)) (node (lf 66524816023607) (lf 1135002771930857496) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885273) (lf 131948912148532) (lf 8120885273) (lf 8120885273)) (node (lf 1153060609606779068) (lf 945863680263340100) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638221) (lf 1135014320964337722) (lf 990907372917112880) (lf 103914654638221)) (node (lf 516151) (lf 783712100559470620) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 138551351017536) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 7748434226463977652232) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 101165002326036) (lf 92918464454791)) (node (lf 57728185999369) (lf 8043483056850111528976) (lf 1098999263142969436) (lf 57728185999369)) (node (lf 51132727140421) (lf 7822257249148155150376) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 9298239990318203011150) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398541) (lf 3506557) (lf 101166478721066) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 1080943082922934288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 963865983540887598) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 12819251250) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 927831143905607708) (lf 115462680232016) (lf 14429905047)) (node (lf 105565532897448) (lf 1080963973643681816) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733373595) (lf 116560447045686) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 990906273606893648) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 13825761358) (lf 8117513246216660074546) (lf 221199)) (node (lf 1153027620231151800) (lf 85767007666204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 963875881427320896) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 9002947931467330224136) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 7231790286609372577804) (lf 155653)) (node (lf 86441664369572614215221262) (lf 14362632278) (lf 7453331383668640809016) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1134992876326256668) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9298239982621621616704) (lf 7852564549) (lf 7852564549))) (node (node (lf 92368171745412) (lf 3227987) (lf 114359142055956) (lf 92368171745412)) (node (lf 128104447402121) (lf 7084306408210998558736) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 8855301938875533361192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 9298239993616737894484) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 3441023) (lf 11945787440) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 8043708236831480463376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 8043708253324154880046) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147509) (lf 13154115652) (lf 8121147509) (lf 8121147509))) (node (node (lf 31337759285257) (lf 864783498371137576) (lf 127557442535506) (lf 31337759285257)) (node (lf 1531963) (lf 102259682131992) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241050) (lf 138550679928886) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023615) (lf 115455969452114) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3522869) (lf 114358605185036) (lf 1597579)) (node (lf 4362346521) (lf 116561319460940) (lf 936849884811231288) (lf 4362346521)) (node (lf 116561454579844) (lf 8855301932278463594524) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911047) (lf 119860995244116) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3293533) (lf 7305712375291212873748) (lf 13624500363)) (node (lf 12550758539) (lf 837748699420852240) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 954855488033030184) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 860288693024784392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 878307490117713936) (lf 111062620389426) (lf 1204243)) (node (lf 11363716799950966136882) (lf 9298239956233342550032) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785941) (lf 100060658843700) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 16375513183) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 981891932828155950) (lf 846777889042399280) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 16107044888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 12482871354) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7453313345080875483148) (lf 13221666949)) (node (lf 56628003282983) (lf 131954482544752) (lf 9003056046445689634876) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 85769960652828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 981897974504865868) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940485) (lf 3244397) (lf 8117450179329202356244) (lf 9731940485)) (node (lf 91277957943850287122137102) (lf 7084387473004291375120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 7822239238048180518958) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9396019212) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 134152767569976) (lf 1220629)) (node (lf 9076653869361651925158) (lf 954855485616750616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151127) (lf 622644) (lf 5839151127) (lf 5839151127)) (node (lf 114852565098911132447113276) (lf 882803389875388466) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280084) (lf 878307492667850806) (lf 945863679390810160) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 1135023662652096536) (lf 106115557187741) (lf 106115557187741)) (node (lf 17181671584) (lf 8855419042361449857082) (lf 17181671584) (lf 17181671584)) (node (lf 3195149) (lf 134149546344456) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 8117504218126684389388) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1134986279256260624) (lf 936859780415881290) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 95668786282536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 138546787582028) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3424633) (lf 101166210285606) (lf 11745222791)) (node (lf 62125695639569) (lf 9664299024) (lf 62125695639569) (lf 62125695639569)) (node (lf 133604958691475) (lf 864786794020339758) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513980628) (lf 945860935041040404) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747780) (lf 117658683621400) (lf 111063962566726) (lf 116558702747780)) (node (lf 35737953542169) (lf 5100699672) (lf 35737953542169) (lf 35737953542169)) (node (lf 189124053729304) (lf 963886874261880884) (lf 189124053729304) (lf 189124053729304)) (node (lf 1056863) (lf 945864779774967878) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 107215269232704) (lf 127550597431344) (lf 121508719730829)) (node (lf 1564847) (lf 783712102170083356) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1080969471202000960) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 7674674271766769500168) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8117234002149041668108) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 983075) (lf 7453367412465659838520) (lf 1564833)) (node (lf 1614019) (lf 819740902141902876) (lf 1614019) (lf 1614019)) (node (lf 134155989721284) (lf 14362001484) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 2885787659) (lf 3178841) (lf 9932996628) (lf 2885787659)) (node (lf 127554691580040) (lf 756683910288834576) (lf 127554691580040) (lf 127554691580040)) (node (lf 59929625468941) (lf 116559507521576) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 9298239994716249522262) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059469) (lf 107212047581200) (lf 13288128560) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 8043735258429244735504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820741) (lf 954858786567913518) (lf 6241820741) (lf 6241820741)) (node (lf 8121131065) (lf 13556768842) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 963877533915988008) (lf 15570141288) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 1135009369000722456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1080963973643862070) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 134153237332076) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3506487) (lf 134149814779916) (lf 1089541)) (node (lf 1319069) (lf 13087211596) (lf 1044936275868319800) (lf 1319069)) (node (lf 1630279) (lf 113260167282716) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 119861129461846) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3195235) (lf 6936804515414115024916) (lf 42333143932939)) (node (lf 8633913991695749628042) (lf 927820693310439440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416656526) (lf 837765192095268910) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507124957392) (lf 891787499385962504) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570207763) (lf 107212048007184) (lf 127555295051826) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 864776894657298456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 100063611633716) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 990883183862710310) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 107214597963828) (lf 936849882931986480) (lf 14698111115)) (node (lf 35738222026805) (lf 116553870311448) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353237) (lf 131953878499386) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 9127198728) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 7305757406889440149516) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 756683904919994384) (lf 9002920942854914785348) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 927827293198991388) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1080980466318344268) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3375473) (lf 909808495837659156) (lf 1171471)) (node (lf 855780147877691534) (lf 8043618164838932889616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 7084387489496965791790) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 76973062479884) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 107214597963800) (lf 114361826410556) (lf 46732801155093)) (node (lf 1515577) (lf 864786790262095896) (lf 1515577) (lf 1515577)) (node (lf 135254360342726) (lf 16107044916) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105067049149) (lf 1098983324385181746) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 107214598504502) (lf 1098986069003108400) (lf 86322065875085)) (node (lf 12953559197) (lf 1135039055815114776) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 12885524544) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 882780298319101960) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3375437) (lf 990868891083964428) (lf 13745036271621)) (node (lf 57727649128487) (lf 6862891436130552741904) (lf 990906274479308880) (lf 57727649128487)) (node (lf 44535388921869) (lf 819747494782468136) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788193594314408012) (lf 8855401038958056620110) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1187857) (lf 3187075) (lf 111061815083046) (lf 1187857)) (node (lf 11216124826914795094032) (lf 119856431841296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8929206034056162730178) (lf 116559910174766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 1044916484390510612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838675991) (lf 13087211544) (lf 13288439878) (lf 5838675991)) (node (lf 66524279119897) (lf 131948911951896) (lf 66524279119897) (lf 66524279119897)) (node (lf 104575551798932480008470554) (lf 1135039055815114804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974959) (lf 1098987173548294214) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 1080971125838446656) (lf 7305739413381651562546) (lf 8117414157133615939724)) (node (lf 96718788228421268288241712) (lf 8855220867485170778140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 8043708263219759530048) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 7674692286165279014920) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 93467883945996) (lf 1335429)) (node (lf 1237135) (lf 16912449571) (lf 882806689282687032) (lf 1237135)) (node (lf 1613893) (lf 7822257242551085383708) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 16912449612) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3342681) (lf 828743699055116308) (lf 9597722763)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 11275272232) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129722695761) (lf 107764958093380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 783715955024183312) (lf 14764703792) (lf 114909770817677)) (node (lf 33538661834773) (lf 8043744265628499492880) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704818709) (lf 8855419035764380090414) (lf 5704818709) (lf 5704818709)) (node (lf 8389615707) (lf 14765514844) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 1135014319756378152) (lf 91266713255974) (lf 1946378251)) (node (lf 138001394393267) (lf 954868679756480536) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556749) (lf 8855419040162426601526) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034753) (lf 6789032397843495747592) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 909804095509233676) (lf 1409392645)) (node (lf 319523) (lf 1135020366734786638) (lf 7748515319844572790844) (lf 319523)) (node (lf 12027664488512300269574) (lf 131951865233436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108807751488355205487820840) (lf 131956025983066) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9002839851673342902292) (lf 9887797105876965343236)) (node (lf 1392780) (lf 1080943082922737680) (lf 1392780) (lf 1392780)) (node (lf 62127843434573) (lf 927837185984856110) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 945830694914506760) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 954870333050617872) (lf 107764488110136) (lf 12013707411)) (node (lf 101717107957927) (lf 963856087935844376) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 963872580610506804) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 945849386612178986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069845) (lf 10939367476) (lf 1098979471933243440) (lf 51129237069845)) (node (lf 68723570860085) (lf 8053686296) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 963872580610654266) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 107761266884616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8117450174931155845132) (lf 9597689991)) (node (lf 100616656707719) (lf 837748699420622864) (lf 8117513256112264724548) (lf 100616656707719)) (node (lf 99740291179273090748661770) (lf 954848890963263516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1080981565829988428) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3539313) (lf 945837292856688660) (lf 5301723143)) (node (lf 35737416622121) (lf 105562780467216) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438002440724053245970) (lf 837765196256067630) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 81370236190740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 1597464) (lf 108864805060676) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 954858784151683096) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 116553870311476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664395965) (lf 891816086688284732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230797) (lf 927848738104918074) (lf 111057922768944) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 756690504405811228) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 119859653066816) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 1044909887320358920) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740061028098481635332) (lf 3490127) (lf 93468420816916) (lf 9740061028098481635332)) (node (lf 31339370061833) (lf 7600761199080276983824) (lf 9003002015344788996178) (lf 31339370061833)) (node (lf 59929625469003) (lf 963862685005807656) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211051) (lf 981897976518230094) (lf 7584211051) (lf 7584211051))) (node (node (lf 26939175854089) (lf 3416479) (lf 134151559610406) (lf 26939175854089)) (node (lf 63225878470707) (lf 927820693310636048) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 11677925422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 516144) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 10940022812) (lf 127556905664586) (lf 14429642899)) (node (lf 66524279021593) (lf 12214255640) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139091) (lf 8855301946572114755638) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 111063493083210) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1335372) (lf 8117477217419641045042) (lf 270351)) (node (lf 106115557171361) (lf 837755296490618908) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 954868682172563520) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 909801898767892488) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 103363488743436) (lf 1335431)) (node (lf 2214830105) (lf 113260637044812) (lf 8560199078488010473528) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 105563585773596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 131955220676686) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3490139) (lf 945837291111579668) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 8855220860888101011472) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 1080956277062467624) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 12818907144) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936828446616682632) (lf 878301992559493136) (lf 101167015591986) (lf 936828446616682632)) (node (lf 64325524332597) (lf 8855419019271705673744) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 9298239972726016966702) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 884799) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 11678277678) (lf 8560226090190170095654) (lf 6107389979)) (node (lf 138001260109995) (lf 13825064984) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043788) (lf 864793388137316410) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050817) (lf 9002641686692668473352) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 76973062094860) (lf 10000343173)) (node (lf 1400995) (lf 1135023667417153620) (lf 7748542341442337062972) (lf 1400995)) (node (lf 127008023109831) (lf 954848888547278876) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 138554572243056) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 86321394720907) (lf 3260777) (lf 9002857866071852417044) (lf 86321394720907)) (node (lf 1433647) (lf 7822239221555506102288) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099148) (lf 1080959575597154350) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16577896691) (lf 1044909887320743944) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 115461069619256) (lf 12013756563)) (node (lf 135802102669479) (lf 92362466721816) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 105558217064500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419804) (lf 111057050353712) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 116561319460916) (lf 103361341259824) (lf 51131384569877)) (node (lf 68723839311901) (lf 981897974504865816) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248788689) (lf 1135009369000869946) (lf 17248788689) (lf 17248788689)) (node (lf 3260681) (lf 115457848393736) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 7674755338759085572108) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 954842291477086224) (lf 990899677409542212) (lf 6715398561535624495238)) (node (lf 129207314768011) (lf 9298140883638609985564) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 119854821228620) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3277173) (lf 1098959680724369428) (lf 11745239183)) (node (lf 62126769446959) (lf 8043645186436697161744) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605092925651) (lf 7822284274044454305838) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 882786897200971796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954848892909928580) (lf 13086851096) (lf 120959433146436) (lf 954848892909928580)) (node (lf 31339772715033) (lf 100059182432280) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120868889) (lf 138546787221556) (lf 8120868889) (lf 8120868889)) (node (lf 1139548161054572732) (lf 990899676537126980) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506840682637) (lf 12885426211) (lf 115455969345584) (lf 121506840682637)) (node (lf 516143) (lf 6715398554930970476572) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 927847081589702720) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8117369107938839773192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454789) (lf 3244369) (lf 103364025614356) (lf 92918464454789)) (node (lf 10920940896786848227366) (lf 8855139796094808195088) (lf 1099005860212736104) (lf 10920940896786848227366)) (node (lf 59928820162629) (lf 837761897721184296) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 8855401042256591503444) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398537) (lf 3539325) (lf 108863060230186) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 79172890886160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852433491) (lf 981880382318805038) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 11946156082) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 954870333855924252) (lf 120960238452816) (lf 963870385950048390)) (node (lf 12886417590) (lf 100063611633688) (lf 12886417590) (lf 12886417590)) (node (lf 138003542139035) (lf 117659958689846) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056439) (lf 1044949469739343952) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 13826023502) (lf 9002956961756329164850) (lf 778267)) (node (lf 9445602264933595545760) (lf 927827290380206108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852597349) (lf 8855419045659984740416) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 9002956938666584981512) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 7453151215494289850380) (lf 90119)) (node (lf 1319067) (lf 14362894422) (lf 8560136028093227171896) (lf 1319067)) (node (lf 581699) (lf 100066027552796) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1135012667536113728) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368641532038) (lf 3277139) (lf 115458653700116) (lf 92368641532038)) (node (lf 128105521160329) (lf 92368640737296) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468997) (lf 864783495485456424) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 8855419057754612645974) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 12348489776) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 927820696129224720) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 927837188803641390) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034805) (lf 13289119814) (lf 8658034805) (lf 8658034805))) (node (node (lf 1677893641) (lf 878307491728326696) (lf 134154512400466) (lf 1677893641)) (node (lf 33539064487979) (lf 954865381221548056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867820175514) (lf 954863182198439990) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1958079) (lf 1044956066809110620) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3359031) (lf 120955675049996) (lf 1335443)) (node (lf 4362346513) (lf 119857706909772) (lf 9002947957855609290808) (lf 4362346513)) (node (lf 125357547602052) (lf 864776898415689756) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 131955623329876) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453286327881157722132) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 864770297587728400) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 9298113868637915480104) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 828737104602660872) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 10939924496) (lf 114361155321906) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1134986279257047056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 954863182198259764) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 860288695038050342) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 882806686598234160) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 983064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 116560715481146) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 666607518889443336) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3522881) (lf 7674674273965792755724) (lf 882786900221427845)) (node (lf 56628003266567) (lf 1135039058432458864) (lf 7674755369545411149892) (lf 56628003266567)) (node (lf 1035945575395639430) (lf 1134992876326453276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 1135020364117164108) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10537279629) (lf 3260781) (lf 882786898073387028) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 102264245534736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 8043600166933097791534) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 882782499154460684) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465171) (lf 107212852920344) (lf 107764756545596) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 95661001654296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 13825065012) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 891810589130145842) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 12215148598) (lf 990899676335603760) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 117655797940248) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752254009504) (lf 981886981401952314) (lf 140752254009504) (lf 140752254009504)) (node (lf 3260685) (lf 6789149491433807593480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 936825695555420172) (lf 7305658333200028598407)) (node (lf 1384489) (lf 6420169578360718196752) (lf 990902975944425546) (lf 1384489)) (node (lf 8634058124478159274122) (lf 783718699239850024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 7896161339924160348238) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3449251) (lf 103365233573926) (lf 13892706439)) (node (lf 62126769446929) (lf 113259361976336) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361377491) (lf 9298023799943902789678) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 945837291984273428) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237015) (lf 117660831105048) (lf 114362497499206) (lf 1237015)) (node (lf 66524816023605) (lf 113254932578328) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 1080980466318344244) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 990900776048754758) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 927847087293972544) (lf 1099005860212703280) (lf 6936696433977169445004)) (node (lf 1581121) (lf 7822203199355556839452) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 105561169952832) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 8560117987306438590472) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 666609717912698892) (lf 1106053)) (node (lf 1269911) (lf 1335416) (lf 7674728341350577111096) (lf 1269911)) (node (lf 1630403) (lf 7084387479601361141788) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 14630469708) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3211609) (lf 134150351650836) (lf 5033271307)) (node (lf 1044936279962468488) (lf 783705503489703952) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947084) (lf 117659019165736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 1135024762164019286) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059465) (lf 734172510832263184) (lf 13556596784) (lf 114908697059465)) (node (lf 33538930286643) (lf 8855391997673941401616) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852499029) (lf 9298113871936450363438) (lf 7852499029) (lf 7852499029)) (node (lf 8121032761) (lf 13959422032) (lf 8121032761) (lf 8121032761))) (node (node (lf 84626873552489231146975240) (lf 1080956280485314600) (lf 134155988795496) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 12885426200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 100063611813942) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 5460866824533992112136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3522871) (lf 828739301008605196) (lf 872488965)) (node (lf 12953329809) (lf 138549404860492) (lf 1098979471933669432) (lf 12953329809)) (node (lf 56630151012359) (lf 116558702215196) (lf 56630151012359) (lf 56630151012359)) (node (lf 1908841) (lf 131955757547606) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 3228003) (lf 7231952420594004721684) (lf 15944059559941)) (node (lf 12684976269) (lf 954842291477315600) (lf 12684976269) (lf 12684976269)) (node (lf 1071971074416623758) (lf 864786790262145070) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140753663541456) (lf 909801897895477256) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 11946262578) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 10469212184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 12482723892) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 91266713640998) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 107214866432052) (lf 990893079265738800) (lf 14698373275)) (node (lf 35738222026781) (lf 117653516156952) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832803997) (lf 12483231802) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 97865662087176) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 7748479264659274694668) (lf 2617319431)) (node (lf 100617059377319) (lf 783705503086870544) (lf 8117504248913009967172) (lf 100617059377319)) (node (lf 43435877294091) (lf 9298086840443081441308) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255283307) (lf 116556286296140) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154255887) (lf 3408241) (lf 9002920916466635718676) (lf 3154255887)) (node (lf 1071961176664260774) (lf 8855274904083629555728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 102266258800686) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 12819005460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 107214866432024) (lf 127555966140476) (lf 46732801187861)) (node (lf 35737953558581) (lf 11677319192) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211594469526) (lf 983092) (lf 118211594469526) (lf 118211594469526)) (node (lf 141304224719069) (lf 945857083193573432) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186389) (lf 1135014320695902262) (lf 108858899480624) (lf 103914386186389)) (node (lf 16980123837) (lf 138546787581976) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 113262583201856) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 909801896485978120) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 1044912086612508684) (lf 22541666230281)) (node (lf 31338833174537) (lf 7084252365015470014480) (lf 9003002014245277368400) (lf 31338833174537)) (node (lf 51132458688581) (lf 11274715176) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 963883578008715342) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9346855575561) (lf 3219847) (lf 114360350015526) (lf 9346855575561)) (node (lf 11216124835161333678096) (lf 131951059927056) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8043744303020015894674) (lf 117659421818926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554908639444) (lf 81371108990996) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 3691175943) (lf 138551552344088) (lf 134153707094086) (lf 3691175943)) (node (lf 35737953443865) (lf 8053489688) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357961242) (lf 837769591349788726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 936859779543466058) (lf 974943) (lf 974943))) (node (node (lf 8117414155484147122316) (lf 107215269593152) (lf 882803390747803698) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 783712105122873372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 8855365002464456196160) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 7453367386077380771848) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 9395634188) (lf 1597573)) (node (lf 1564823) (lf 16912769148) (lf 9002893914660080746552) (lf 1564823)) (node (lf 11953940565911115702338) (lf 8855274910680699322396) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274535) (lf 116562057658446) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3359067) (lf 846758097833033748) (lf 10403029131)) (node (lf 10994520702000933650442) (lf 783705505100316688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465358) (lf 138549740404776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 860264503768612872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817673) (lf 878297594512916496) (lf 15570108464) (lf 114909770817673)) (node (lf 64325524299827) (lf 8855401004873196158992) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433429) (lf 981880384332185646) (lf 7852433429) (lf 7852433429)) (node (lf 8389615675) (lf 14764728412) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 95668450787374) (lf 8560118003799113007142) (lf 3959660571)) (node (lf 103916399583387) (lf 1080969471201902616) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 1080963974181027894) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 7231754255613330292744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 936825693676109836) (lf 4630618117)) (node (lf 352291) (lf 1135020368882270286) (lf 7453376421863937851452) (lf 352291)) (node (lf 12027736546106338197510) (lf 10469965852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040680) (lf 14630715482) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887797112474236461066) (lf 3178857) (lf 7305757411287486660628) (lf 9887797112474236461066)) (node (lf 12617859212) (lf 1134986279256490000) (lf 12617859212) (lf 12617859212)) (node (lf 44535523155985) (lf 954858784151732270) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679251) (lf 990896930509520904) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 981874338628845584) (lf 108863999754296) (lf 14161191059)) (node (lf 101717107957911) (lf 1080949679992307736) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 1080966172666970164) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 1098983323848310826) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129505521685) (lf 13086851124) (lf 936852081955274800) (lf 51129505521685)) (node (lf 68723570860061) (lf 138546787221528) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 981886979388571706) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 108860778528776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 8560172032700990390284) (lf 10134560903)) (node (lf 127005875314855) (lf 864770297587499024) (lf 945863681135755332) (lf 127005875314855)) (node (lf 99740291233316286277107722) (lf 9298113862040845713436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 117655797940300) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3178869) (lf 9002956945263654748180) (lf 5301985295)) (node (lf 26941189333009) (lf 864770298393133072) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020455122562727954) (lf 9297996778346138517550) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 860285395295158292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108525670547) (lf 5100560408) (lf 111063828348996) (lf 117108525670547)) (node (lf 35737953558569) (lf 1080959575597105176) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120885333) (lf 117653516156980) (lf 8120885333) (lf 8120885333)) (node (lf 1153060609606975708) (lf 909834883244310596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 954870335869190202) (lf 990906273405468720) (lf 88521223348365)) (node (lf 532543) (lf 7822176177757792567324) (lf 532543) (lf 532543)) (node (lf 942115) (lf 131954281152576) (lf 942115) (lf 942115)) (node (lf 3178773) (lf 74774038839304) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098951421958) (lf 3539279) (lf 9932505108) (lf 9740061028098951421958)) (node (lf 57728186064937) (lf 7822122127965194256400) (lf 1098993765584830546) (lf 57728186064937)) (node (lf 51132458688525) (lf 100066832859176) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 9298140911126400680014) (lf 7584211047) (lf 7584211047))) (node (node (lf 26939175837705) (lf 3441021) (lf 11408900138) (lf 26939175837705)) (node (lf 63225610002451) (lf 963849490866470928) (lf 63225610002451) (lf 63225610002451)) (node (lf 1744981) (lf 138550143057966) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1564720) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 13087506460) (lf 13556875338) (lf 12282159239)) (node (lf 106115288719529) (lf 100060658843672) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439131) (lf 864791192066850870) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 111057922941002) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 622659) (lf 9002920932959310135346) (lf 778273)) (node (lf 141300197728441) (lf 864776894657495068) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 9298113881832055013440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8117504215927661133832) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 107761535320076) (lf 1597575)) (node (lf 2214830097) (lf 113262784528460) (lf 909828287046959160) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 864776895462899740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 13825409102) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3539291) (lf 990873288056373268) (lf 13624270987)) (node (lf 12550791339) (lf 783705508053106704) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 92367030419496) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184944) (lf 9127583752) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155233932) (lf 837759150552727568) (lf 103366038880306) (lf 936836693155233932)) (node (lf 64325255864341) (lf 981863891657768976) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1135002771931463726) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 1564780) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 13087653934) (lf 936839989206581286) (lf 10537361555)) (node (lf 138001260109979) (lf 14227767320) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839352759550854397980) (lf 7822284280641524072506) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105585) (lf 81372987424776) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 1098955282677366796) (lf 13221568645)) (node (lf 1466531) (lf 117660831383638) (lf 8560226102284798001212) (lf 1466531)) (node (lf 118211393151111) (lf 963856087936237596) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 16912449656) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940491) (lf 3309929) (lf 7453367392674450538516) (lf 9731940491)) (node (lf 26941189349415) (lf 8043600150440423374864) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010252525584) (lf 1135002771930906670) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16846332147) (lf 74774039224328) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 89619862323216) (lf 120958627840056) (lf 14161240211)) (node (lf 100617327796375) (lf 11274616856) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 954868679756480564) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658419772) (lf 114355585286192) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 117660831105076) (lf 1098981670956531760) (lf 51131384569869)) (node (lf 68723570810909) (lf 113257751363608) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832771233) (lf 8043708259921224646714) (lf 14832771233) (lf 14832771233)) (node (lf 3293449) (lf 120955406614536) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 8117477196528920117260) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 981863889643962384) (lf 9003002007648207601732) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 1080949680529866780) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 1135026961187029068) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3309941) (lf 93469628776486) (lf 13892722831)) (node (lf 62125695688721) (lf 8855301925681393827856) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211795902611) (lf 7896071250339426730030) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 891794096455729172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 116558702747794) (lf 113260637044760) (lf 127556503011396) (lf 116558702747794)) (node (lf 66524279136297) (lf 102258474123288) (lf 66524279136297) (lf 66524279136297)) (node (lf 189124053745748) (lf 954876376337989684) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153060609204125884) (lf 1044942872669577284) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914386137229) (lf 12886237248) (lf 1098993765584617520) (lf 103914386137229)) (node (lf 1581247) (lf 6862972507520915324956) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 954868679756578880) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 6936804508817045258248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 756683911430455428) (lf 3293521) (lf 107762072190996) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 702640714760290320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 105564391079976) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 963886876543598676) (lf 16175194347) (lf 16175194347))) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 111062083518506) (lf 82208726765350394861289480)) (node (lf 102816619585683) (lf 1134986279256686608) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 1080959575597350958) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 12819300408) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 107212853674012) (lf 127557308317776) (lf 13745439023113)) (node (lf 12416630952) (lf 1135007169977434136) (lf 12416630952) (lf 12416630952)) (node (lf 138003407855771) (lf 119858981978166) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 114356457824336) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 14227767331) (lf 8560280139982768406578) (lf 188431)) (node (lf 1153027620231151776) (lf 954848888547082268) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 981890279936835648) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 81373255860236) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p35772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427c8dc81b920714d9e27e85170a26430a1aec35d26ce2cfc1ac8c76a6cf0dbc9b3435d971e35c41ae8c7e89e3104c278539984420ebc9cbc19703894e562859254a727036410d47ed90921fb29c8c6230c8d4e3e340867f0bed239647388e4a71b188c322506388e2122c831538ba19213fc92c5389a1b6497c2849274a70f1ddc3be8756a70b101401c815326861072278c6cd09e14e0e209840d0a754e063cc8758a6ff4734851850923bd13c60a084f09327264c4b6806f12814df65da80b114c54dee208865f0bed0e961f083a4901720ec4055379826e13ca03fc017003e01fa9bbc01b00fd4dd602c8262a6e718ac313878887470a7c1d142fb84720bea9b8c2df19c94dbe62a8dc3075e37d29b6c413026e13c29b5c72107494da620984f0a6cf2dd41ab8b8ea6cb1854028863900ea4d8e45f87bf914e1efa9b0c23b0c46097a9afc0cf05894d762ec824d0f6e22d21d3c3e1074d4d6e1f08721074d4d663c686d50e814d5e11480c7023d0b4e1f282d2a6ab0f7c11583f8a6a70b3c9a8c68d0d1217da2b1c5430ac510662028418a12b08dc046829ca00706340c3900288031e8c200505fa0be425482a847120d9425682f909508de41629a7c5ff0839425623a905fa0c2417c24390509a5b156c690ccf51bb20b6c57840fb81f63f2407c902e81f703ec07e8f9496e742540c38fc896df2dcc5b78d431a420dcc6964d4386b20d846a14b6f96e62dbc5ae835b16c14abe2048655255e4d229a6c47708e649729a5c03726894d2611b809305394d1e37486c10a6d4d16301841e90a7229c42947dd914e1f729a1c8550fbf20ec3ef53418bca179c396533f8bba177c39650678c5a419a99ec14f03894cee263933981be12b299bc3df0f4608cc1fe53358f3a1d6a999c7a304660ffa998c67b07ba0b7c06782c2a65f1e3c38a86670b1e1d0c350932d91e623d4467532b81ba047a994c79d07fd4c9e3c883eea64b08bc1ff475f818e03043af805d00554c8e202847d0c06106a990c6b90a2e04ac0a982fb02461f5a98fc23124a14c663d19318a63b061c28b8152902f024c14d412391da205a08ec1230416047298dc18721312a4e16c82e315254c6611985c8a62f037c08d5315a2c218048b1531384d643a2988c14109e90cc61ed8330a61f1eec426530d8066106a985c40f00be03a42245309866a419a181c02b25420c0c1a3530781361182982d2a30056067c10d480d920220323f2c8f50fc94a7638e871b0bed4996117925181ba0482130c23b04c1491e04d8462a0cf08ec94e505da3b211c48e85053a0ba49448299246a0bb4174239847120cd4176932848b20b94c0e32d846308be008c39185f6a6030f7c20052ff83f6041297ec1990ae1414e23c847120a54ae607492b8a5f7026c232524fa49e49442449066a49f121c2469052a0cb4194936848b249d4be61178120a5ef010495e802aa5eb1c640ce838ca5e70f84394867f0f114bc62d785c4884f011421352ef84661002976c6cd02820c220f8c0dd045e04620f7c1ef040e07c20aac3190a3e04ac0aa52eb8c36014c21c47bb91de1eea974c6850d5d4b9e020815aa5cb044c06552e3826a4b8602081df02b54b7e3cc8756a5bb1cd4246866ea5b71e9c42552d98e6a147436f52d78ca219aa96ac41b0cde4b4e42788c591c22312967c7370dbd20169678804a5a31c040bd834690c7218c967c8ed10954b3600c801101014b2e30280390a3e107a964c6cb0e560c2a963c50b025a0552962c70102f615423edc8cb0fb54b0e0218426a5831a0c35752bf8416082416987830691059634282d282bf1c7c2c2408982ca004c0af40878112003c043467188224afa336c62305060cec03082628b9b19c42e6866c8d674af40ad46ad8d5a1de435952bf8cbe029423152bd826604c410d52bb902e23b446b52b98d1e12b295bc3e505a14a2634784b08ebf07340eb80c1043604c4944475d8eba1dd43af52898476032c01581cd03ae4a2294cc06300551ffe11f92988f6f1edc3ff485f914e217a466c7730d4623fc48088cc90af23b443147a78f4e215a214c40d085143fe329865121fd4ad64768804a563194c958488788ea471a3d7c7af110d22e630a84368f571eac45c52b38c72174c36d48598f56216281fc709207d4ac6461866ea55f1154956c7b310114aae43188ed11854aa6303860922c510a63058428a54f10343048426885314cc21442cd87ca0b32435c40d084d1ece3d9886a8ff723b43fd480791c2201a952c6170c711f4646987d0a54705d40bc802aa54305dc0b9802a89c7037c06d802b09c616142c1865b08c50ffe1ef83fea53f033c16d8106a53b0194131529b9062240447843f187ae0fc26bbc13506111bbe03d807d00551ba637785df0dd12dce94d8d7706da0d545b94d77a53635dc1a98b98a5370d9c1a7836516f94a6609a86c306114a5e0d081a508c94a5694a921f0916483294ac47908e64852948c33506f94a3e11d85e706020992946d28d251e4a448a9528da51a0c741879130a5271dec3ba81a307494a46189911ea51f44cc946d145062e4472548c2dd05ce2a42921d2430d321a548dd5243a37a1a6c921528b80ba4a26030821aa50f0b741738a9ea50b010c21552838082058a940c4050a2a106293fd27f250200bc7ff52819f3e49fe01880351f21) (ReplayFast.packedGroup 6 0x513e38b838ea89b1e7c2e3544b8c1610aaa24c791288f0fc4a22c7432887237441f5441849e0d2410a8164a7d303340fd93e8a87f010c21254198f2e5062a1ec1fb283d50ee2d285c4a8731c642268570a86f0a8c330543580fa031408e5433a5420d22a18c0d7093150be25985c08fab1f54082542d8e561622a15c193038950a606280bf0055509e1278b6ea7b719e49ed54258bbe0c22a11c2db019e507aa10c0410195507e1f893e10209507606e941b853e4adaa0cd3e7282f235435054158cce1e3c2cd81990e2a11343a193f10ae1504e44b87e2a8231f943f8540f8e8623f63f688fca81b067438c838ea817071c9e18104a81306742b85407855a0ad29abc0dd26ad501602c8260a5ff4bfc0e354038c460982a00c22d0b62171a9ffc22d0b914ff62599318a7f706942c353f98c5a111a9fbc21102354fd60cc859327e71c542b853f1907623ea9f7c1af0e56161a9f6c14b03894fae3c18552a7d30e3c14a92b6a7cf08849f2c79707e14f8e06f811ea7c31f4c42253df81ba4ada9eec5b127a14f6e0688496a7b3234435153d788fa40ca46ac84711a94f5611885c4a7a708c42e453d1845a17129e7c86f0f954f3634292b6a7971a3c95b53c98cfa0b129e3c6210c8d4dfe9b3937ea78b182421153c38fa21fa29e0c7af10a14efe38a856ea77b19e434e53a584e6445a9c5c3df08014d7e2c585c4a6a7214c3fb534f90161fe29a6c05500ae086a9a5c20511694d1608286a10fab1f5446a53278c0a4e92990c6830d514c7638a88e0a6270344083530da216181488d530381c20b3297ec685059d4bbe0a086cd06154b7646e87468ebf01043af44e381b2138a181c3e306054b5620292d4a56717f495942d184760b4296cc3e526a54afe11c9320a55f4d9c9c5529fa626442a940c0312639493e30092d8a0cb180496e4d43a49e4192549c47926992426245934a920f00cc9a7490581264aba481c3dd26bd0e8e1f283a292030d4c6a148f585ca2a4a479c3d7264d23be202934491db101498648178caa205a473c7a10d5d23862db92fc91a7083495f48b98f3e4bba454c4071171229e208930282ab00e40aa43f387ae0fca161c3dd05850a6611b8298853b08dc14e429b846e0a6a22cc40908b12276113929e8867101c2194439880e10e2199c3db0665093611a824c849708d412542c587ba0b12160c3dd058111562048454865f0f6c197432d87b60cb21c5c3d907150b1e1ee82c6852f08dc14b42fd84720bf21f7c3d707dd0fb61eb83ec87d70f5c1f5441b880a106a424c0392501105e2028416883f101420f44d58816135221ac407086910de20384368877101c21d44d18816134226cc40b09b1134e20584d28adb16dc2b645718b6e15c224bc5bb092d1fce42487f2908f2124423482f909220ba412c84910491f5642487d4840b22a410247eb91521faa43ac8a910e920ee454889c8fa722a43e9400d9076003241cc83b10711f2641d87c88f8320ec3e0481d907620723d8c8a70f61229645388a490ff229c43f4889914e2222468c8d311a121ce46988729047239c41148dd91ea23ca44cc8f5113120ce47a8832904323d441048b1920222c23dac9010f69225e480889690df24044374831920220c2413c901104d232e46588dc9147232c45148939196224a43ec8e110f9219e4708866911f23bc447487b91de21ea409c8ef102522ae47688aa8f4b23b43d2488191da22023b9c9090ee523fe4818772916b241c3b948b3920a1dca458c8ff0ee5176645885d8915f22bc2ec48ad915a1762455c8ab0bb11fe645a85d88fef22cc2ec42058fee08123fac7f504091fce3fc82048fdf1fcc10247b58fde0812006c7b500191ec63d8800c8f5b1eb400647a98f5200323d2c7a500194eee022852f08550e261ec8388871b0f641c6438f87b20e3a2b7c5b70add12662dd849888a7102422944578812115a228c40908a1135e20584d6880308cc200537584764dd2942c40d25094dee11e937aa6d70f849b5537988264de2984c62d26114d2632a9348a60f104498353118d9a4c4297dc41125f54b2e20292caa5e308b497852c9847e4b2297ac3d925e9491e2089246a5d7101c9754427881a109a961c40d258505961f28164859f0f941674425881a1092215c40d0855108e206842288cf104423344618822118222fc41108bd35de11f8d76868b0f8c1a2434987c60d221a5c3e3069513b620984ec87530f841d443a187c20e82131c23b04c5097e11d825e84cb08ec1324305847e0c12184c23f061113d620984f489df104c277425d84760972223c40f088d0d0e1f18342868f0f8c1a3430d847e0c32183c23f060d0c2e11f830a855b08f41564445881e1112220c40f0881110e207844288c71044231446588221192279c41309e50fee1ef83fa87fb0f7c1fe43f987be0fe294bc411252d11262078448a5db08fc97652d187c64b429dcc043254d19b611d866c8853011421453b78c0e1b9a9dac12100ba09823f0c8e70fc10b4612e82630c4e0b429d9c13702c51fc63f88204a76300e420e53af8bce1b9a400c8e7100120ae473882aa75b017410d52bba5760bea9d5c6850d554ea60378fc8a74f068c0f353a58dba107442988dea74704ac9c253a18fba237a224c0650c5a11229cfc0e501c200aa20ec40508394e762d685c4a737)) (q (ReplayFast.packedGroup 6 0x55161f183df06f1550e1f183e52a83016412e4bd98cf62f62a45c4c5291554fe1dd88f291630f6438b88b0aa7b54f469d83b11a5d54f61da83bb1b3554ee413883ca83f1e5c11382e7283d13a62f3844509d154e611e823b059d13a62748554a8db1b2ca3655378dea0bcc1aa832eaa6b1c5c3a154bb80564e7ca5d55338162087c0e355318c164b0aa97d2b705a60a8c12985f6aa5b1ddc2a9552b8ef21722a94c2310996522aa38c0d728e1549e3bb87830d554a6610d9505253154960d7872b0b09548e06c80db005554869f083f2815b02b40ca81c6aa3f065ca8ec71707194d6e1e5935aaa371bfc1a55519899a1722a8bc3cd07fd545637b81710665544e4158834aa2308742cd940eaa1f20cc47f540f876e503aa86cfb1228209e488354cf876e533aa85d2a30aa54bde04c823d25ed54261b0816b0dea0cca917d22f245a1c3493e522f8e121c3c9174dbf8e2e1c546df550787b21c5c33c88b0a4cf05ec2aa5249a0be2a4c924848b24cd541609f813b0435540e01f8084aa03136c2a654ff82d605b46c454fd8506191aa7cc22529f153ee11685af0b8553e61dd879106ca0fbaa7bc3e306ee22e2a7ac7910e2a163ca2354f387c2068c10d54f18b4e171aa77c68f01d212baa66c1712999537ea6f928ca9a320cc41f54aba956106aa65c71928114cc611393310f2e203441e83f2a8bf06642c6933c8c97087c3c780b128bd192632485db0c954bfe10f87d30fd64bfa9f4c1710dee08144168330a787039412c82d28feb1fd4082535f89b61542078c19707b2087c9af81c101e203dc9bec7ef0fc2063a9afc7e70fc61f843da80f5031d1006200848f1bb14d16027824c99531a3ca684c87842a0d2a436c7a30b89123e1e693328803353c2008de715c2380c61384bb0cce02c42cd878f043e503c6d18ca905be321c672829f279637c40688679282a37fc39581af07524bb42c4844b091e125c437886c99532b84613821f1c061e3c6f380b10cce12eca2f8ce5053e4f2c9a28df0990f379c33380b10f1e166c10f940f1b460b9416f8c8719ca0a7c12794b527960b3c166834d1be21dfc344821101c22e64a0a83a908c605246ff82f10b0e072c2d187e71bea208c36c83268803353c654840114fe2bf49af94ed15a14d7e2cd86670f1e1c5c0cb874311f61fac5318dc3829208740e24401a9da1002606c7150e852f6616f86a0880332a43d18bd926be1e8c2e283df1a9e10041a6878f0e5e370c6228c19181a199c38b82f30e8623dc478882310624bd462d85a30dd2315436c94ca9b871e3c10f937d0cce02c4a078b8b0292072c3f588fb0e861d1ca6186d90b46370a9becbb51b1e36ec0a482f30e2e065c1c68c7da97e07125eccca90f464d7c1ef8d4f08020ddc5ec8c7d05ca36ec60c8b8b097602c410f814900de04249e181ca98fb0b943c7871718fa311459c84bb0cce088c037874311f623c447c87d31062234408386a1019e19cc9f48bee98fb0b941ef8401069a1e3c6a7821f032e4ff463e937d176a533e333940e98fb087c0a4806f038a1f9c3f487e10fa2533c0c74bd98f1e327c5ec8c7d043e199c058940e9953353c5918c5f1cc232a46e494ed87864cca654c59b0162087c1ef81970e2e071c3f387e30fd21f8441887d1071a0bcc6cb8401069a0ddc5e58ca9029201bc0c781ff263212cc08052c986164b243668584a9d71df437d870126da1612a74c03d0101539e0b98342a9cb067c0ab81e8a9c70bcc97a54e185e60e32a6dc17129b5537e09a8304a9bb05ec2a954db8b720f6437b82f3066220be4178772a9b303440678d06a9af0b4c128825906fd53569cf82d2a9a719cc9f454d181d20b4aa67c1ff020d533637b8330a99731546a78b3901120534851832705ca0b7c5ec8bef296e522460682f31831532600d815aa98f1b640a790da90ef1fcc43b54c58352086aa61c7170e2a371aa5bc37726021ddc3bc94b6a98323f40e354bf8fd620daa07c1970e2e503c0e354bd91fa1d02a5dc2a1256d52e641d8836a96b093c16782cd0f0652d2a5bc24f05a652d610a8348a967136c962548987865222a58c29f279703a49e554af816a1f263e48854a95b0a7402787b1101150ae0a3942aa95718e4a54c7ab10995136116944ca8df0f84a3754a7807a4d3401554a584220482a51c03f08494f8e11893e2a943133c29d45459076066438a82050a8a15baa4fc7e5038d527609a8160a937036408f5499835e0e9282ed05d2385525e118879b0b9152562ee85ed0dd5521615294848ae320ec2b8549387e252460e3948f8fd62112a46c0d102094d1633c80d12689517e333945ea8031e6ca00548b8f3e1722a44d457053e0ffc103820b28a5521e3bf941aa90b0bfc01553dd8f364f720d0c19f03421bbaa41c1a72851520614a944f832e513aa3fc19f034200aaa27c3b7289d4ca611793288feb1f443fa4871913221c2a3ec7770efa1d6aa3dc79b0e421d6aa3cc29f056151de23991caa8eb1be43c45473889a51c633e8496a8df1c941d2946d8d8e1e22a35c7a107fd51a633e82c2a52f4a5c258545583465152a33c05b0101519632e82aca8c71ca41d354618e3e16943ad545f819e19ec9a2545d832e0ebc0e3545b877a1e441f85459819e0b6c0825457853e1dd43bc83a70422506aa2ac29f28a7506ca28c77f074d) (q (ReplayFast.packedGroup 6 0x3b3e2f682ac8f7b3bfc78183e307ca4d8414282672b1e3c1c74e8ecf0066061474c87bd0fb63c44aa583111e6d3c46095812d1df655d478843c19dfe0f8c1f2936104ce0a14ac783c11e0618147838e9d1d9e00cc0c2851f1d3220e6987841c87833bfc78183e307ca188c132801b00320124007936104ce0a0c1428f751ed2181474e8033083a3db442a80ed10720f047c6cef701ee3b0a1e0c6d107c20f8c06581b303be537c7808ef71e2a0fa439c83c09eeb18141f183e50c46099400d80190092003c9b08267050a3da47ba81e1019603b474e8f6d80663db27bac6051dee3a74761803301ee3db620e930f00e53da627b81609dff0f8c1f2936105063bfa7a6c655269e4d22785c7c100e92016402841a85ef0bd417b8f190bfe3c0a17bc2f505ee3c9a778c1e302b93b0617382df19b9158e1f183df16de158a755c51f27453a6602880749aaf554469d470b8bda1b9a2b1c37d1dfd0be6007801b02c10bde78182f92b1e158c7838f1f1e32185435c8239080a0f841f183e50e163a7402880331aae099c12e825f003217941568ef10ca60bdc3fb8f0b10be3b042314d578c2a08e42028d571e163a6477886531d561fda385c7870ef6550c14086ab1dee3bfc34b870b1c75158e17c8f192b1e3c1c77d8f1f2aea185420283e107c60f9478886b70a0e158c13285e50bce0c340108135055a3b3c7788039046e194c9a9841c8ac710141f083e307ca012400c801b00b20c3474e85ed120e0ab44258ef1046e158a17cc2f91e6f3bec1f083e307ca3ba618383050bce006c13242f985f23c62772c09905593b5e0f282b29d83124421b4639811a02d217cc6392b1e0f8c1f28f031d3a3c1c7918f1f2a86016430a82671dee099434b85e70c6e22dc45d88c505f23c2c75dc47125ad0be620282391d323bc432988ab05f219aa31cc2392b1e0f841f183e50c72099c12e825f1e063c1c7918f1f009200642f285e70c1e101401982ad1de2194c17b8f0b08c6124445487a710b2212c45688ed05f31aec75d8f1085ef194c202823907c20f8c23880930836212c45587a505f20bdc6b74639ab1e3c8c7838f031e3e355c31c8f0a9aaf00cc30a805108e2106c4258855109a1e9c3e08d568c7300cc30a8051080e08e474c8ef10ca63aac45f87f70c721ad435d8f111d76106c42588550f4e1f0421c855b00e93aee1f183e5090e122c78a8ec30a4615cc04d84f308ca006c759c5e504c93aae019861500a2217c3df8853087201d42ac841c9d330f841f28e978cbe02941564d578f5610e403a855b0c71158e30a84071aad0bd679385630bf2182430583e507c6176c12f826500b20f842ee80190bbe006c1868049001e0bd42124d578f4e22ac45486550ca612442318f7485eb563c6ab8785042e154c1338f0705ea3c643848f2285eb0f841f18e31141a36bc6c185431e32101c1f083e5055a185431c88b70f4e22a424884631d2e3d347c68f3705ea194c4554e978c2a18e445e88cb1e223c2c78f8efb0a52148423a95591dd1355e3c282170aa6355c74b8f69166a3db274bc77b041a3834772852f0b89355e7608ebb166b1c2470945639e4e563c10b87852b22355c2a98ed71d66109c961886b007e3aac74c8e97166a158a759c7852b1e085c2a983e307ca10ac0078013008a00fc1328e991d56179c9b48eb30a8613fc7244ed79e4e0f8c1f28ed6ab43195422a4d57ab223c9cad08d56ab4b2ed4aced59d1b1d568e009842aab43563c21384231e0e3b96106877b0a862e6c0c38ee50a421712acfc5e508c556761ac959786c2379a76bc62304ca003c4354d57ab221e14793958f042e154c5d783e107c60f946ab818b031a3b5c215800f002609942f3830c9aaf0f8cac887851e4e563c10b85531b120f846da8baf0316061c0c68ed7085601146ab4ed78f0a3c9cac782170aa62ebcacb8e569aaf355c1798ed6ab2f0f8c3c28f272b1e085c2a98d8907be37843bd820d0f2a5424413883d273a4bc41f78e59077a30faac8cf2708465644435559382560c64aac93a1a7424a02aacc5fd0632564a9b2c4390ba6135275bc7af10b93a962fe870926c92cd60c495591d49158e75d80350152158c0dd8eb70a5a14847608eb30e12150c5e345639d76083410985631d66148429381e92b2e3b022b1c4f7041a084c2a1812d166a05440f487d90a5a223c76087090ac5566e2dd80d70409566642c87a8ab2f1c2459c5595830e01d2ac8c3e307ca003c0088045007e010c13285e50c463b0c76795911d39564e35c9578ab2356442328f0b08ee3c6478a852d2b255646ac88f192b273c8c0c38709174d56463c082130a4e14b42c2558f87c60f94ac6c62d00ca0992ac5c609084d562604095878032032aac2d48f0389560e30a8432ab0315cc97d557f80b6111aabec0930caa115aabdc08f017155e638485170db955de305852d250955d61f083e32ae70504366830caae31824aa4556f8c124a12ab6cd4105b632f2ab5c6c3060d55a61d78d38aacf14c40f08088aacb00840b055638ca64252ab0c6c12abf181c375555d83c24a0aaadcbf717ea0ec460245d18ba218d2aacc3df07c60df2aabc61500a210e2aaac621088d554e35d812f09a9554665882dd1a99553e295954d826e0582aa5c51502a53c9e1f183df06fa2dbc7935549807e21aaaa3c6c126f1) (ReplayFast.packedGroup 6 0x135c445880b085e0e141c88fab011a0a5c7d693cb057e3ea4253c335251e0c22217c30507aa0ce419b83f507ee086c253878885fb00fc0228f9f0f5a0c7c7d883211f6645b409686b7005a004c007840b011e183c44588850f5e20744338fc30c0219443fc842f046a08dc7d48fab066a0bf4182442f8922003421785d88c1f00fc0228f9f0f5a0c847d9916d025a1adc27b80130816135446088a90a863ea42f3860f1f6e08d41858621070a0e447e08fab0bfa3d323d6c03f008a3e7c09686b709ee00440078fc30f5a22243d984d709aa159c2a084651f721fe42a1849121f51eb601f8fc30c0201147cf812d0d6e13dc0168011001e102c46f924f1f7e42547e091651f721eb426a88a90a8618847db47ad88f2194404788850f5e219c3fc849113e61eb43fb842f8c1e10bc86f51658b46119284ac5fd2af1230601f80451f3e04b427b84d51152150c3168fb6915f014c12544318c464d72123c03f008a091c0968f9e848f00fc0228f9f202a43f412385e50d6e13dc210803f005a102c218823906323ee404788a911161ebc44087df103a003446b815305f60624aac8fb11f8222bc3008fc2915f179432685d9049253f47d44431807e10c47e143e9811e11dc1f448a989ee00fc00788af09a910c6218802d0c0223042f6803f00263eac7d788a91f6510c60468237005a18042f6864d0d6e13dc01f8013001e10c47d742478bda193435b84f7007e01140168013001e197c1238f9f1f863eac0968601046e0234218c43121294526419838c848f003c009802d008a00fc27b91650cbe179432686b708163e7c7e18fab1f5e04b43008237011a10c414d82bd115e135444587af103a00342ec82fb048e0cac1328fa8915f15042a1914888631794326840b1012201c44487b1115e13542a08431229145968b2916d9f5e0c647cf51658cbe17b42f286b708160c2c18483851f3e3f0c7d5812d063e08dc04695631f62202419a88890f623ea426a80530a8245262238fb6a1fb00fc7e25095a12a0e1418545d58baa135a3edc62108891f1e3ed87c6a1f7110c7db50df888a3eda17ec38507223ebc18c82fca02b10842114ec38e12157a510c6db0cce18ca4ffc5e504c1199632f84648843010c01f80450c161084304843709fe19922e8c5d10cd102d604784790169199627e908e886f00449a486651f3e3ffc21b908c91530e4418544378bba537c8479085086e42049679551210510de35b8e0b08f2420c23284630ace124421b885d0f5e150c26847f9811e19449d146658bbe17742fc802d00260044007812d2a961adc3328fc31f2223047d987f91116220440588d72b120c647d7830b070a0e44ab18faa8ff3135c2b384652aa23ee2332c5df0bf2176c80a86650d6e04b42fc87f913fe0c64ac788a893ff537c2ee912713fe220c42c8e0b08f24494231849b0922448c21bc61500a210da22ac65108a927fe26b856708ca554489248a991be56223fcc6b7225e0c643fc88df2af11fe6096958e8ccb176c332826704f609cc3fc914326ba43ca3fcc6b7025a177c2ee85f90bb62304a12830b04e609ec3fc88a891830c8476181b911be1f7496348a9881622a4404888909aa135c2a08567088e119451048a9a1be0cd4a8647f980a2382c23c87f908ca118c2b3849109ae3adc45447f9a2720cd487646658bb617e435b812d0bbe17742058d4906420c7c184830b21f6218444588c109aa135c2a08567088e1194510861500a210dc31b89ff1c1611343fc866522ed28861c29137229245b48b28335072211e487590fd1442185c7a650fb870a0cac40587b7203a437c19a91432266558c1c890faa1bf0e14879956321ce0e4486f55898d6e55e280ad0152b11563e3ee9280a02b102c35b90151a914d7619a8262a68b1c843ac501d8c2e4d1280ac321063e0c24185902b203a406c19583350722404c80a82350c2e09cc027865326b95626ac4901986324062ac4d58904f2405aac4c6b7025a061c0a987d70fb222043dd84d50a82111c74c9020aa97552c8165575898e1112aa5d1911f8a0044aa5555188f2382aaa5d4df025a1774705918308f245e42328463259e159c248916f0a8601444548eb709a5537e2428e0aa74711e422a5353866a0c229a7c6671c4d4d268458b9f030e3f0296bc48b0835499e3809266a59f17742ed849b088a3e3600c84629eeb0a940d583a09ed315cc9bc4f378442524a793c12f0d76135a45ad59b11693c8e16f824a91d7211c4754f1f8f2a0fca78ac48711dd3c4624d809b0ae61182783c5dd0bda1b92781c7b710a93c0601d95889dff004c01080ca9df7107c969866a9def00841824ec38a161adc9674b4d8bda0c1a3dec65320c90fa62b484568783185431b430f85be0b9c5a642f78d824da217acf2707c60f9417a82f726c20a1477f83c10f7a3c0c18780331d390c3e1f183e50c46099400d8019001e4d8414283df1dee3c8c3ff8efb1d863c0418783e91e0e3c4407680cb03c23c546e64f1187c60f949b082850c46099474e804904ce01cc3e088551e223cdc47686031e3d3cde1f183e50c46099400d800f018e3c54298815c9e2b3c542438f1e9e230f7c5534f079dee0fa474e8219041a0f7c08c8f8d15a93b0e1f187ff1df63a741f08219041a056c0ef81e302323e347618f1509122aac56482f31575)))) (q (q (ReplayFast.packedGroup 6 0x5a1e107834a8f7705acae847a980e61eec3d448e391ba238ab19c78f2c655a162d28586ad070a34127968186fa0a4ab0ad615078159fe6a294151a9559f609e821aa5bb4b7441f567b8ce24a5694a904b208611c48225679851a59de127837caceb181c3048ff2ace7186c21d567188e223bab37c17b069159b600d8080915f186c457566b84121722b34c221077a23cab33c2310231599644c883eacc705240c75661a44a044c7f4565f8ef21712a95c2312a5507ceb2c81c9839207cc0e556598daa1e3c3f387eb11ca23ec9ac87470ece5962b2ec4b30b911ec60fc81c4832b064c0ca87b0acb720acae856598d2e1c42b2bc6d5029242f2125c61b04954c2e224930b0599595622280e50599594e000841aaca32e6c6e683731c25593e0d386ee84d309dc13490f0a32f465cb278a5106aa294ab27c36106da2a8a8cbcac11a9e0d4c5314fe780c2098a7e3d1971fce09b47e3519784f209ac8cb564d84ea09a47d4564b863241d28b7d16f21020c6489156498b4621b2b23d2ef0695591601f8080a2ef4584815847322ed590e6379641967e05245e955fdabfa458423f902aa31706bc1d440bb817645dc8b0846f231558fe0328260ac7b3ea41368fc0a2db013cb064fc5a2da3f12a9dc795044a54eab09c77f0ef2584aa6fc6d524d5209636a94de880310047494773904a1dcab1dc393061558e6532855d162558de26d8534ac6b053c85556338e2e536ab18c01100320212b17c6f502d64d2ab16c66d043558ae02c8057069558a623892d4ac4f11c44765625abca022242fc7fd10be4baab0fd6250d32587ab12d18d0d364602b11c479092d588625080650889587e34b917eac3b01447b6553baa1254ec1f7561b80623ed2b03c1e3011123a6b0388e8a2bb4574b0cc2150231585e42281490fd6072ab0ad36300e5584e2d68756ac2308bc9805173aa0a13d28aec5dd0bb61e1cafd811912ce037434840bb8176457423a9156817711c42439172816f02ec00180b6ac1b00ccb06560f80b61f6ab06c0732c174c3c476560981ba0b32b03c8d10d3958167018d4106da2e5ab01c6d51cc158061658690abff57fc8ab8479203d57fe2458471204557f623e8485203d57ee1038211023149ae931926b08e641c2afcc139061157de24e9246a64f00e428f86b9264d57d602d844485fb0bf420d55f3806e1ecaaf8c229023157be09582fa8c6f013c4258855109a1fec3e087ab0c6d57b62ef85db066a4d7400d830c8ebf08ec3af44e38422138a2b8c7910ae152ae2ff94aaa97754e4a5d552fa6a254ba9f4c5b927d1535e07294d6860717cc18152d58c064b52a7ec60129f9524e01b94928f6711c43d9464b8976192aa11c2272845531e2cc94c6a57f0c6495f55eb8a2657629a4c037269157a62ff93b0a5770c6495d559b87ba566a998c2e7266151ce06b9472a8ab0f24a2a5439833a50e2a2cc22728b1579e3d09300a03b09cc80e551f876e547aa78c22d29e1516e110945aabcb1e6c9ce4909880a2422483c405120d205e11b881691730f7c45c55478a56551aaf1c2070422047aaf0c4b701a2089c47993e10201577e2ff88ecabbb543413b8fc0abb7145420e55d98c0a1072aebc57308c9575695e8162a9bb1c04a6e55d38c3a187c3c455178456545aae8c6f50661573e1e488a9853e22a2ae6c5a72899572e04c8095256d57260108013022a077406555c7834a1612ae2c22d0b851b3e3c1877f0d9e4e3aae1c5e90bc2190aae0c063088556fe107820903d113a600d817509d156f63128444ab77017c10d55b984ea09ec88b55b78c2e092aadad46d0615259e06f821a92cb25944b385f6ab6708841138225149556c659c814d18a92e56ad895b31a7e05245ca55b3829e052c5b055b1965a2fdc0a68c20ab5f0bcc19355ad879e4ca2ad5c6870bed56a63bf84acab4f034425c8679093121b6119886ca9eb1de43bf87568ae3163c38a8c0d29ea23ec0f98570a8bb0884a2e53a3a74613ba17dc6b905f5568e2a195528bab1b0427a456980b202021f4c5690baa0fa2ac8c00108395566305852d08554aee09586b9257655629adc29f26b54a163059284ab1f00ec04c92e4ab13142c36e47d98f761f62abcc55b1a9d558e14093749df71b7477d8634aaa313f473f46638e121b6a319c6630c65552e3f68772a9fb1cd436d54df8dae3a12a54c02102b51f2609a815a8173107c3e480b8a92711cc20d54698f92106a376c7550dd921de43b8496a88f0164042543d8d86509609a830aa7f30cd43ff53f78f4e220426a84d30ba6113421953d98c1655229d1c5df2b454d26239841e9bef37dc74282dd1a1d4c46361830a9f7f0b9c7df52c7a8861cfa947c34b06f9493e36186e6a2cb035ca3450fda686054287dc56121bf223c426509587a61d6a7dfc7970cf2089c25c8fb79f560fca7d9c7192a1e538a7d5d3d910853d36a2187409e470cac1bf4efb919622f274ec413262118de31b8f2300e527ce02d84429183166c25d80b1043e1e3c1de82e7287a524a454c72b035e0e9a40ec5cb0839202e3c88715288d1ece32887ad8c063bea307c23b051510be03293f885fb52a431b4297840e4fda123c03f008a3e7c87e9015048e1eb418f8fb106423ecc8b6812d1d3a1adc27b80130022003c267853905fa3ee423184650ace15ec2d585790b52) (ReplayFast.packedGroup 6 0xf541579771051a0a4c2f8929106fa0ea412a9482af5b300c6a083bd1ad958ce70283bf18492dae5b585a32d7e5a5cbc096331a9d5e062ae855b1c455afe5cf8ba10aae2e9a5b5cb6b2d7e5eb42ad9780af5b38b47068e2f1c663864a0a8c3096d72daca6d8ba6af53131ca9497a8af57196415657a98f0e1dfc3bc828d26e65dda8aec77922ba4f4abd3c6072dfd5e9630496feaf370044a0357918452031c08c515d898e1de48ae93d4aef318942205619841258620bbc0db02ee019a8aed5292e265da4bd295bd2b5a45745b794dd0b5a5df4bbc97859a9e0d94bb5d79b17954576a9497252e265da4bd295bd0b1656b43c3878322ba02a4063810d022a0a3414985a50b5a5d7419d968d04360644bbe97792ed6353cbc29490aecf176cbb3515daa525c94b8997692f4a56f42c595ad0efe1de43c182310b4a4f742d6915d2d1a1bac3ac83ab07965df4bbc976b0442353c6e39791038a1f9441f97290f2e5a5c5e557a5ab5a036cbd096812f47007400c800f04aa4a8403357a18c4a5882bcfd7710cb20aca686cdf505ba34325b5cb7116ce2db45b28b6b282a2caabced76b184d5e6e5cc82dd16b15e66bc18c1caf2f2e3c16e8b4eaf2b2dfc1798b8cad7f32c4b5f8d44af2708841128b3705ba2ca2bc8cd4f2ed65a6eb4d814f17855b3e36b96cf17895bbe1b9836716da0b745a3528f8f065bcc2a996ef2b7a01949478288af1f05b40b58d7caa175bc4a8554db97522e845c194db16e95e361d683b90776306ab8ec2092e395e2e1b9836716c55e2611e82b4aee31a44bb49770aedb5db46ec57878f2a5e163cb8e3aaf0730d416e8be2af0358cc71d5779aef2155cbbfce2705ba33b2bbecdd31bb2155c6e8577b9c220b7467457799c5e0b7467757778d22196415a577587725ca4bb9d48f03955dc6313828caedf33d416e8e3aaedb0b7467a576b97de0b7462f57698f0e1dfc3bc95d32dfe5d9e2ee86909b8f06640cb8dc6aecb1b8ca7a57638c065832bb0c22107725ca4a4781c0a92308841dc94912e515c4e2f49712aebf5d7c16e8bf187720eec5f8575f87720eec630575d8f0e1dfc3bc9750aeb70ea41ea57158cae118ab7bc2212ded0a461489714aeb31e1c04bc097012a086ababc00f002203aabaac13d07260c12ba9c05f0889533617994ccaea34dcc13242918c3a189c148574f86160d2aba6c5f509e5529610394a4ae97195c923574984820b1ab8dc55d1a1524a6104971a924f1a0434187830aba156c494892715d25c84575499989ce1b3a4cbc6810d061e0c4cb8999271e157465b96f50ab632e2689c55b1a255d1eb908cee998f332cb8f8cc6ae8b06641025513aa260e22b8fc7150b260664b8f57438b5a33b2ba0c55d161d5cfe2ae8df2ae7b0df4148573b8ef24bc2b9cc55d1ba1378e2c98de2ae6f4bc4b4b56339c7e36bc6c196331c6156be2cd8e128ee738746d68e3d1b0216ec1ec87172b5e1e343b954db8e2e1e34a6d44e18b461384a9257358b5a21b2b99c14b18e55cc637a88e8ae5f16ec4584abd8aba2af24e2c95106c2271248ec91d06c22432b96c3b928bd5cae43a8844ae5308841dc83eeae4f08ec14456af82d656bc17996af103d5c962f385ed0d215c8e46e9358913316eca1c871911315c86b7a938eae3f071447ec8fd26b1424615f9090acb707140e0848308ee51c23f7d65b0fdd5c7610a8120ae37085408f43018efe1e0c180970fae1e0d2ab8cc3b301e1137626e8550ae2f081c1ff56cb8b325b2ab8ac265052123a63c986d50cce23a438857138bde1a42b88c19707664cf2b87c20f07515c363708756ae1708ec11f8344ae130d2cb83d2ef2589226644c88feae0b187432257038b325c06a8f83b7032e31f2b7fc61d0c855bf61bb9610ab571a2cad556fb9082208c19356f9a1aa13ec86356f78b2e1e4c3698667077a1d1ca2183eea023053c0589010adeb1374b79c5510a9a05e422256f18826103c2a656ef847e104c36685f6a96f0ddca5b96ed849e234ab75c03b01095ba638c819d0add5b9e11e823b2c115b963aa86e8adc7137496255ddabba09d4a8654a1828a5282b70c3b10e2e1b4c3a056df81d6086a3b9c6f50ee55b764789358adb70d9c5a356d986ca353ab46c5532d1a1532b6bce3f1c561b5c6a856d59cca1b5c6ae56d3a87221c64389472ada305345eb56cf8da61b545b456cd8e2a0664b65c7412d9323f40e2523b889a48eab63c6d91a9d5afe1ee8d471a46352c5fc85bb01ae05acb5f56c590661fc2b61c71707155b064158330ad7f11340cc821d10ed5af6549905ead771e34a7c83bb0daa4b72b10d6212bea0a32a02c48508d611f4926924720b54ed6a0293b4ad7309e413590f0ad6f157456c55e181620ef4af056b58dc6584ab59c14b039120be2dd816b0dea20ba7d9c5b71f655abe41396aead63006c07556af90620cb415f838aad5b05ec1a556ab81620402b54d6ab2d52300ab55c1490296359ab54c14d18a55a9e0b680f0905f0bcc38b878d105e57427d9c3db1f655a96127828a97e72fcc0a58d26ad47422cb4e918ead43460c8428319224d5a7e02d84aaad3b0c6489648af90be22ba37bc3db0dee20bca8a569b829256c2b4cc2070b095a5e71d96958aba389ab49c5ad0a7d5a463f281c8ad1f0df4145568d82ea13cab45c42d29b95a268bf82791f75)) (q (ReplayFast.packedGroup 6 0xb6cb6d5713828213cab62c5a50ead381670296c515c20db452b56c586ca0d9c5314e059a9e2a9c1b98a509a3718743b9950f0c821a947028d1b2d8a2e3c696c6830f0634b42ae97432e25346e16d8d1b2f262d3a702caf1124e2962612d37117952f8661282df17c1339e70282df19cd5e5e16d8b4eaf2734b42ae970cae07166ca99567380a659caad8c03b01012f3ead88b3917862f3c5c5821f05e65c0abb6c6d50dae2c4a99ac3cf26695dae2d7944cae8f5d1c1dd83bd14d15d1e54083b9156d27be4f782db1351254610385c69293254416d8948ae87267c16d89e099bb157466e57378f2a1e4c56f572192760b74491556dae422a3a657d56d05ce0b7c6575721956a0b745534b498ef22d24b9086a527fd5c863bc8b492a2e4dc43bc8b492a2e4a1a947caa105ba2c925a4cb490d4a4c6494797212e632d3cb92c2db171d5c869478b490d4a4c6434186410c3a1e0cb62855d0ab65c3416d89e12e27277c6e897211ba55c363418783133e2674ba38cecad8b4c64b3eccf505b63762947c77314b22d243208773124e1de45a486a50b92082498c86830cfe1904143861d0ee64a3c6968b1896930d3431780a90ee619cca8783e706ee4ccc119886d26320eac1e183cf0b1612ccb62967d149e2d245c48bcd166e2db40cb8717043e23f40e34b4985be2d445ad8b492e622d1ab3ec58b0ee6088cb3e84011a9a5a5c61a8e3d0b460524b8f8e34acfb088c259834d0c5e19cc16f967d0f26533c6618cf72e6233a2b3ecbef19aa347cb3e8d00a99f2f6c6598cad299e32fab62c4b30c5e19ccb628a4f14c2294452d8a532e62299262fc6d518bd5b1657796c50f2629c45798ae5158e0874a6756c594fe2b445938afd043a59f63c794ceaa1f4a1c9b8d67d2a1d4a1e3b98bca9c072b642ab8ada97972b545e58aee9bf3337c54dce031535344616e8ad699bf337c16f82db1bf1337e66f82e71a21380e56d82dd162d346e16d8cf497332e6416d8b5897970b7454a4b2396462f2c70182db1a352f2e943937096475b145914b5796f60b7c5a44a4f97962d6416f8a62861f2d5c1878a5705ba293ab7ecadf156a5ca453e4b57972e298416d8b56addf29645d282df169d5b169438ae0ad5f0acc1ff8099040e5bbab3ec2e705be3362b27c1370a6958ee00a8023019558161b68d3aab0f003cac3550f99e60b6c6eb54df8efe1de4b8653938f0e0ad4149828d06fa0cec9c9821a8ee754a43b95393872e5ec29bec6410d5945764e2835b129939ee08982b49cf30bccb804def93de0d644e64dc98f0e1e0c1a5821b16d658ea6b0c3b31b35317e0a487172d5d2dae3c387b1827259f23b9cb6b00fa1de433997a10f624c94a8b822f2c225bf4ad683c3050e0ad414a93931d2e5eac10a802122ba0c143b997bb2e4a5d9caa486e7174a2e9c3c98c5f2d461a5c5d494df1735317e5958b5d16e22d7c5b383db0dea513c38b85bb2a1d1dce1178779264a0f0c15a939302ce58441a683ab2b5a545c03486732f765c94bb395490dce37bc62f8d611b921b543b98149186937266308d1d1cf64df46e54d61997a300c6b08d2b1ada593c69b4c5f9a9e317c68d8dc926fa39e26f7d7bb056a5eac01083051d2e0a546f796052d461a5c84681491856537c61c56059a8e32c46978d5117f216ec06b83dd032e513c10e96c49bdf353cb518697211a052461b47b19bde2e946f796050f615a6e08793d2ac0b1de4b9b509587920ada6f7d7970f625e84bdd972516d601ecade87790f065db49ea92f10b4e5a34bc045b18efe1de42d890948f631ec4b0287b12f422dac6f797bb046201f415a82bb2e264e4a6f7ce3b2f7601a40b38def1749029e15280a69bdf5d9cb9297432f7e0eac1e5969b1b4235046718c251bde4df61ec8197043a05242dd937cae8724146eb969baf265e7c4208d4d0fc2598cbcc564f87ba08740cb878d2f5d1ec6bd097bb2f7a5e5cbdc97a12f765c94bb397bf079608c43d882b527271e1cbd597b127251ec65b597a102ce1ec4bdc97bb2e4a5d9cbdf83cb00d25eb41be817b2f32355c6e98d9b19b2373c10e8197029216e41ec937d81ae4df23d8d7972f721ec416e87790aba5d0c9ea4dfb8356593a3d8d7a12f765d9cb928b6b00f656f4034976b2f3a5a6cbdc97bf07560f2cbde821d0ef21e0c3d88ce51be2368c1ee85bb01ae065c9be816702da154c6fd57bf8efe1de43ac875b0b5a1baabdec34d2f5b0ad432c97acaf732dacbd097bb00fa0aec1ea9713ae265e243c182b50cb20a941c897b92f595eee11880df098e047abdcc28106fa4a841a547b1843a5edc42088450fc21fac9ea818f0b161ec2bdbc79707dd5ed61a397b385020d2abd8c0a12f555ebe38b86f50b7622d2bd6d7690d22189c14557a982264c62bd0cb6b022654aabcfc79507dd0cb60b5832caef75dec6e65785a4821a5c91f5771adde0cd4146575f88e6431ab4dcd4f2ed60524bce512fa322423418c912eac671b0c1844905af5a5d7cb194387870e2412ad8d69b2b61019e06d8066addf1dfc15783a52f555816b0296ef2f09520e030975c96d71de49e9952916d6131cbb44b6b8ef22dac9ea515d8f0e1aca5b5c4b322ba54a43bc86730f065ea406380c5017e131cbd09483264a5844b7e83c307560d34bb885f12a162daaa41d15d2a525e7cb8980c70efe) (q (ReplayFast.packedGroup 6 0x21143f593990b1629eebc98a6f81761de4a6e85c10c4a1284bbb4a65861e2c8c1e58a6507962c8c16e97d70aba2a62532d7d72d6d29863b9830f2f9e2c8c100928f2ada298453e89050aba0524587971f0ab62c74a598a9a94c35f3c3c18a5502920efcb8f855b153605ec5308add0aba4d7c56c4a61a6e2344252ad79914dd294e418948088032a44562420181761dcc3398bcb0756543c1e183cf14a6100452a97bd16ae0f6c37a835514c22cdc5c48bcd05e61c5c3c6820094c30b7c5948b4b16b60bcc38b951f10da20c42c596dc94ab088c52a8a611a56302c6cc81490daa5c7c6ca964901121ba46c990111b19298611182df17ba32ac6608ccb02920db40cb8cc72c9233142cc96592679295633983db06c21bd452a8a6114ca318460b878d11670bcc38b87bb105220ac41988b303fa0e32532c2230292293c6e5855d2e3e3704b248dc4949f05240b58361149d29866018cbd1a6e35b40cb97710fc65c0c6ad4a558dea19cc3c982df14aa2f6c5ef855d17ce59247d98bea94ab0b7c1b0822314aa157453081492e3e21b42c59659038a065c66885a319a5298616f8793044621b42c58cb30162533a52ac16b06c232fc66b8149149f0bcc0cb97190f761dac8a488288803293c2008d1b1b2d10066a783e714aa0b7c119840094ab05ac1a98cd517de347c17981492a3e5c6441a876f2d81294e33991972e0229ec5308a531496294452a8a650f260f6c37a82f30e2e0806a8f8835106620ac47f82012ba129eeb808a7b14d62a8c561821d02925c7c55f9649157929eeb80919714f62ad453e8a9d159e317c5924a7b8ce65c0437a91970f2615744369639151e29a453b8a6d0b463ecc53d4a8f8b16087454781492cb25c7c0e281971596168c5664a8f8f262a3c552977111e22aacbbac6672a6958e637a8ab72c722b4c2d18fb316415c065278d4f158229fc5688b27043a0524b805771904e20c4a8482bf289d4dc633382dd2d76166c5334bcba6664dc45e55617841217125e5c77326662f2a943c30500365eba904c3b3076a30a265cc58f2da52d262c585af0e821c5c66840bb81761de4bec8773250e02ec33f8b49045a32e490493fb9dca0aca904c7870346585c9a695b0a40b169c9fd5203a40648242389204ac2f0a4cbe182112ee132e63bc80bb2a2e2d24a4140bba50e2d243b980bb29ee5f425f4c03b01950a461df971e817702ec5c78b490ee6561c7808291250e1a0cade80bb1bc637620e5c55b1ba502ee05d82db169e02ec16d92871692072c3b995870d063c04ade82911972309c2ad94dd17d132e616d82270cfe1a0c92380a90efe1de467a87952db632e40a48b532ec2162c0c88199032e1d6c2c383cb19a532e62ad94dd19712d4e0a497748397072c5a98b8e83972d4c943868301761dcc0e58b492b0e3c04ade8de3052157862cd8dcc9bc7156ca6e8dd296a74a1c34180bb0ee6072cac38b4901520b6c3ca96db1bc62d4c5948b4716b62d44034859b052252440c897de9bc719fc341924701521dfc5f8cbe30f2a089c658814917e25d842c581910332161c6784bf197e2585cb9441cb8152309cbdf8b991c0e353c10f81490b360efc0e587e5107e53e46ec4b5385b62ca45ad8b512bc22d4a52fcde31bd102eebee87732b0e2d24bd692870d5a381433f95f70d061dfc3bc8f010522297c3ab95312fc602ec52d57e3ab0e56f4bacd4dd1c07156c5754a5fab0e1a0cade86ad1e0202a42c585ad0b4a16fca6e8e030f2a5d645258a5114be0664a485759ab0e1a0c05497e12eb2064455487952922157453b57e185260cec14657598f0e5d64b6f57dd8ee62bc2a6fc5ad2d6a537c9c757ad8ee6381494386830cfe02a43bf92472f5a5f7452b8a4b14ca296c52887952b665d1cbcf859b108a52443f581910332072c52f814f0b0e168c52e57dd8ee6561c5a487792fba17141038f0105225f7e5a4877f05260a34bb89291055e5d6abb8c29305660264bb857dd8b161dcc5a48f0105261dccac38b491e020a44be780a92f5a38143bf97df055e0f5414692912fba0ea2befc0a92f9e5f6c15997712fbb064456a97472f3e21143f581c714e15f6e04c82b285230df414857ad94fe2bf45318ae1164e353cbb9c21d02920efc2cd977329f134466888a96a50f1dcc3bc92872a2e0c3c59197db0aba4bc476097ad1be55f6e94387730ef25f2ea8b830f2f962c8abecc1e527a15f2e2ae92f12f95520e1be9482afaf1dfc3bc85ad0eb55f4ebe98df2af9f089410e8a6ea50f1dcc5a492872b0e4e2c1bb97ceafab0d349c55287a6e24a1a68ecce705b63472be9c2db1a15337617382df19b94a1e943877327160ddc5a497d1ab0e5f3ebae8f0105195f3610e8e79829239e2be5d7cb15b1488e9118709244d5f2e58782dd15315f261e79332ae030bcc436858b2e015f16be28292af8f32b41d88cbeaf8b0a2c02c95b0af870304be181a303a65eac15957c3851a0cec06087872ee2086c0ed82b2af83068c1e483a4a51f4a3c571548385260a2c02c975c93df27bc4a053ad8f0e520c9d68264af7f379c16d8d00984f309c16d8bee9c0f347c16d8e06af7b2d1c16f8b6c9a370b7c6644b4996924e2c68d57b986da0c3abd7c0eb16d55eb617382db2e355e8677f92e6af3b5ca4bccc2dd14cd5e4e2ad8df8ac0b58145c756db86e6) (ReplayFast.packedGroup 6 0x5e6c45997890d061dcc4f78c271a9e537c0a48089124a10acbdf80b1201e40142438471201a401c2d2845e924b080433f80bb2f364df441782b50b7e3a5c21297bf0162417a479cb4705b62d82417c0bb105e0aea459c77314b21dcc10097dd124e5f7410087730d061a04320937d2c425d64a41482f840202ec3b98641056a5eac04e92cd27251b3e05d82ba893302ec02983cb057509362cd92dc80a709341008053116653dc99983ab078622e41a68773017608cc24c8b4f0d0620bcbc48b2f0f0619fc340868307ba033c49288f30ce6265ca6d86cf12c2253c4cc894c8d9f1a0c340867f0ce61e0c2fb96f501121ba436784e70b6a531c5dc8b79170e26662dd8a64932f1e345b38b6516ba2d7c2dd859b0dea1c5c0cb954b2a6524964798b3b16e225bc5bf8b8d043e5e542fb819727d22f24b7a80890dd22f14b67963491e725b459c8d4f16fa2e2c2fb821f179e0bcc0cb96f527d22f1a459c0532e6209323fecb2d05b62ca23f4cb8105b62d2a126c0530ee62962029c20100a653dc99988b907560f0c1a6824d0fd21ff43398bf9180e1e341ed86f5116630423fec24d18711fa661b824d8ee60804029824d01761fa43fe88f30f060804340868326660eac1e189250292088c2ad971f0ee653dc119882f0cfe02ecbc484991afa27246bf85f72c92139c37486ce924b0524111855b2e3e15745278da91b565bcc26d8da691e722e499983c3075608cca7b88f2922b020414648f3869a1a0c340867f0f065e2424c899707ba033c6a389151a4616ec0b5855d01e223ca48ac5bb0f1a088c34186810cfe19cc3c1814b11e6065c38b962f135a2fcc2ad85f72dea34a2479c9af1a6617dc2ad96f51a691ff66a8933307860eaca7b87fc905f0c1401092868ffb36145278db08fd30804341805329ee4ccc1e188b9069a09346a794d91c3e16ec98c814904464ccc1d584b310da162c6d781972e3207140b581830fd2363c3e896aa849b080402988b9069a4ccc1e194f70d061dcc339824d14fe299c5408a7514d229ac53683dd105d09363b982010d06014ca7b93330786093411980bb124e12663408641056a5ec4bd593ad259a0a32126c21d153e2c9c5838d4f15822b441ee80d70b7605ac0cb82f3040a20dca8f405380a61dcc5388c1d05b62f8a029c77304021a04126849900a634b454744e1a08e03dc7f24499849a2a3c10086830d0219049be94832c42378a126ca8f00a6080434180bb0efe0932194c55d0d02156cb86424d85b60dcc15a867117e202c467441958b46161a029ca8f04021a0c340867f01761dcc3c18a9900a6065449189250bee156c56d96f52d6d06565488e05043a1a0c3bf855d11e621143f58875032a0f54194824d047a08fc497891512320ea40a481912cb624aa194c413002e103401485f3126a056c163c6e70a75093610e88f31082208c2ae86830d0219fc3c1824d0bee1b540a4855b064e5c7c17882c72dea1ba44cc8b0c858f2c2c2708b14832b0b1c0ca823d05610b1e00b80290be6246c0ad86e72cad06563c1867f0d021a0c2ae81950b760874479883d1082208c2fb82c709321b540a4832889331e3434186810ce61e0c5578aa52dea22c43798ab0858f1a0433f85f7043a23cc42088230aba1a0c3bf8783049a1b540a4855b14c20c9cb8f96f505e2526458a424d8d0219fc2fb86830f062abcb7a855b156106564988b010ab617dcb7a8b0280a72a3c54c87731522381410086830d0202ec13385e10bc619049be948305760ad4259962107aa0a541c882a500a6156ca6e8ada80a70cac10e86730f060f5c4798845107a21d44068ae70b762a6c24c8407152a0b1c120823500a6186c1a5824d02ce4a843fe8205005a065254dc0d715292a663b98a911c0a2a3c10e82010d061a0433f878312862b8c4a28aa116122adcbcf80d70292156c4208845107a2c6c41187eb101a2a642fb96f50dd25db458983272e5a0bc44cc8b209533080405d86730f061904a4182bb056a05ec1ea829507225d241a54a91ae8e2b8c1df8aa6951f59f4bee4a7d896e5efa53dcb071a0e0b6c6f84a6f9c0e2c9a532c7170f1a1bd417988ff1066547a530c0890dd242f2200c0530499080620087730ef20804a8b830f164629842ae92f12fa529863bc951716465cec66e44018ee61de4be5820184021004482c377271510063b98b23061e299453d973f080208044828a7b17c229946578773061e0524591836d2fae29bc1d583cb1bf229846d04a7b94ca1dcc1878b230802080448282db0ab6337cb8d8a6f8b5a29ba532c773061e2c8c2008201120a0b9c16f8be119ba32bc3b9830f02922c8c1b697d70b5a0eac1e58a6f199a37e4530c5b92d4d24163b9830f0802088c5918201017632bc5308d1d120a1b545328be102925c7c2ad8dfd19be52cc04486e91be640446f24a6584460b6c5f681490ab61574b8f8cdf1a1652cc68a4a61861e2c8c657822305ce0b7c6738be10daa0efc0a4855b2e3e337c67094b301121ba4760901119b529562cc93ec88031dcc1878b2304025cdc5308e0508025bf453e88450fd65d043b98b23061e55b456f855b1536052452a8acf2732162c5374a5587965f5a200c773061e2c8c20096b70ee608041878a61164616b453d44018ee608045308a6508022954187956d0292381459197372f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ea696c7a1275634b4303911a9a5b1e84342823307be446c68e86e7273a1baa694cae5191201bc5cd4d1f90fa213a68ec6bf0d7a1e2268dc283272134660ab8159273d345e06b93c88d4319e425c86a09a1f089c6874d158daa34c2689c2310f464c02688c5ad0b81343ea9081069a170b9c5364d09898a341e341879f0d61341680c8ffe80f3592c87c40778a92018c223400180f2000403b4c858c1210aa635c5db0bbe5bccb4684f300361112541ca8318d62a2c16d8c849a07441c88b827121c1339e314878899c3574c3214cd799a61922657d53d19ad318e657956c9507318c17382dd1505318e63182df1509337e21782d30d1e5de266ed53900564e7c02c82d28107005400e8082964f089c59345d58a7e175429b43f1844e0fc266bcddb075a36c266ad5210209238e471873e99a70a24311864299a3179c3214101844e04049f083ee999b179cba94b4b9696471c8f1851f213d332e041805500b612ba663c045084933161dd87911e9a53e2660c65b08bd0806420883d105620c41008330997f1dfc3ba86aa997b1dfc3ba8cab0d5532eeb8392d0997305eca6e92c517ce591a65ad243236d32b68b2947110ea203a655c63f0c824a72630c797282e0fb262fc03f288d309e02886970bf609e4b0a41bf837606fc84b4c1798f22f4c1d78c7e981700c4aed4b398bfe524a325c2df0c95196632c8b38932307844c84abd8f362af25f9c2232f9d137637c84dc97e31c7cb4247bb86c21eea5f7c67d286113a637c84e897db00ccaf54beb8e0259ba5f3c62d2c7d2f8632b95f697bf103c94c45458b6e151243bc5bb10ed128625095bc97bb12142359044979f46cc8d3848b205d2dfe8298ae396fe11f4242846b20a12afe55f8ae297972f2c5e6cbcd08fa12148214bcda08e122c9074bcba44a485423f904a978f11ac9064b998462171a5c6c70d0e1e479a5c5c013003602125c4c5770361266e4cd85130a2a428a5c3c11305752e0632b845e96ff2dfc236847f24952dfe82c846920c12de600a801d01092dae02d95bc96bf4abc9b389ec96b713ec86b4ac395862d6c67982d51bad2d6e16c82e319b12d5e02c8acc96ab083c2c249ed93da423a5a5cb4b2146146484c4b4b8a3a146c8e64b49985a30d425a8c2a968f08c426393169677037408c4b018c4e097a46ac8d514d9261e5808986964b2c945364b398c4e5802530cfc9236209cc8c948d591aa2982594c0dd02352c9e9f28b2591aa299258ec0932b412c4e27f851124e92c3e28b850f09fa434a586d01720ee06ec88a4b03847a0aca580d6b92c792b8e5a08c9f06e6320256ec04f00a243aa56dd0af216a141c8594ad995b23f047d482711f612b6656c827b04de43c256cd0e504e64502567c6030bfe4632566c62704c12b2e8c0847122e11426565851f0a1248a2565d2170a1648424f6c509230d269e00493849337473428b90989323010429293b2930f3eb49d290e09307260c4c389ed05b2266a4c3c2e305aa269a4c1c99113060b744c34ac5ae3a529409089672ea52b0e6328c7f05ba324a560cc89192612d46454a91875e2a4255fcdcd06de2e6a55ec5ad0b8d2ad655a926309fa495a55ac4fb0a2649da558c6cd2e252a9e30193149547382c550cb9b0aba384a54fce3b2d2a2e9254dc46b08fa470254cc7971f564f9a549ce3b06b63602548c1971e6d2a3e825846d243d2a0625a947294fb06640cb8daa94f75afcbc08e290ab238c253ac7830c4a5bccbbc49c5844a088459747fd938a1ff2537d0d30a0e4312536c79707e529ae1ad837316ed27168ae83731389299e37a832e94cb1e5c3504a618f2e1a7a4f7c1872159266646a93e4932f0a8405f82b49293050429d4927853e068c1e483a68933163c24c48b38e2e065c4594925853e0f2c15948f38efe069c5b583a891675b243a1482f9b8e513c1c787191d211ff66f7896c8f0f34ec16d8cb0849b0eec12697288ee7195c24e845e8b631e1c32c82ad2f62027410d4329aba208060fc838c817716a43ab40538ef2014ca8b80bb171e02ecbcb87fc81771de410080532a2e1ff405d85b1045a1a043b98329105e34b23f4d05f24922a4c2468489249516c610087fd00a616c43bc95170d061dcc5378a7b14fa5efc67283291b461fa465c8dfe81771ff402987792a2e5d0c459820100a602ecbc487fd05b616c411687792a2e1a0c340867f0ce60ca4bcd882f10d617dc3f4845f11e633a41b987950446249406884b7124e0eec36a94f90aba211441f887511ba125c5a496bc924f32ec65697c70b1e0fbcb329438924b32d46df8d05077653e42c79723107d23ce3f487790f06344c65f8d031a12346497884e9089a343c37481610dae053486748b38402014c3fe82db0b621de4a8b86830ee619cc5378a7b29b229f4bdf8d4f29f2211443a84970fd2113468b47fd8ee6296402982010ef2545c11697dd065220bc3b989268fd31de4367c5a727a112663c883b128724fc4a9a432980a602ec1e482ba80a7014c19483cf0d9d0ca605d805304025e24459832917321ff44a488f329be12643f48197171e5b6c16d892516a2165c5aa492585b61e545a880b129210ca64598925132e080434087731a5a0b6c1944997924a080402984990d061a043c1864126fa5ad441796210412154cbc049258402014c33f80bb0932) (ReplayFast.packedGroup 6 0x219207ecd6b189a3c8434a860909662ab479285f90bba31346b58d6d1e4203f4240846b1e7a3d0c97d85a3287d03f634a80430b761c2407e8e9f0fde12f4260848108d603b478b8f0d01364bec2d380ca8fdf21e443f87a7117e2c7c31e8f0904ce2aca07ec5bb01fa09e426087ef0c7937167c289911ddd36862dc8ec29adb18242598f211d8a1a542428aad8b762ab26b5cc4d0c123c6a683c5a72b8931366268f0498b711f462d44538b7611f434a84bc8007216c3d388671096114c001841a98b716e42898709082e437c2af4b078b7616dc5834c4d9e4a341c62d8c4d1d3e213443d884b10ae17742fc85bb00663174790847d08a212fc07c8ec51e2656047864c5b8bf23a7c01988ed18ba4c8c62d4c4d90a2228c6268ebf1d7211f428c859c989b144c42888a30bf23c8423e859d189a03f47a14d2d90a2224c5904d079e4a3c8423e85df0bf216ec2dc8d070092016c2898417109621443d388571102228c21a8451189e16747b28f631ece34e46964d638a4a4de2683cd0729d234b269cc5251ed134b6790847d0b763b44965884d10f612f434c8ef88b3b16dc2ce4c5b88f6316a62ec50718b9347e9e0841c9a0f144c6834c5b88fe11a462d4d0781da17e4626847d1e41317620e93c1189d316e2ee8f891d9a3ddcac08f84989f16dc2dc86b709a131362dd84bf1a3e105a60dc09b005530662db85b90a0e1adc60c88ee8b3b1cd42ce4c19a7821342602c5b9030e13fc2b08ad1180322044464bfd912621725fac095013612b2228c5bb0b6e19442284b21830e158258fc5bb0b72560a584c8930ac12c1e047845295bb13dc2124ad38376167a568c5b70b7204b426948a188a6215c4504ab78f3e1702559c05b01092ab67088d071c112a960288434947b14bc66347ef90fa22ea0cdd2b501220a740cd87a487f71e741fd44578ca2115a039c02f00e504a6094812702561fba417c6f10f060ccc12082d28ccb0294332457d80ca15f240ac779095d171e3cf86830b8e082c25747bfa51609920cec7a1033a4eaa2bec62d088913ae0378ba889cb1bf42a942efa0fe0c6489042eb8bca1774323419d8d0a4e2c9998233291635f443695291a5a0bbca9c87a10d260f9c1ef83cf2912545c4178db70afa099c143828306ee18fc3208165059e0a54157819d049751b4183419d8b160eac15e824b05d60674b0342eb842a084402382eb0b6a1b5c9cf85f709d6050a175d3830a764e7c27285f68497108c9dd886b0a4249fc5528add102a0bac3df8811202640843fd824a902b28f488947bf95ba03dc17588150f7e01ca51ed0e1221a150c457457d8d0a4e2c119882f0f42545ca44886d07be15f49dc8609084621ac15a85a30022004cada81b11b8a18249c58215059228f41bf4aa59f22091c7de4a3daa36191a417c5dd054635b22bec7a12a2e4ccc1e78685271608cca458d7d10da34b41ef882f0cda188c51e85b50afa086c0728de304c515f6311866d0aee15f42a78789067a4e442ef8702947b4e2c336951729124ccc1e7886d04660f7c2d18a3d05420b2410d81b1026629fea82853a947b188c1ef92b71ada039499f8263067a1e22417c6850466522c6db87a12a2e4ccca4483cf10da162ca948d2d05de0eac1678295055e372c0cec5a3105e06746f98d6b1a722adc6b18c05033250e4a099532833b28f40ce8a7f15662ab455294392972513a0cecc0117ea2ff438a819c94ff37bc6974a3d9b422aac6ac8d31289e28f438a819914fd20be56986d5298620bc6d08afd1b763974a278dc7147a29fe41b8145107614ec267856e905f20bc6fe8c4d18b6067460c482f963e2c1c5688a7f287252e44174ad39be6306c6fe8b2115a62c2438c81991c09306e60d8c5d189e1c640cec19d1c0b50e4a5c838e9bfb02c4aff902a9be7311c72f8aff1b7a087c0cb8719071e20dc3f5883b038a52842b74def832e513ca5f95329bc7537453d4dcbadae36fc6a486d51c5131f65e9806f165d28f610f819718fa513a36bcdcb147a292436b89c09b9736fc51d86d513793716b1681649b830064070826302c936fe36996c69b6f19c440984629b5301bc7e24da197f61b546224d99a3c2474c23c90389b2f1b2436287889b2b1be43c486c90aa9364e7288d550daa393a696c68504661e841ef8d1d187a181caaf939d0dcd30f63d093aa85df1e8417793aa9027038495b42efa32230f43d092e9098a34b49c58685057a1a4c1f392a922c635b4ab893b9084e19c46c9902d24fe45e407b80b505de204c3e24d93acea3fcc9dc842310d63e741238ffd0a4221b261ec7a125d213142658233187a17126bec7db0c425d4c03281649a6b188c1314c3d9a6a1e8499983cf2912545c61e4d6d9a360b3a61ec58b07561a4c15a82950ce2418c61e84f70b4635b46be8c1317f63114620871726b2067494d838e9afb35f45648db71a6236ec10f971f02922e126bec1970e2e513c69b88371cba2bf43f5883b043e071caf988e09adb17344648853121240b261ec58b075630f46d28d6d1a9e2fec69b8d5c9adb30ac2c58d6d1cca2bf4a27821f106e1facb884d6d8b160eac70a8d378f1a1c5ca27929b0e8130f67288d55187a36cc7278717289e4a6c9ac4d358f424ccc9c5868507be07941e79489055e561c16787db0506188c131833d29ba1e2468d933f0b46)) (q (ReplayFast.packedGroup 6 0x190a3b7c4530f3e16dc71a84530f4637e42db8dd51e421af607e86d10ede07dc3b286950d321af26fcc5b71c6d2a7e11885c2895b2a7c2568f68979b1d04a21979e895b114c3d18a9f01fa1b043bc8777096615449628209042a170c2568f430bda03f42db84b30a5a0df45b78e0f25f62f347a84c4d9252154254fc45309661dd407e86c1153e2a862c282070b852a7e2d18a9e897b12f47c2842909fe3bba54fcc4d08a5130607e845b097a2a842608a9e989b03f43a786e888a73134076942f0b1616dc25985c926324ffc10584530b4634447a64453896631342298e311c153136a1785b7096631342d193d315d9313622984b327a62ba25a9c55d175d2c5e37480fc955b1c9c33384bc94f306bc39583a490ff0d945a9445388a621fc25994f101fa1b443b581fd03ee1d942dc93190b8216946e98c31174238cc475c3bd0d5121fe7b4845388a6082cb2e486588fe3b3235ec3f311d61c42343c6871eba11f47c446a98b3252f452a468788f612047b044e78c0e1b92229c4530b6e12cc9e992c11df1116e305842288a713dc2598453095a139c21184bd08a612cc25684e708b603f423e86a888b712cc257843d095a116c20880fd0d0e27d42fb8e7d0d7a085c2a846a989ee108c74a8d1d09ee1baa273c4f701fa12cc30586070d5212f42738f5f0d2a2a7a273c0fd0c1612f430384b308fa2ab434a85c10ae613ec7c144bd9ec213ec2868f850ae63e22229c4b309ce12f422986878ae61702260c47d0d2a3d7a25ec0fd0966139c36087832de21a1c34584bd0bed114e07e860b0c0e1c9c79084531eae3d7c34a84c088a7114c2288f0c88a7219443d84531e351c9e07e860b1bf23ddc2348f6089cf1e0c7d48551094a3eaa25ec78309ee12cc00a89f508564f4c9ff85c92c7608242a984a516fd03f62598f2501fa12f47658b170b8217242d1820b0e4e139c43f8423095a3ecc76444e78e4e12cc58b85c9041a082c1048ecb0b82168c9e98a7901fa31347378a251446139a626c9351266139e6268e7d0f0656ac27385509cfb1c8c3c484ad0df2116c2fb4e6f8e4e12cc58b8ecb0b82168c718c4bb2582389a393cecb09662c5c2e085a30b76385c7928ecb09662c5c2e085a50b761c9a6fcc46b08fa3d5a58bc4b31d9629e43bb8df3162e1e6c79285bb0e4e385a6f9c5a326be08242e14b1794f23b2c07e8b17084e108c2d184db0a712c5e53c8ecb162e168cb1b4b17896603f47658a790eee5bc4626879f0c862c5a626c5e70bd610f47de4b1781fa1e7c765879b09663c9425e8a790ef22c5c7c58b1b9c564d3c7054b1789ee21fc254843d0846190c7644a799d963c942dd85b9096629e458b87790f3e1e6c7378e8f1d16395c25d8667163208c499d85c30ae6168caa88f84962f16ec2dc8e191d9612cc2e085a30b72388c25985c904163b2c2e085a327fe4f4c98c80fd1e4a16e458b84231ffe4ae425686831bf22c6c7188e911ead2c6e0fe81f70b72378461f8baf077a516ca478a54962f12cc76585c10b4a16e47194a799d9603f479285bb0b7212cc6f98a790da62c5c2e085c90b4a082c738887f09592c5e7928a790da637cc76580fd0b7616e43cf879b1ce23964626933b10ff21fc7ff4a799d9616e42598e7d0b4634442e095c50b861e7c1188e0d0b7229e425d8e2e94f316e458d8b1714f2199c2cd8f889cfb16e47114df39d963c942dc84b30ef217049e985a50b463b046f986831cfa31363698c4d09763a3280cc5171dd921fe27b842b008a143c43f85730a2e13f47735011835200aa806c50f10fd3ffe289850f09fa3d742b98f5a9ffb0044a544ff389ce1be4b794fbdab5612a4257845b042a13942fb4fb38d065bfa7d5c20f042a56a42c44fa98a9e153410a8783095d3e76a2283ee9ee3523c1f74f698b6e16e47164d118f363442765cecb097a03f42dd85b70b7212cc7b487790f3e1e6c7168e1b1c6a38e470784af0cce10f43218f8a9ed33d0c76584b3263216dc2e093d327fe34442c58f4d9df216ec2db81fd0eca386c6ea8e391c1e30cc5768683077a02c42568f370cca0b6c9e58cf09e8716dc7128e370aba2e8a77cce351df2383a765c4b3041617243cf85bb0b6e3b2c70d8e0f01be3be625d8aec9d9716dc71a4ec98a263d7a761c1af285937ce2dd85b91be525463cd89509cfb2c2c25d8e7c9d83395c72c86d31c9125462d2895117e13a462358f609c6311ec283847f08d2147c7b98ec91dc2381e4c88f708e4f387c3698e208e471c8c39385f69c0b037c2574dfd808a10aa6f9ce671cde1b4c7384d6b9d6e10d262ec60518b9313658d86d3163130060518464911f0054013815c90fb187c37c85f690f31e6435744bd9e4a3c8460086950b7616e4626888f1ad621e424087090a1e12f443e855e911f16e47ad870909fa223c2af4d6b989a35aa6b6c0430136032a6b5c0fd1e4a316c28b84fd27763b9a62dcf251b4222344408c4f1e2521e67c084fd10f131367908695189a18bc2598aac989b3c847928c011e0a3c84242848101fa313476585210845313607e92c2980317f462d40038b7616dc0014ab3884e14e2448c5bb0b7239ba43ec87d112121e643c8f80911f3004627487f8a2e3baa43ccc4f1106223c6d046559112237a22cc5bb0b6e024c32a84588fdf1e6c2e044c18b7611ac22884bd10f6) (q (ReplayFast.packedGroup 6 0x3a348924ec7891a44aa760ce9508f2123428b84ff1d823b1c746845b23ed3b1e22d92009d83116c8fe4e958bbe108a210c479091a1082748c85908653a3e3608e8d8ae613ca210c423294610942ee8fdd1fb2004421095d71fb51a8612782d288af034411083d70b76342c7df88452e8a210c468884510ea1f4c1738797044e1a8433c80d10bf6125c0828651015619bc955845694a7166c74687e314a60aca746c197076e071a745c2e7155d3a069a386e6981f14b4b7242fbaab65e349048c0e849315ccaa34123824608d435c812b11561e9412482fa9cff0bcc8f54e7d8bce177c3234e77879e51aa1c5c295071539d60cb83889ce708542a744bd845612f2738c53f2bae14ea0fac17b0e024b441a58109849e0e0a081c10303ea0422736c5110a1e428a724c7910332164c79b4dbf87060d22443c471110d364e3b3838c99730f3c1fd4c4d8afa5372624c31922352b6e3c79774959f1e84b084329876a0ca2284c50915b51a2e345957e93cb2b3c838905b08fa41a24f1cd931b7e5b524aec9e513c600aa4acc95d12b200aa60dcc1b2db22ed260dc36706e62d92241c48309024162567cacf08fe122c9394acfa4c6121492941bf85aa06fa550cb912b2e35ca43dc5eb0bc6190a261c47d154112fe68395c50b5e08b42e487771892306c3bd931926ae12fc261887b018e24a243dd6f10aa2154c558805b10f604fcba6947e90f7154c06381e712ce0f24b07887b25a25ecc65c487bab1a5a3c1bd8b6f2035130e0638d072b8a08b42e487771892306c3bd81d11252154426185f51ac5130eb788551043604dca9144bfab8a3134ae285af280208b426186e9018e4d5c68385c90eee306ca5181b3097e5eec49485510aa62ac4b0796a1159e21ea626c0c703c60aea43dc03701da11fc72447c58c0617fc302927c898735140638d072b8a16bc11694a3189a2dfa25fc0ed22c2456424280b70f861f143d3887b1cda130c25f86950922583c8af4e6d8a82154cb4694dd22aa05e42f3826525d643a2733c47f09164602724d469016d2f2672485570aba2f22724ce810ab62f12723cbad1c92156c7274df98bca17743224ded8bd6178c3224deb8bb6111a626d7bb29361182625c5e50bba190a624c0c32f7608b468395c50b5e17243bb80c31836312400995f50bce13cc6264c499252154a60dd5c50b5e29ea5ded4dd17ce2faa5ddc3e50f3e1a143c44b5386ce0eec36a8326963318249e34b05a71e1aaa556c49b08c52a8620a8d4308fe11ec8364357a57a00f40b04243adf2145427f9256837f0d5c1219192837b06fc80081bd206123ae11b808d0f491f1e3e38152912352bc47648658a86555a40fd079226244a4393c12d0a16135e35b84d68d7f067426643558086032a194c35505e61c5c36a8329103e0c9235ec7a10d550ca6413883106511ac60d2822d0b4e07aa343c0cf0fe913061f2868d0f1112b69c786b083fb188422040fd81fa12cc0fe84ad098237cc30585c3040e2c6436085270dc913060fe80fd095a168c22d44ad83fa03f4256835b8a5a116a0fec35b0b7616dc0fe8e1a895b16ec1ad85b709664c646f680fd0da21dac0fb87650b8657142e08231177a312c3cf879b160a39d47398e7705ce0dcc1de86bd07e507f6259931906b603f4368876b0b7607f40fb87651be61afc4328727040e12b458c86870982136c55644ad86b603f4368876b0b7607f40fb876509591c9e43280fd0d7e12cc6f9931906b61b443b585bb03fa07dc3b285c3095b168c55685dd06b61c9c92384ac90cb12cc683835b0b7630b235fc4b31a0e0d6c07e85bb0d7e179c4328c2d096637cc98c835b01fa1b443b585bb03fa07dc3b284c109b6385c7108dcf11d62e72260c4b31be64c641ad80fd0da21dac2dd81fd03ee1d942dc8deb1ce22eec1de88eb1cce168c2e088910f3e0dcc2608e6c8d7b1af496346bf8966341c6f9931906b603f43b585bb03fa07dc3b285b918361afc3608df91bd631245a985a315412d4e7388e670da22d4a6fcc35b1fe5306e25985b90b7603f41ad88651be6306c2d184db0d0e390a6f9c79b0b4a170260dc6e501f92d4e4758bba955b37747238bab11d63902432caad040e2c5c4328b198b0a1dd42e04b178b4a057a556c5c90b861d3c432c5a30dc912b625688651ec106b60d690108edf00ec60d44bd879a51aa256c48508fa3b1a229d4c10e810d6e3b784530f461e6c3cf85b906b612b425e8e551bc2396455685a316a63922556c0fd0da21dac0fb87650b7212ccae28baf187e0dcc1de84c18d7a4b1cbcf44bd8ede114c3ba80fd096612f42d185c3040e16142938686897b114c3cd8b16895b0d6c3b784530f361e7c3bc80fd0b7212cc7458e8f1cae12ec3338b1904624cec2e185730b4612f473f435b8ede114c3cd879f095a1ddc07e84b31be61b9422d835b1c5238ec7098aad1c7d0d6e07e84ad08a61e6c259876f0eee37cc372879f08b61e8c368876b03fa07dc3b2835b098257143438e7c898303f430386d10ed607f40fb87650b16169c73e8727098238ac6e88df9185d39f66158dcd1c2a2e6c4758e0a9bf30ef45e6435b81fa12b4229879b09661dbc3bb8df30dca1e8c3cf80fd0c0e116cb2887270d0e15cc96284c11af60d6c6e8476f88a61dbc6fc85b70f462e8c1b98dd49cdf08bc1fc4e318c0e) (ReplayFast.packedGroup 6 0x123c1634911879a0aea163c5f3005217842068017082625fc4a3815b0aba25f42d682c68bdf0cf4131407f93c24164488858b0be600a400b81b3043e246ca4485ef12420c2c0ad892d00fe26b44e183b50292065c38b81c50fd623ec9ac89cc80ff17cc2f0840f0826499ca5b807f0dce24c403789930ab62632498c017036600a40ad85f306163f14abc89be925b17cc2f089c1139e52dc03f89950dce36a2490c5ef2912244482380290be60cac18681b3124228dc4ed85bb1301248610f858b125a27544d785bb01a20efc4988199124124c60b583db2822370a496c16b07b6087c2c58197076e39e44dd85bb01a21ed43f19533136d17be48890470bde03444b045efa91224442c585ef129a52dc03f894f032e25bc1db8717043e06cc2f980290bc2005c185815b129625b4373878d0daa3f1422980f7223517be823892d291217bc0cb894e925b16ec4b045efa9120f6c10f896f129e17bc10288372a3e0bcc4a545ef8be617842f785e9081e104c0b381710a9e2592490c4110826274c7618a08923727840d98025002e0f3c7d74911a6660eac0ce893d0f46411c498951729120f3c4888921123625140cb90610f1e24b449a9051043a2432496c5a3125a505449c50618822104c38987170e32251449c879d079e5c5c2c4505f8652253282cc86d13c1414e1e782ba9303270417989810052005c4b7815b02d605241a99719212541460a786d92d95411e347840f082203a42585045841e08240f5503181d24a22512c4731449057e98892ef027a057a811c6c909d94086a1f8cc703d140568338ca8a02757fc8bb42fb877a0bea7ffc2fb2f1a55a2256c79f27550c5e256805b1ffe404406e8086862b0c54847831720f10c5618a83212261404665495bd05a53ffe2be808700b65bacbdd44ad895a021a66dc2d915292a5e54b8cdb05ae2b5a7f9cd9709e53f7663f82db18c9319e6338a8896d71e7c9e844cb87924e9a264c6290e0255fa256c05b16f25bac264840f16d65eec22285db0bce2b0c265879f09592dae5f383df1716016cb7587a326664e2cbdd83c313e656f41bf95b511ad029e0d580a689931924b078b6b09923a3e3cf86ae99c72b7c15a4c81a04600dc8ab4adf8cba0e64156426984d23a3a54ecce315be11cc54e901296d71a0c5b542ef85de458a633cc8105b6319a7edc0972dbd2cdeb548b37029e2db27ecc1e12b893efe23e846b22ad2e5e6549715172d1c2e2ee870a9f7b235c0a092c49a8311c490c4b978ce20b3a5bdcb7b172e0d641a98d409f670f5415d4faf81960aea7d5c3cd26a93ea63bb85509ed308c408f430f96465e4c1874b9796da0d3c5cb4f4d995219c27a1d2432f093cde0ba85509df31dfc1674d758f3a4d12695d21109fa485a5bdcd2b16f60d946ba4ecd8a2a144c86e4ecb88fe00dc20d4ec7857e194cadb800705353b06298960699c743a4136915e95bf45d413690ec916f17b445b4a9d84da40a247ac8f515be2a7254bc2e105aa2a5a56fc2d705aa2b7a54eca9d05c2338a748c0df01b2118a17ec5ff0c2e0bf2747d0e504da4502660d1410e1245125ecc68500a52c26bed82ba955b03741694a21a02a10924ffc79927551cf625d8bd88d3f1cf4996869e91af1c04b5648b785464b62456c5231d1d207e232863313fd1b6e24d857c8c6719949e584608c2b2c2442e45d9813e127c23045d78b4e02222bcc5e70bbe190a21cc5791981108632f82b4811b122c890848d0842023421c8cc6811b023483c4439884e14bc30491fe8843123404685d720f217ec2148cc70a5e14a490091fb0017150c30a84070e1213f435b84210016002421c885d0f4e216446588b7115a18cc36d45d7811a121423c848d0bae176420591f9147a42a22ecd0a5147a47c22ebd1f5147a429a205d2cf093621ac00780112b3e1112046c479090a0234008840b10d6449489192cf224d108635b86150c02150c38484d5110622043d588d71441102e2eb860108423b1c2908407011a13dc23c9129224a04b435b85430816029426a8faf21f21ebcab882370ca6176430a912c8baf1084763852d226110de305886a811b1084246808d0a4244aa046cec122522ab440f85dd0bca108427b8479091a0234435800f08163a44222849b23ea14b48fb440b830e04b4205803500a2150c21b85d70ba610e443087df0f8200340a880ab00e13a468f8852d23e50236556812d103e108427b803508f21adc765808c886f061c096803500a2150c26a84371115023689291230cbe43e411b808d1d213b2e2ee85e510d644940078ec989361112760c485224d3a4620580510a86003444584d4955b1084246881f0bba2ab4290852d2a923f6c123886a955b55247ee481f903e123423c8e90903f207c21084f7090a11e4246812d155a47d48fc846508c655242b3849109363f748f88d6b80a2150c6b54aad890a449c21084f70a5a207c43582471d8211e48928aad22453b06096847900a2449423284630a86159c2488d6b9ad6134a40fc479091a207c748cec12251207e304860b028a121423c84cf224a449c2328463259e159c248912d224644a440f86150a863a444414ec1a256575c892442188423a56009842488433b0474a8420886f1f7c3e08151016201c2210c42100d2051405493c50846116c212843722513a567638e9508f2)))) (q (q (ReplayFast.packedGroup 6 0x4dd249ac1e10136508248ec4ff2225246e2ff9116921b00e448649179cda427a486d0fd083923d61dd8c46916b144c27e92549133143c28684f924b106f60de939a90ef088410f89228ffb23d454146f18de20eec1dc8c568de335a41de8bfe8ddb40d48e0848b23a917cead983ea8bd31e5c7db45e18066246a2b6c72107964e022b2d1e1110e474a2acd26b20c6493423c905a804b16ec012455797b21aaa20cc229018e2cea209c36906ea353a208c29505e25b0a207c2411a2d10361b9966887fb0edc9cb40258cfa22d200bc40f082600942a78209002e5bc403fc7770b8900a6b608834802f005c012c07f140d005e00b81b31269007e23491aa802f00a420696f10eee009400b80cb264a278420784130a9e082493383fd042a059c3c189ad01521724a9481131326007ca0d882f105a1fac2c586ed28ba274a00fd5c3081e104c933801f0bd20994b9e840f0826499c00f85e904ca570c1c0898323623f248c982731315103620784130a9e0824b7887830eee499c014801f004a17a400b80cb055e4f7c13285c92a521ff4ae1828d130e262a201cd2b0a2613ec914415d8aca437c20c40d585760ad41e182ac81a71e5c16e86a2805300a403fca130ab62552014c9f901aa17cc2f0840d082600a403f80d3128e25ac4b785af0cce258c3728ab481a71bb42f985e1081a104c27b855d0dca29242ac8a4480ff4f742d6894712fe25f2014ca0701aa155c178802912fe245c503855705e20354014897f2de21ddc20784130a9e08242e4821502ce1e0c4d6858b0ada21dc10e84b307b6100c2068411089a3204069889b113e21cc423947100fe0d844d2899e80ff29244d48a45282a0ef403f40298366103cb7887830822104c2a782150962083c3be8589135a0f6c378858b0052103400b896d12d225844b587930cf222644a783a5075650544b785ad0eaa258c0ae8b5e81ab103c50396f10f061044209854f042a12c4107877d0b1226b41ed820902ce1ddc93385570b1624d42e495290966264c48e896312d2258448685ad043e035248eca07081e104c2a7820913265bc43bb85c9096654a42ab8935135a0f6c10a81670f06499c2c5821d0ada21dc06a89178b5a280a43bc40f0826153c10784112de21df42c48a0881ab1034208844d190203522b6c40f2de21e0c20884130a9e085425889fc81ab06642db840301a6226c44f8873108e1fcca3880d1122e250448e89a481a7066411c88e10ada1da4097955310ee222c06980d5001924d64c986ed92ee280a325c3bd1b86523ca7c4557932a155c50345598cce2ad22abc55712ee25542ac8a028aaf192c4a28557140616b43768a1b077e26ca376c64b128a1bb44a5855b1269252e4d089bb08e626f24a2c995140d192e4ca8a3f0c9625b42ac8a3a8c97251437685ad134601fc4f087a30466292451689a928d64c94522864b128125163768029003e009400b89a1137626f423989bf129614c44db8945081e104c4e049bf836626f44df8a251341270685b8543217126fe0148017082613dc4df84fb02c642e24dfc40d082613fc28a923492971034209853b0366252a4dec40d081e104c91a8543246126ee2078413209a150c82749abab0a0fc22a2c3d70a8a2114a2d49a3877a0ee44e049a1881e104420992370a8648f24caca130dda5bc420784130a9e0824208820f0efa16240148017132a26844bb85b502c2079a4bbc5af12ed2686b788777081e104c2a782090de2499c1fe8167135a0cc4413883d105a083c208877d0b1208543c189a3081e10442588029003e009400b89591452287c10e8199134a566c4d049958b5a26524d1d6f10eee103c209854f0412172425986f124ce0ff40b389ad0662209c41e882d10ea20ec10a84110f0612c4107877d0b12162c4d1896912de26bc4b049a3881e104425884130b1208744d289a3135659a499989e0935728dca398a42934b01fcb34979f075e506c4ed49a39356268c4d289af889a4c724d6c40f0826499c4e443fd869a0ff24caca03132725544bfc55d14251bb6376897f14052636110819903891d0638a87910e8125fe2f985e1131a25fc9c1498d83c6252a4c0c70d252925fe3aa86e68ddb13dc014840d002e104c3768ef116bd1bb627b85f30bc21bb24b8c7fb0801124e2498ecb12cb218c3fc494d83460e823fec1e525c913662dc85b709b10ff61fe87fc85f70bec7ff494b8052005c0ad49458292256249ec53b0eaa14da49cc6032c4d24d6014801f004a005c4ac49318c0a3db2496d2db0839246eb0580748803186c20046d78efa1d62134c2691a0501fe03f891b13c24ccc00b802902b617cca44830b125a353c4bf896d0292353c2f985e10dce103417793830be6178437384130dae2d6c51d492d8756005c014815b125a24c449a897d0aba251a49ac6d70be617843739489126a275c2ae894e926b17cc0149489061624d449c905f12dd24e60cb821d029242ac17989cb139e1c5c3c69050926b17cc01494890616103c2099267126a2f2410e81970e2e1e34828855b147124d620682ef082627b45cf49318be6178437380170052056c9c1492d8be6178437380170052056ca448971138226bc4a587170f1a065c9c1821d13821b5c35489bc92430abc9ef407f80fe56b44f0491b80fe2784163c0c7122101fe4f0905900fe) (q (ReplayFast.packedGroup 6 0xf1658183c507a227441948a1681af2c0c52089d507862742011c977004e08f400a802301ae056c487814920ea0afc51d40d796060f141e880d6803b007400a85f4830308ec11f88d712a6283c2ad8a0480472c0c01183cf1285008e01186d52235035e4a18329123d008e01181810d06131406b4181830217ac3f683f1131e244c523898487e317ac1f847ed92c225a22fac0812e4d17ae00e85e3047617ac00a8643122912663338b248763164c7714181896617d42f186eb1a221b9a06bc5f50bc621e437340238762035c0c084b300464c644f34023804612cc013801d002a12dc98c895c8303035c4b583b10fda060406b897705b60ec42598b030bea009c2f1801507a65dacae6944d12d210ac43984f303c64dfa0c0c0d712ee0b6c24c81810762009c00a963b108e21cc43b8a1d1326257c0ad8149200121de3cf84b3004e00740118015096e256468885c1145e162c2d1864b0332289a439ca23096e28c2423c97705b6009c00a84f7029e058c83b449981ae12641d8418181ae06041d847ed946612dc515449992f612dc4bc4181937212dc4da40d79232035c4878973128625dc2fa80270bc608ec11e8015127e1b9c485815b0daa0524520909120e9035e4f5896b12761e7c06b8919129a247c4918973128624bc4b5893b076212cc2f185f1002a5daca788969126610ac49589370db2501424c40d7921e21dc491897d121e25cc4a1879112ee24bc06b83b101fa2c0c1d583dd004617c4231892b1216262c49985a3126e26bc0cc889b113e21cc3f688470fe6596c0c083ee931758ec49585e3002a13dc2158ae292fb25ac49d83b109662ada4b9c3b1096625cc688893292e70ec425985e3004617c400a84f708c624ac21594012c762b8a4b5c3b112fa24ac25c8a1c92c755f442b92b087e337b451f43b192d625dc4de80cf07623df458183ab07e2258c4b943f192d627641d889bd131625dc06782df0cf62c0c1d58a3513e228bc3cb8b27283e0fc423c89a4931717c41d8802308c62c0c4b58977137a0b7c33d83ab004e007400a8a4712ba4cbc4c589e892d72c0c1e6896a93b32c0c1e78f7d160627641e9897a93b325dc4de80cf07620b7c7be867b16060eac4ec89730f2e2c9ca0f83f1108a21d49ed847912f126f67be83b11606243c4de83d3128526f634989eb137a248c4bb867b12323dfc42188d114ca199c4954f7fa9f2242a7bec1b312d5291e4bb80cf16060eac4b14a41829241da4b1c963283d27ae1e68b0293b30f4c58143b1876225aa4bfc0b1146d21c643889ae87630ec4bc4879f2fb22c0a1d8c5f100462c0c1e983cd08c60f2449d8a331456276452389bd13d60ec4422883b131625fc5204f7b80c656ea345c0df098e2d1c99d868b09553de605892fe9edf2e040f44f599c9207a27a4c4650cb61d6a79fd1530632447a787c0e70055268e38b89a29de303240608a489dc706649df96652cd13b2e29595608df31534a6e86f906113b0e2f585e30c8d3ac638f87589cf314949b6485f8b461714104935e8c7b011409b852902c1100642f84008c7718f42e5863a99cf00c4aca46258c4a339a00bc01729a922de00b88b68edf005c3b74723802e1c8a43ec01710f92c1600b8b04835b005c0d64cdd802e337265ec0171979346600b8d189c93005ca3f4cab802e32aa6fdc017286536a600b94de9b27005ca424d2b802e37ea0d0c0170341342e00b97a29a0b005cad54d03802e52ea640c0172a45315e00b952e9893005c97b4bc9802e4d425c0c017294d2d6e00b94289627005c9c74ab5802e4b623afc0170ebd2a0e00b930494ab005c94e4a4f802e4a82271c01709c5292600b92a28ddf005c377402b802e00aa2fbc0170bed2556420883d105620c44aa48138ce218cc5c08812948b341481645cd8e6a1732521cc49220928fe133823b16f2261a51dc23b20e528e61098788936f089c4db43b18f220ec245ac50f116926be2c789ae81a719ec06944938c06124a17dc3e705f528de1de8e48898712cc26140bb8e3e02ea4e6c6f913990c0e2fa8302928f069c4a346a18d0a1a82516c7a125d128a61138d0a8b8f13142e34a2581fa3b8a50fc0fd1e7d286e07e8f58942703f47584a0981fa3df2503c0fd1ef5280e07e8f4893fb03f478749f981fa3dfa4f6c0fd1edd278607e8f7893b7005c15e8977273d275e1ed962e91670edc459424d8f2209324eac3b3149d274e2c996cc939f087452a487f844a21fa4e6c5e72de91bde2dc86f693971e44b7043038df60c0a4e4c5171625189e31393ac93870884b9649c186b254ea4dfd3cb261509be870910704de3eb24dec977137a0b6c16f89ea937b5c844bb408da3de023482049bb80de03fa4dbc2db07e526ce3cd9460935b21141f549a98f3e4bc24d2c84510ea51c24d1c19720a1268611d823d25f9267e0688d0e933b13d429c4995844a0dbc2f4494f81a2253a4c9c92f016225ea4c5d2050b4e260e3ba93d092ff1c5c2c7844d28110ec61d883f092fb12d425d892e92ef26744b7d6e72a7208ec654823d25fa0b3410587792a3125b63f2883f07d525aeb1d978892d317d42f186e6929b08fc11e83c91299258e054978892c30f3c58149559b260cc24a7c7951a1d1d1e11685af03d11d163a387610e89252e7a69608928f0bfc1d449458d1e5c524a0c623050a) (ReplayFast.packedGroup 6 0x3e6c61b4f9d87763e72800d09b08f24002274c30509d20c1a7cec7911f3943d669590e6a1db1e3436a8710a1d71b8c589413f94921542033c0c5017e29247bf80670a9e04fc5ad50639626418a874c07d0dde2924a8285549feb3ac40d84f9b982230e41948c069f333fd47cc84711f353fd624584731fe9439e05082ac9d6f4e2475b939512b9175629b95050ba943965fc8d3b077a3542871d5051fe5437e6558788989b31345f550dd822e043c10d4e7f9cfe1e2286dc24105ea0164a52928aa1af441c7d8826b21c9434e3cc875aa15742ac8714b018d0a2c021cac395060d433e0518460818702f4061802aa19b0e54ada50c984420fca862cd1d2abd430e3bf875a84e344cc8738271229d0fb63ca83eca0071df480150bd85ea4dca85cc25d05fe00aa08dc231023542de1f18a4f0056086c09e834a980306b46004a2fa69a28ba497c92f2a1942d66ca84e50bed0d8e2098363216a353a82fc17520bd42d61ba837116c12d5e3428b56837f33a464481bf1af142ce1f0821a94ff4af453f50af813615ec23050ad88c62dfa5eec6b923052a3e5ee8a8ea1570c6487a50a9989a235a853ce130daa3852852c7e92ca11c0e30f8702a147575c9bf5097976e2e141948b76a1272e446f3855b1bc1424601c90769c6f36bc67a8e372da6387a535d5a5158a29ac5c84ac5958a567282ec11120b92e660c4818d1f412bae5cc8aeaa0eb085433682d2a0e3321c0b2506d8dfe0d2a834c22b2bcd418e33085f6a0c3413c144505f89be153a51ac623251628d282ec10b257a1bba553c605154e4642664c6070e963382392c3a90e4a332282dc6071a3a1b9a82cc53b16be2e7a828d16f05de58747e2504f8c461efa826cd1d1b2e14ea823c2cb051141062b19504a05b1884272500f87c21e24755d2f31d55085e3c282170aa5400e330887c8e571cac8c54fff8f321aaa7efc1a7043604e41d44fb78b061cb2148c14905213ebe6ed8d3b0daa3762106c20d0432046259bd6a9166e2f027d3cf7f012e06c27d1c22903d13e563be839506953e3e9b987be964f1d345934f7f822a043410d4f7d8dfe1e227b8c77d072a0d1a79fc05d04c528ce00c8a329dc7451488e831920f53b0e7bd844283034bb40c0451b8a36257275bc95d0a3e4e22755c7250bed28ce0078a329cff51d437e85f69bdb2ea4668cb8306522dd2665d3df0ef25842664c7290bed2ff60c681891f4d2e6680181891f1d2d66a829368964f1d4c3c44aeba0063e52562c98515892b8ebaf90cc959f40148078471200d2b161b08d728c4b189422246ff8dfe1bec2fb4aaf835a161a32dc65b0f112a6e5fc8d511a9a59fc6a34a7799561d6a51fc18d147d29be09082191589299604e80ea948f291c387870d2489292e664835916b1291e9058709240d29063388b7e8bdf18ac2f74a3f83123e8a4f7c9ef1fbd28ee12082f50436293c3df4a3584c63924527821a9467006c66e4a31850a243a486c211041607aa0eec1dd03aa086a485c515030e302c48688550012242a517c17d0435047e117811e944f0c7c8a94a23ac0a376250ec1350055285e39a873b237d114e0cc871508a5283e02a969e940b28145078a51029e292a507c14b029a29a2502ca5d155e052453b49f1834607a24f5ca550ead27a618f911a93cf06b42c249d9841a086408f49d1959e19224e3c7230b01270e0d8821a937b1cec39c9272872f0ad41cb82ba91930e4c0d848a5914a23224dccaeb05b6374a4daca490a9d26c65fe855e935f224c2af48eba44e488439a92248c7318e447587c285ab2a5456a82d5150d2696a3683088aff15fc51c49938e46161a3e3c64705d6574c1f082ac816b00d43e380b4931f06ac0d3802a8c7723643d5863a9317170c2e082092a592626293845a930b0d641b98d8e92fb417454d91d508d2472a0a1c173028525ee79f907c86a70d4c73f49799c0a332a4bac87d2a150aae15581ab28a525ce1c892ee80ff168c03f935e8d9b1e6ca1d45478a8e15d42bb87891ef61282224c49b089105060a086cd26a525b62fe92a492d718149d84969863257ba0aac51f02aa4d0caec49618a6255724afc03d0d6525764ae895f21ae1464861495f8a02140c864495d94de436a4acc0a10435254e11083652cc5253623184610cb616124a1c2cb2f5524fe10d8e490d6524ee088810b122a086a499c933031a24de0c3907a92673ec40c48f9e8dcb3344372492f869a56e4aee8fac9257065c38b8452924708841d78f712731247e11083b912da270a48ccd9722e524560e686b292273dec222490f8076511a322c5e70c891f660c387d88c8b177c32247d98c0a1f62485c7c119cd226e1e6838290ef31bc69d82e1155118de136863690e714bcb034431850610c231bc637120d1fb609a81e30fd921369878ce6908f003ca6447ed8a5e058a3ecc3191d550fa642b888107d11be62a185eb1d6e554a1b4c6f906d20d8e1b18b8e8df32cfc1b28c7e8beb00f40ad407580ea1f640a845eb8a864baa1f8c02109e90f1602883c487a316945cc424d86ce1b54333824c878b150c0c3812d0ac222343d3888126c9060637c81750a9d035e303924e81071c2420b8851109a232c3d592b2803b26c411d801d1d86020c4c38988804712348e5401d8302271c00e837d141e254c013801500460f140ad80d712e9))) (q (ReplayFast.packedGroup 6 0x3adc4ae851d0a352a763cd86e8925324a49c58a9d04d20c5c6f1837e9253021c08f84c7153a09a418b91ef070639b41b48a7b29ba2b0cb3d89288b5706942d5407980f2440a1afc37506bd16ae2d58fa2953b2a7408f91ef010e09a4263938b06d239b4b3d82b495c7384464482d919d12a761348383023e47bc3248087022e043cb188b8b098e1e8c9ea95e5266616bc2d1846106fe0e0c57189c30676479c5678a9d2c812b8e2309243224a3512567cacf15c611e424590bea2f30ad492282baa24b45d4892847108e641ba892d17524c211e482b5083a10645e418c912498eb353c63a855b167909a6b18826883570d2c0d5931084d309a45c5808723922de48fd822b8bea39bc0f1822aa3f747241348b8b0bea047c0438117007a02148f7864906d23ce481791b1269a07448d791ff091a46ca8e4c269171617d408f8087022e00f4042838307be4d340e8886c9d1b575c2f68e8c925347ecb04457f8afe438a134c2692946021c08f826912521ba4859c79b27aa5b945c34929a3de047c32490b3133609a40438929099648c41bf426984d24f648f7811f010e19241348117098e579438584630dda48da859d24323923512464d6330d8604f609e813921660c1a134d1ef0c9248d401f944711920dfc26582691a9e490c59e8c6d06c246c2464c11f246a540c5c591ef0c92021c08b83e311924d32924d333070523269248a4309960e0c999886d0b5e168c4645249a486445a91ad1ef0c9248d41bf853b171a4bb45218d4ea487353c63786311a9948d608f91ef0c92021c91b92318dda48c491a5237a3fe445a910d2ef0a692df632b846486a30d445be51c9a46e47224e1c3df07ea0f0c4e15219a21a444cad19104a0672ecc72a855b1cc1008e90c90330046471a90cd219090e122481e5219a3c2122c81c50b9ab8e0f524e9cbf313a51bb691086ec9edf143428a909e9ccf4564733902493d347bc324422b87be17d411589e926a9393e188910489272e7c6a48149185d047e7278493023e021a727d1ef0926393c18b94ef1585393e4f98369220d132e26591068927329424949f3a6320e0a32dc3c31d2d195e32b865a93d3073c7b7411f81be047a4ecc65321ed24a67279116914f5c5445344cb93d241da13bc27722fd12fe11484ca8927021c249931923de3da406e8ac28927021c98c83832f7611b424995712c1e490a249c08726320e0c9e9879b0eee3da406e80d92bc62764118934d097e24a4249803f1f6627cc1a4835d220d27ce11d954121720d1a249c46d010e4c641c193d30f361ddc54f97bb125247bc90c8abf0dd2148c249855113e5491614f83d4a4330e0c90c4949826a2522921cabf092548f625584a929de082c10a85b0a3a30e4418550b587224c421afc35f16b9274e0a489d29487290c83b5037a7d642d281ac54f0aa614843bb93d488db40dc81a846d207940d6242846b206940de81b91d108f24762236c46d23a948de81d848b23c948d6a6e97bb14f611842d1853ea463126cacf95f4a453085c73f4f7d87c63df2913cb972411488691094772079229e4538788a44311c49105225a0ee4414993911aa02b4054a77522188f240ca767c39b1d9e0c3290dc67127bd37eeb1894471bf548665c68abf1cc246cc8d6869523614846b188b8b19ba2b0a905ce27191a0b8c6e852098cca29e474b4e6d991237341718e10923b247483b49179cda245c28b91e2971b2e348d887092369481e68284aea4032f241694cff85ae0b9467f51ff9912384c3188e10a3fb05548824e4f9c9e32643188e4ca3f7550c02c954101ba0b428fcca5b15fa156c57b51f780264dda8fac53f0a76168c27a51f38f060d2a4dfcbe70c5a26fa8f8d3f70fad42f640b92ad2af932f610481e693470ed44d141558072055200bd539002d22de2ee88b69343268465e4c838b36320a62bc96f18ad2ad64b78ab4872b1b2c1ca42ab81c20aaa1e8c79b07a137be25c93da9b2715cc29085dd08ca00842ef84f29a6f090485e49ab843e26aa2a2c5930a89115e25c84568d3f1e3c34f46a9843a1aa2448c033112100961ee8024801717f4005419b846e066a094c3db02510ede1db8d3699070edc6f74c67847e364a1b1c36319052a5e54b8c6695c30dd45704d41a3e211f46a051f1a43e11a49124493a05e46b48d391a92366124c8d55063aa52007483151efaa52021a16ac2d505ae0b8466c51eb85c237328f3cd4523af38547098c2b1736383c148c21d0521474eb1590b6a317065c6e142fb85f6462a8cbc48723ad464e1a3970b149d462ea9e8ddaa2ef0aec1cb83d4a2e72e3c0a48c1ca2e30ad41c882aca2bb0e6c159451b8a0a146c92c5157a2ae40f49eb9036a2af455c8e1848b23b1455e242847f239545268a491ac87230ad41c882ba994b19c415a4c83994a320c1b98b44977f0dc41b78bbe86d30d8c1b48c6e9cf34a441464bcd8f1a2f324c9c5891cf2264a6fdd70b1bf537d62c48521132524f61e592ef12790db61b68df4a2ab0d9c1b28bc2a2a70d945d3514fa7720a4a334d2d30cd145268d9847d234d425e6cb8550976b425c5da512b87960ab2894c4712435448e6f386d51bd144860d38f7e9fd32f4c64b83bd18fd3f1e7f0848b1fd106fe0df8dcc94c33f1c530511f9a8a384c6d28e15065235e287ecf9b17f143e60d38b5a9f37) (q (ReplayFast.packedGroup 6 0xe7c51c821a81c7038c78751039a7a307c1d98d9ca1cb0eb460850d79b9a0ee461550bfa7aa133285cc7850aa142c60089564873f086c1cf836aa12f293c1a550238e3e408a6f8caf31c7a12e47104c5595e612ec71e48b580364d7244cc899116931465cf8c8d00de2ba2343c7770d0d22d645a925f09f649d2343c77d0f0639fa1eec3dd0d0d2efe05881029727314462a47858efa1e0c3c28e7e827b04f41844375977e37c41ba8b9294c3298433545898e4616226e4d46f21623722833d5872aa9412e7bd821b1226038c0154959813a25626e4d46f1b913e3609a95b4949b110422185e51f190dc61b88a4c94ef54a400e8a76a09332ac96f504395ca373416d8ce8a06b168c2d691e68cbb13dc9b48508873b0e7432e4eb7a37e46f439a91b89447288cbc591531a9d3706052922697170784a104a97971643923d6c6530f592986969841a8cc319845308489091648aa530d04b090e41221a8c3511d6e121c894436182ae07347bd802a86a34854915846f243d07461b0835103a1130614484c0936f013c42644c19b821304a938cbf136e54a43cf938b17761aac16a825f152e2b3453d8bcf25e2561a4dbd38b06d21304a938cbf17764e2c530879f0982399c97889b69e6f1b8437185f6861b0c34ab98f36936f54a46448c9518fe2a1c6328bd301621e544db88450fa6516425984b72642322a75bd21308ea483251ac0970195198690a9213091a410a16ac2d50cc1130651a86090f3e54a400e82eb1cfa191c9c88b130c3e108c961886b0982004415a82bb0f8f2b7c3e34a35946a37069c58368995f579475b4a35a1ae425c26295290bb632bc85c8d7d05d61a946db83e527161e7c00e8a7b1cce53741378d351b82440c272800f0036017411693d11fe615dc51a4caf8f3e4bc486b8607212e39f417584c50d4a4e2ca9490351afa36dc85f910329ba4f0c8338c8f252a32ba833ceff20ce47d2657d1f9212634a46575103848234d4ac382bb252a0eac5cd8d791b9a270470950bf84de4bf4644829f252a305c1579202a06b176c54b90bf04de0b5481a8260a05b29ec310861f205a5a342a69229041215d42e250d7a722435c88144c18f3e4bf426082d3053e082c2e295e50b461cb2881c26f191f325459f855b191d2a5e54b8d291f91435e3239391271640b410a81652a5209bc85fc661220d425e3cf95290b824ba496090972173399c53d825f04dd425e9c585a321722a5c883487da05a17dc43e9096a1732f2c9838bc695c3365c2764a639a3a139a1b8c37106de2b821b8ca5706e2298a5c9cbbf17250aa615480caa1630a9c2fb4fdd893e03aa330cfdd150d0aa604d82a90cc142be13a8fbaa0cf0104ae580cb20ab055c68146698c0619a420e5035ab0e2f3a6a0c6091bf92f1e6a09215178e483a7f3c42917193f9600d81b09fa30da47e44f399fca061c8584eb78b464d02123cf93048e3f425ccc4b109992dce5cc8b729cdb11bc8ea465d8cba1cb2733cc8d167e157464a4dff992e5054648454b8a962d62594c231165131462ad8c509bf754a43244a858afa2a126f1c6210961138625780e7280509be137964d21ad03ee07d84e1235931deae985f6951b18249c643498dfe0d22542cbeb08825704314834886c30d8459f4a4d949a2a341b98a8486c331dc1b08c949b93518c2fb4dbf802621aa5c4c01900362e247bd41b1803206c49454da38dfe0d12038c03300e1350e5d28631174d26be4288709135d337695e9282997b0894536493180a224c2657c2e11f91321e2968422977b10bc272d2c520ce15342a7862b1fcd097e5de825d17ce097c0bc84e488270c4c882436b8f620c2a1a8c41306d60d42636c783190d2e2e5c58ddb077e30725eed52521712e2e1dd83b918711bc6a9e8caf1aa1130e3788dd0835706ac85b44839a86130c241925d090a41525c0c4fd0a2e421a5bcc1ad219d2cf66f88ce51bfe5b4c6d1497b97ba449a4bcc14f029a2cc247ac8f51a7a2fec1de8d5c92775344a064393866e0e4c10d41ab804206ac10d4315862a25ea47ac8f51bd20efc60f48f5877223d21c0d5fd1ccd06fe89695532309047e1078cbc803f021c00f83e507be54a4561801f07c60f7c08f835d1e71047eaa2801f823e5bac02b8087007624ec00f811f2f52021a00fc01f023e5bac04395290226044456185c90ef228ca00fc087023e54a432496eb00ae0444089803b288e007ca9885c90eee36fc1c08316803f021c08f81112dd64d3402d81130076511c5c5963106d217242e187770ef225e466e90af0706469c6fd91ad003e06fa4aec1ad0b11223e58181df111d24fe5218d5486bf076c0e9821a862f132c5c68d4e84d30f8c3d894e68457176c9d741d19a9e0d7c6a78c6d06c22cf208fc11f062e09a41ef81d12a06021c5bc96311716211c08b8b81039e0aea0e8c26907be0c5c01e811f010e2de4b188b8b288e043c08b822b170217d40b081d1039e068c1ff877706fe474ca1e922092534af40b045ab84760cec49f4269862e00f45c581610bea09a48f792f10ef2484218bc5ab27160c5a2d5c11f1252021c08b9503062e015402b9631007e511c99995490bba177c1bf8dc9155a035218bc11f1252021c08b9503171609a418b8b87294655242ef860b00ae40d4af2895d0b5e16ac4ce495da2ee0f541f0934c8a37) (ReplayFast.packedGroup 6 0xbb634b82ec8b6339e42d882b5075657ec146952906fa454c19e8231098e046433886590afa30843c4879b0b7a161c61392b11535309e93f9529153654a40768fc52d4645bc7f68c27232116c615a96192bf60a3411495f11f46106425f80d9184216c491e85e50f7e0cf42de8788942f0dac1a547398e72285c8f44f97a3c21cdc8f1439da8da0e743c44ba19f2e061c56747a9880e01443d44171af1e2e840b88b74a4833ef453d523f8cae3a4291ec4bf280d48e66a88d4d0cce35128a8c7790efe1d62686c6d51a1902362ac8acf0a3e02328a5d23d21dd439606c80d49f3317749034f43a29611ac8a84cb59e8632d2671c7210f361d62610c0d919c520e6610883907724392565cacb22b13e5e7cc8f96a1af435c6a2523397a630dc3188c34996f34fc65b8d6686af0d5c6465061a0c20a4a553caa7262946debb397048147028c2314ff58cf250621e3c3c71fe9433e3c28554a0df110c906506b8cb21e2282bc43f29b93fb66ab8faf244e1b54bb74d61a36e3fb46b08279247d35869198fed248248e4301961c9073358460e407180e200cc41c42bfa20243bc15f91109d87355c9654db98e9608aa0fec42f03fa0a324c0c9810ab136366c683291b7115ee2bd90ce841b0834afd8ec28cc7198c82b906f090e41aa331c66324c2122493c4663891a122c92d45fd8bfa198a967c5fd0bf646425a6c391169a45c294fc667192d3b3e10d87b11d9d37fe6458c9317a637fc64441ab87c606aa8d1cb5b023105568e591e9234605548504ff1854e0aca18cc1e12f41023618c808c88f711ec8e54fefa53e3ed27cbcff11fde11e47cb491b9236442a965cd4f222e137e384911a827f008426f813e830353740c052c7849e32a2959c0071ed94ac69488a4287e30fc423252759a2e240c57a49a5a4ea26928fed10b23fa446a28cc94d0b05140628c850123bd4abe0e7815a81d7025407551fda3fa41da596d5b316594a869508c628d931e143649228a15f4444857913a84ef444413b913a9167166c45952ad85ae32ca955d3dd01114aa60208160a403082caf251db9a6e0992843cb9117660b9c52d4ec789f6421a31bc5ff0c6d0ac692382b081ff089ca9080fe863b055c18e4507a3b6141c8f14a658592299248ac213122918de0198636878b13fc1e2426d84da3b1a3b7d5870edd3b3e0508ece9aeb25bc90046778eea19da25fc0c7097d0f1e1e38d74916f25bc45b4a1d847e2872866c58b090528ae00e95291455282e00e95291415048e18c812293271c8c4c94fa7822a3e9a77dc5fd1df5400e10f940a9f4b1e0c8014df58e4637d2664c7511991114e2c98452947708ec51d4915840e245231bc6170c6d3d2604d8f488a8b08842a246778efe433233ac6750cee22aa672c31b0f924a32525ca4b19c907ae0ac81570055067e0f5819f034a13d2041c5fd0a26020a513c189031a3e923afc24f17d50c865e492b6863b090417a875e86370c8418d8a2720f90c6e18e831b211d0c868999145064241ea3c2c7770f094a9689d9183063a4532911d22321731c343879270868b04fc52490b886870d141a192a38eee585a950d7b91645461e6ad8aab05ce34f2700c7b1060916362c68922985320ac3dd4a5f94be307a611ce01184630a25c0cb81230e13fc8474be795fe37a41738e62872b0e54baa8f8e81cf4ae45f380e6a13f133c1d84e018b22166c700498ba13e14844c5509f8a9a153c3bb966a9847163c611450ba3b6427c28591e2a07f0b9c60f503ba07e40ea165c25105954a761288d02a37f15f495c8acca37746ec38491bea53704dc4da5299850e007a7bad3530bce4d72633cc67074a1df47ba528faefe3742944caa91a9a0b7c658528783b2073c9a6527d908e53a28b1c0132cd91f163e291630bfa457a93bcae51b9a0b9c70851bd995246f2364c6c90a9912be07184aea4eb0f84182526b8542276a8ded1bd1289128602d84a0a1731ddc85c43579c4e18c471441e786ae079a4efc97714160b744ef476f803a3bfc3b7525f8502007a92ec05b2b613b0e4b38ec2a2430f848904cb785ba32da92cc79b27a9495ea1288d6a4ab0b745ca5235956a563266fc535246a13d255ad3cb1569110e66f80e501d2110a55acab50afa176cb2a524da6363f32925cc1d0b2237525c9cb9316650d860eb8360a48b0524459523d84d63eea91bce97247948d6b27853e9e9b3d3474b49db93b60b32165c2cb1a0548c65558d5b05be32ca158c671056148ae2768b5ea44f376c71e82dd19ed4886ad9979ea42b061c5975213936a29ea8a3d14708d2452a908c231167547366a88d450b362fe28e2d1c5239a140c8e3520f99522ab426651bd8ce24c0a666d1bd199a2bbc1718ad4a41b4f2c3329030a3f7374471382e715d147be01980391f3d4756b3c8382a0ab056482a4e8b9ace3a2c69f51d385ce36028e4c0c1019200aa8deca8718fe0b9c64951b99a9a34ec1738aa89dd30cd477451ada5ce367ebd0813102663dfa610cd2f1a760ebc5fc4acd885e4b14ac644ab9a7e367c1d98c2089530cf41be40e7895612a40738acca2ef4a2c19d96de999b0b941708dd6956b4f2c2be8ab5199a0b327bacf75212d454e127828c9e073c0c80e51298e1641b41be5125851a0e0a858d68922213c3e05383d4947342c40b08a4f026a0d2a1cfc3370672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c34886e50eee42fc5ff858b0e5a29ac5bd8981167a0b74525472daa524a54bbd46e5842e08c4af295010e5a22620d8c2b50ce2007c03d807d14f62fac0d893d50eee1dd45578c6a83630ad49c5801f03622dbc94a41b180fa54a453581b10dca0f94bbd41b1936a100c15081b08dcb08c403d807d2a0a13cc37781ad17e2169c78743999b82131c08982b5170e54a443d8579189608c432196ff0dca1dd41cc90bf195e40b2372d5290c86187c2bc8dc1021e007c1428d752dfe131c3388e7f10f6312cb07957102260a1c9c5807b00fa1b9444c877b2451226608995290f1216f43f4977a8dcb54a443d85791a661e243cd85bd155e1fa476184ed1c8e1b9444c4d3387c6404c6994deb8f221d0a6e0cdeb1b820ad26f5c0bf003e54a46f5887b0ddd37ae6f58f6c8dcb181c3724f6d821608c4a4b8dc1003e0acc063828727160f547b68fde9b83007c1428dc12a562ab26e0cdc11bd71dec9e94dc1803e3e9c0858231047a3e54ab882af050e0a14134938b2a521ec46e08deb16de2f1cbbd4fa7aa521924143823126565eecab8938b14825dec6f5d5290c920a1c9c595711bd53e5603e8c810dde02647b44e7f9cfe54a432482871d934e2c6b04ec3a76e337a73fc4c7022655c473ccca50dd937ae6b08a2322913586b2891069a674e2c0bb8a6b220d33ee3bc90c299f354a45434c678c423b22611d50511592ffe2d184db10be17143be969889eb365c73f84f49743384457284b91c112e2e82691f4957b016ca744a5f887a154a25fd043097e02f467b82db15e526e64dc8cee923330e405e8c2a8b632d3cb928a5887b70f6c1eb8d708b072cbc2cd8ba8897f308c52f43a5a8422e2c9e8420d843e02c40e141a7867a41aa046c631222d019e04681a72bf65864033822f043603640f8952918960352033c1a7011a019caf880d904522ceca9482bb056a0f241064067834e019c04682b505763ff41be958b2c320a0ca948b47242212fc3388c4b22e20d2c3bb83a50ab23fb437643a581124f542d191e6834f02340d3811c83fb08c455e41a7811a0aec03381a701120f341be808d2bf6586411489672f220a3419e82570b61069e033808d2bf65864118821b01b25e2406d81eb24222d1ca94828d056a308432c8671034e0e6c3cd85bd03f90e6e3c4833d2ea107f63f4858723cd069e11895fb2a5218f451e85832bca21b48f381a7202e366423b910e834f489c7f680bd204e49ec23c9268817b166c2c78c32811b019c063808d03fa01043e48283017a5c740d3834b0eee4f4a0fec067017a0234063828d0566022427b80410f925294a9480ed04624ccc4ae931f27a62af42be86710eea0e9477282fb0bba32d42138e11228e358205ec08d1606019c020810d022a46b448a821b017a293c0d3d33306f9023603381df235a02341fb93d2811b077c97192e702660abc044823127a62af43ba975a80cf019c04682ba82ef33e40bb8d010ab62d420bbccf919f5023603393330462069ca948c4b0af2019c5818283018a0acc1be808d294a048492880db18ce3b92046c0bf018a293c4ae8231021a3dfc046912107362d6c46b81fd02ed0236873836b23e62ab2033c08d034e019c25fc2b5079654a411892110f36046406c8c21055a1774670408d834e019ca94808d045e07c408c8c4b21c902360d380672a520ad404695f1083212fc06c820d98960ab2046c1a700ce54a4b0c828304ce0f541c8837d2a36190c2fc86090722235c15a829f2a5258640768231168e0834338891914864144046977a923335145d08b62872b088410e8b6080cf069c4ae82311bd62a9c14182af2c12031c05f80c50152099ca9480ed10f615e4bb48d3306ee0fdcad683c3263221b418389190b6a29ec03387db0a8e01245af9059072a2ffa48cc10d046214ec2d18a7f123229247d34d33aa52069c141887b0462031c05f80c506fa293c73c83d5292e579436692411f4d2ffe6aa8d691ace2ffc69986670f1e544273cc95d046202fc0628a4f055e0a0c7ca894716b632040bb839311ae07f26f5d3b9034d33e6a94903305ba424a4aec23101be131c09041b19bbe393416e8cf8834f069c0d8811c862b37ac43541b1818e06c40d39496836306c49998e79062906c618a81a7051a4a4419a822f24ca06c218ac95d26660df48a983152a523b0a4aec1a7294a0abc4ae837707aa0ea47b6c77527a525760d3931906f924867e08187211516c6ba9855314f50e567e28f6d05dd0ba619a813c834f0a340d380650c5a55d20d8c3f70729069e0d38377045e0a340d895fb03e2046415d928b18420fdcba841b1834e4ccc0d3837707860ba43e2822f021a3804063828d04ce03b4436892100364a2c0d885a30aee16c2490c7c5021a08ec0768b5b2a0a29fc2d8cb5f20a23522174c1a7045e04341bb83c31c02031406395ad07ce0a34263943f10d6176c2ee924705d2099400d964903610ba626382af07560314063810d051a08ec1339529057a09444908b5b2a0a25741748a4315350ba607682e910224ad42d89529153516c603c88172105155661b8c310ab62cba0d4c00b2225069e2d880c7051a131c08a810d047654a41be92912fc209547bf8b5b035254140d3855507aa0bec18a8a9a8aab0a34263857d06fa5f8419e8555184f579453d49218efe24822d8c5b10575) (ReplayFast.packedGroup 6 0x20fc46e884111ca0eec36a8373198a5aec3a0855d0ab61d9c38b977f0e221a5c92b8e3521ce36b238fd4f9107e237442088e507761b541b9858b198a5aec3a0855d0ece5dfc38885a30d2e38d22d8c1012a525dbc0bf84bf0aba16b4bbf456d8b1612fe92c810087c3133c5108b5e85bb1c7cb6242db80d2086c0b3818e85ab0684afd417f969e0b745d241018f2204040bf8a7127ba12fc579417f82021e4416d8be327ba12fc67b4101984a0b545ec879f0d5e13148218791003a05fc2b682db020202c46758cf119ee1644226855707c2333ca2e9413299515b63c88221184a0b545ec879f0d5e13140bf8af3003a155c1f08ac7032e0ebc5738a95208634843ca878706ce5ca42d8884502921fac43a965a87c319041f083cb0ada29dc7f8874e8f23336456a878705aa309400e8bd90f221e7c0bf90431bb64f742ab8c6b183a190431f8cab1b9e37242dd85b1144645cc96e858b2496165c3ad92eb1ba20eac6cd8bff01e205b44dc52dda7ba307410692dd0fc6375443786cd28e2081c2258bf09b9306440cb8d9b079637223c8cc2505aa2f6425988791bb605fe61284bf02fe37543c3879f1a4216c41488c1d25e25ce225fc787208612fc972879105b604046768cf10b2a1c5466285b08f2312fc5748d210aba16c225fcc2520861e7c3c383bb0f224bc497284bf05b6089c0808be319e202c422952e58daa348225fc4bf15e105fe6128d210f3e16c42ad89b90aba2ffc6e8410185b632c416d8cf5044e0b6c1eb82d5184a410c3cf879506ce2f649728cf710f24f744d992eb18d612cc5f183ab199e33ac0589729032e16ec0688101107a1ed4bb0817f0b614b9661282d5044e0b6c821879f0daa1b3c5f1859b25c94bae1e589b2979b0ef43ca8bcd2cd14b961de879506ce54fc5e6cbcd10821d9c47292e50aad12fe3c386d507760d9c25f89b90ab616c225fc72f184a1e7c9788bff14e22bb425f82210e2a2f32972c62f0e211e1e3c38aa8a5c754a46a652dd81a20664226820d0fc621bc44b84970ed22382582ccbf2a5200743cc87570dc22c1296ccc6f19620b5c55452d38082077c51a51f7a3ee2692965c7930f1e38fa52bc21d043e088452b52b9814e39fa958c06706f14abe99d84c707a219926bac0dd1ae949fe1bb911e8c5315442a78629088949ee7fe8a1c9bcb37943cb87911cc537966f2878f1bd144ae15d912b056949e65778cf305ae324a934c4f716be4986ac085730bda176427995c92a09496e0899228a47b17fc91e52579c5e38343338e32a48300fca33523dac1a001c448523584ce007a915c0512b32555a2abc79f0aad48a6ad88f0100aa015c0ee42f584820bd4ac3805d00c207728f9d1651c1142fe45e88cb0bf93e5e2a095529d6f084410581e89cdb08541a38f3e85a34f3416890bf04c9378eb7f8de30c851ce675b87391f2d34fe2438e6c8d131a2469f4eb39d660ab28e2d09706960314b0c40b9806e02e28c8d5b122df016473f515b846215d49ea44f1830213c28aac0dd1131452e70a8dcd077635128a4c44329dd24c67d89137126245128a3c133255d440e0338292827b51b409e431b8636353a5e8d1032da22f42881c1492e6538a65af853b1c51439e26d85a32a490e8ea4383a2a1cb1adcac450c3a206430c60983ad17f5430e1d783b91a612ace55985348d0f1a1c2a650bf8c7e0a4a835cdff0c4609ba4b5c51f12d5417e2459762a0b319249c884c0a067044c92e502d855e4ada813c285003d3fb621792d124693f7e2b986649f4f180c23e8a60922b211c02a800f122a075c9a644e9a5de499c2744f9596fa00847f94f7f818e04727b6ca3b051534fe38e943686db2e7c69f915506d934fe6a783731a7d047e5818ef1023d3c3e02c828a97932f24bd54c77814e5e4236bc7770dad1d3e3a787491a3a31da763d68d24553b0e89c84712285394e2dc85b71ca5141e1be8d0b070514068e285010a0d39fe145801e9bff099c00f892e81e707ec07981c68a97152c10d4cc199821c3c386918e87bf0f7c0d386b29b83007c2b4828a873f16fc29f413d873e04f245ac5df0bb622d49a94d7d9afa14547634d7da2b613fc83f4d338d1e4ae433292b699bb32a46be4cafae0e235a635c4c525813086b719256942f53cc50b4b7ba296444259ec1e119b915d62ba90e2964b170c2e2879f0999292e4d484cc85830904160499985c60dbc1f944998cf212d424c4993964a21143e988752c4604124c0c3c9280d259e03d801e8e5b1cb44364899803e0482396c1a7045e0f7c99983ab2c0e078c35980df2a52168c2d68dfe8dcb07848d64691821a24547bf43e5a7ba58920d3c69107ca0f7c01e80412bf608bcb0c8967023207c400a80112a5256b415d82b501aa30841d5837f07ee0f0c74b97ab0bca17742f68df9034e1e244c38701132637fa348c3df007a01040f8801100ce414c38580d487cb0104488439987be1ba40334161802a009c0b041b18ca60a72069c2dd1332034a0bbc2b516120a941ea40a7aa5221ec2bc8c4b1b82131cb079571003e0a1c1428e7f0732181c5c3810f098e044c118801f00f601f40d880a707ca265c53f802a814f007c9c58113056a131c0878b8703621a4411895e50ce234cc53f86ef014e05dc3f485af07a91a462ed84c70ce2043c08984b32a522fac82f86ef0542)) (q (ReplayFast.packedGroup 6 0x22ac148964915f123de01288b511be02b416c84bd0e5e23dc48a82d717ca22ac148964919f923de3978bd516822396455829111c922d6056872f116a4e2a012c0ad05b21e84a9488f7155632cc5b284bd04464ccca7b8bfb00a6353c1e18d250d5e1e3469886f502d6131438b8197004a354a48ac2d92a522d4416b8a5a91ef0b64a948aab255a31c246fc2d92a522bf464f82d71a010b6605688df05b22bec67f8c9d11ee398c918938b266639841bb83c31b1923debe480ac85b333a446f80ad05be0b6454488f707860f3c564923115fe4e2c1bb8afd06522aea47bd3330159237e46f8ae291cb592464d48df815a56b468988b5a9da49fa455c1b301121f4437489e3211d1f460d987d1175a25e45b247d18292052c6aa4773aa4e1bde2b1879921be1aaa106c01305fe464a081c20d1c163f5c58d95290f3e2ba437b81031f2602c42458479185e3f347e785a7278a1dcc35541038dee3f5c1068b1b0b62385ca948ae91c1638ac25980a9287e22d40818fcd0b4e1f2c3e88471185e21bc421947128b633b435f8dd08def22ac7e9420d9c1612cc9ee8c2f11563f4c2d28e2511be066405488b512ba13145748e2702065f243e687d11ba21f9442186f7041a06245cf48b59c4a382c70b93071169237e7128e0b1f2602c4574895d2cce385c2ec88b5889a3f3a455ce0b11563e4c2468fd6915750fc7e684871fad225e24d8a4c9117144c28a908e8ff7099c3fd4805a3d62b923fdd27905ca336a3efc267003e261a3eec13512c1138634194ef09c11f263018471100a205a136d2b50ff609b22f5c04f0bd515be2d28772874f25149ef41c7853e4adc16682510efe51e487c83a6816b164c38a81990442211441f87eb107623744c681c727e615bc6f59359025a02d21d1c3cb19c50e8614f83a104220e8a3d4d3b905751e465848be905751c1e52b8bf316591bde3cb90c88dbf2f6435e40758062061c03a4619809e339c38493630c311b761e7838289cb13944df46518d4e1a9482d461b99f22a2a30cc27312d917ae135976289e3088478f44d598fa29c2264c5730ee63e52227d0a31695110623891fe885742140188fba858b13241a542398cf60b120dfca330109058e34a8e3a82a3364c290842b0022004c746412b83c2367c4b040cb9b3e4a0a031cb090195017e02f917508ea462202fd17508e2457c8ba846b22fe45d423c902900be3f0478c925a80bf45d423c90290086017c297856303c2367c0b1405fa2ea422c0348479205255dc3d485db0bbe463c78c89210a2e04ac8b5943f0a42461409680632d3a4a043eb805f110215040df4063aaee463ca1f8521230a1adc09685171e3200c4034805f0a824b1426a888b0fbe05440d98309060e57e48908efe80bf010c18a844100c6017c0ee895d2b0d04ae23c90292aee1ea48c785f9085a17ac8c2852102561ae4278912c825701a4490918f0a2e1e441a68051085a00c432884090dba1c1c278969d225a08e409592bf25021f5c3ee87a711561e9446f861b0c32113c36f84350e621bda36ec4f10a2e5a7489686dd02564e823c8ccc1178517ae8c78517006204b435b87912d460c7c8a080691242150c9fb84d50f72220c74c885904ce17ac45a90f08f5311e496190288f2304b401881870a8647c40a9477b82260f4e3bd94e88427084c1e947878ac641723c0d15527691b962b186e48ef7158c48a4743847a2f2238fc6031d750f062ff83c08e2308944cc4219843248fa09fc013027d19de2b18c4882ff0f9c0bf42dd8f360b722d8c79f18d516ae37e8a5e80bb017453243218f0219da12ec2630bce08ec2ed832104b915fe927912887c70f8c2d5456d877e274a25fc3e322ed112e1e689c286c301041b0416182c228e21f0c60314c10f4e103857e842f085c81b42db847a43d20fcc563235901c628a8603134e01c20e1c4bb096e3872056c17f03f237540568101171e54a46eb8cd915860aec05480c7183a5dec10e8199249634ec8b981c30fc621bc44b8a811b9e014c16d933b1bb6112c9fa42dba55e0aca0fcc101015a05fca94977b13660aec0638d3b22e62e3c60e821d018a02a4a948dd71bb62a5c3338a531b3629e43e490ba831f08c436640b3a2e634ea056c17f020254a405683d31bb60f246cd87171bae1e3c69d8ac313be031c16a83ab19b219ecbbd866701665eec6e785bb096a063c2c785951baa37446ec8faf06521cfc6b888f1296622c43798dd2831f1c5c3a196d311f6375443a94710896260c2c340b3820254a40bf8dd7015a0f4c6ed86670792366c38b878f018e0eac66c858b0e8623ec43a95291bae5eec2d38dcf15023752056c3ab02fe2e3c60e80ad1bb60f2c69d8d9b032e02cc6e187e3112e12fc3aa85ad0b4a37440448dd507c25ba2059c17f015a15b46ed40ad82fe3074af0817f1b9a0404a94817f1bae1cbc60e83ab0cce34ec8b980ad1f5e1d12056c17f1a7604045c7821d2a52375c66c89dd1586099c07688f711f61f843f58875015a370ca1581c903f202a405997bb1b9e12d45f787a91446063a0bfc1012a52355c08095290b62489cbb797870e2205fcbbf85952ef505fe08095292f0e5dbc2d892270e2208c40bf871f29f221043f08373044a277c56193d50ef65dec2cd9783018e0b547d194e5028a056464082db2f211c46a94817f29f2) (q (ReplayFast.packedGroup 6 0x54e057802500fe03841279609052a25e4b2886f721861cbca9483ff1ab634f469883952f6e20f4418940d031e3562070c02500fe02bc37b8d6f18120e1469240af92f202bc46f80e10e5e0ffc8c340e1815e24540948979015e237c03f8025049e421c8c388f50292038414f8ef9035903867d983d51dfe4b9c83e40af80fe00944b786850e4a02bc0b792c7049e125c35088b725fa084410a80e102a6158c2c586ff20da4bbc28c879f073905be2b180af0b160094342807f12de1e7c0a9816f0ee632ac3ab90c51a3a480462b416f8e4a447a0a9c6410aad04a64bc837c815f25e439290c30e0e01fc012864b015e125c094832f1b9a30acbcf883d1062009403f824f25fa0a5435082111e9a15740a98dbd1a2a2f320a9c197281a0e3ca278e5f0e2606547284129804a01fc12792fd052a2cc45c28bb7076e1b545b240af8c9620d426289790e4a430c3838a6b10ea2cc452d8b9112ae256c5bb8b8517560f5c3ca979f032e16ec0688923108a20fc10281290fd623740b7945d015602bc3d287d702a607fc5b24153970a2ed45db89cb02a521d64bc8dcd12f229ac3258835098a1c94861870707ae5e7c4228ae51af236946158e0902d6065c2dd80d10409192e39289791b7631145d381970c96363c4108d4e8c9725e46f3807f004a125c732864b1a9d0cbe4bc807f004a25bc1a68ac5296a5104b5282a3065d20d601286851d1d1c9603f8025053e4bf4129824f0d0a506c108896f0f3e4eac32082b50e4a3bfc4d2471987fe311a0d6c02507fe1cbc38c8979122a01fc0d6837d0f060a7c127894706025c3c4ed93b7216a00ec14641ad87fe009414f8835059a03840d69421056920d64bc802500fe59dc48a41ad92f206b44bc908f0292421a0d6c72f22461b540d682e715f91c664bc8915004a0a7c03f9677059d0ffe0128719124a0ffc6d2471992f20ffc03f802511ea36f4732829f106a2f9cb048719049e364241ac025053e25e46f4807f25fa09041278d9113822eda38cc025053e25e46f4834f044254a4a0e96091cc637945db877f04825edc0a4816b10821f844158953065a01a417883a9032257ec05497608def0f2c0e343ff87fe07fc1c2c7191af225e4b28838500fe00941278497064632bc70981490f2a156c4918e550b160b9c92c8af6864701fc012824f029225e4b28896f10ea2b5cb048aad052a0a843c186f70766065c1c4883510460c8a43ac07f004a4b1c6ee85bb049e05241d9838501e2059c0b68de10e025c2238cc979172225e410096510766065c03f802512de2ddc5d3824f2f3e20f44188497210e5824556829505421e0c1c486f785e2471403e9096892f093c45b896f0d0a1dcc37b832f8c821bfa0ffc9790656208410081ff069e2a82100c221172107fe4bc882111ee0bcc1d98197004a0af4480832f17222bf437a95d12f3e54dc10081ff108a20f412087690e3221d44188ca915f20e2457a8295217a125c16784b3237a254247bd52913310cbe0cb83b312f2208448082f3004a0af44d38845107a21d4418838929c60e3414a90bd0ece4f2c197824125fa0b3c16691bd042226e417388f693732fc472d49a7876625e441089a72f3e2e9a4d3c9791721240617989791052209c419883d071a1d841f78b9090430bcc1d98197029205ac4808955104257441988de70ec65ca2410c2f3076620a4410832293330bcc1d98197004a2e445d98221069e5edc420883d105620c41c4838d131b0a543b3960904820cba1ffc9791cca37a4110838507aa0ecc03f80250f2a0d9c1f7884110560ffc6c8824f176e22ac0a4855b20fa308472c43ff870a0cac17987bb07fd25e6012948926660f3c03f8025296e447a0e3c0dd12de071a4b6c2a112de1bbc59d9047018a005a134c0dd12de52d4127826905422ab437790469243158c012891501ba01fc4b7979126ae515403e81a121ba2484a5a82a1149d24869ee911e922b4e2c93b48f79bde3772472c2f10e55237e621903f14e520160128419100a3eac93b480580fe00944b78685100a237c68c905504a2059246fc0251f564f7403f8289049e29ac37489e3228920160128fab27ba06cc03f89a905260a249e2824f14d601fc13386e913c62a9c847921712163faa1ffcbb516c90b5e37b83d484b3008493541adac06356a00bd29d002d01fe402807f0c92007caee8c8880ff0e0c03f95ad035907c611794d704b21de4b0482af07fd06b62b1801f004a01fc0f8822f01ba0dfc46f880512de4ccc32487df0676096410d835f018a06b48f3407f85ae237c40288e500fe296cbe488f7091e245203fc80511be23941bf82e500fe5f24731407f900a2ecc16b872f0ab639540bd848f0466310c14888ab00fe396a47bcaff05ca398a472cd5b05ca2aaa46fc38316820b5c63897c9091e32844728bd4916b18249c84805804a54a40ce880519110b660a481c085af327c16b8dfb004a2bf417282e11cc206746f342d7804a327c16b8afd05ca0b847308c3d1bcd0b5e64f80252a5203747308ba7003e0b8cbc88de7188a49940f88d4f03f205248ff908a804b0b5c05697c9015a0b6425e88b5004a54a457f8c471aba399499994f7078636444ea8dbc916b009405697c9176d0b5e16c952915ca322416b8ce8804b22d416c80ad097a0094397952911be23dc52d891594e6) (ReplayFast.packedGroup 6 0x4c2128725055e26cc97d92028e4b5eec6db929483e307c46764399925200f4020811883e3374406e822f12ee1c9408c81f119960abc73741f1845e037408c80bf018a1064ad6839906fe07c45278b5b071616d443647259ba24e2c6e880dd045e25dc00f807b24be2ab40b790110f061c9453d4985aa522612412cd67104a3a0a4c2c0a700ce19223f0c3b323151e6606e857d156a2ab4808829f0fc229d2285c63113290e6e3cc882e84ab095c12a8a5507351416ab88f0e8a07142c282909d0a06423a4bcc9c9161e423a2c6d16f29d1158e5118d4f1a922fe46a58d2f1a762d8c3ca814b0b19147651980808a0b142c282851d23bd13262b184c88257158c095496f8ac649824afc56324b5256e2b192b08ca3158c32849598ac64b4a4abc56322b524a62b1892892a7158caea42d18ac60b424a8c56324d1251e2b191029247158c91449218ac62cf248ac563250d152e2b1854a9227158c4ac45758ac615d23a7c5630e9d1a462b186909203158c50b46878ac61a1a033c56300cd13d62b184f4827b158c09e43938ac60e4a47fc563184523de2b18b8a8737158c1cd48e58ac6418246fc5631c01234e2b18ece914f158c51a41e78ac6079a1b0c56306c121f62b18f8c90eb158c43e48358ac62b82417c563218920862b18a6283bb158c0ee48058ac6412a1b5c56306d51fd62b18fe48fc3158c5c447d78ac62df23dfc56314fd1ec62b187b08f13158c5ac435f8ac60d7a3b9c563114d195e2b186568ebf158c87145d58ac61752392c56321d11c662b190dc8e27158c51746ff8ac62c9a379c56319911b662b1904c8d67158c82d46a18ac6413a312c5630c4919ce2b18f8e8a8f158c2a346598ac64a2a325c56312bd14662b18912892f158c7bd424b8ac6092a208c5631fb510362b18ff287ff158cada43b78ac6338204bc563012d0e762b18d96872b158c68e438f8ac61efa1c5c56329890e162b195d286e7158ca3643598ac62f7a1a7c56326990cc62b18a82865f158c359432d8ac64af212cc5630f11086e2b1821a84034d7c26d8b5483ff01442f041ad843e03441ee87f507b2333a0cac56312b20ab2094c22705ce19e40688993145103863be8eaa81971e1c00f40af8ac6032a038c18700e101fe06e8c76804b02bc9ee80e100fe155c2b1802501c201fc094824f0d42085445b868512de18fc320906d0bee1e7ca36412981c21e7c01280e12756158c03f802501c21a1435780af02522014519897914d654a44b7863f0c820a1466e957129d256c445b81650bee084410a86510e8e365c6ca85091c8d0386012807f12f202bc49080e124ed05be008825882a70f2414f82b281c3158c4b780dd2f224d5c03e81a106fa43744cb8a4e816b0f241d040af82a602d40b780af2a5225e40708de5004a06540d683d903fe08740cb82011ae636446c794ff1b121c5c20685b90de6211441e8205116220c4a69420182a625e4057952901c205bc05a8195035a07fc10e8de500fe0094963824f155a19cc1008831106620f41968de707de0d344698268865b0f641918de91bba378438b85bb0de623fa191c3732f3d0806057802500fe093cb048295035a25e4a9480e102de02d40a9819503fe513c10041ff9bca01fc0128c43183e311c6048c45187e089496383732f3e16e43798c3b2a0e20f20d6c19502a602bc03f8025035a093cb04829f1b76156c6da41ad832a054c05a8d8f0ab636220cac153016a0384057897900fe009419181ad032a0a7cb04824f1812363c69288ab0522439c6c54195832a01fc0128c131b3a36ec6b79669049e235c42082f1104634c40a48b52835b0c8c4bc8153032a02d40b780af2a5203846f2807f004a06b460f822507de302441e824f11ae20c42089608835b0c8c4bc8153032a02d40b780af035a07fa191c0e104031c646ae41ff82a602d44bc8d73064634f20d6c19700fe0094b348845107a1fac41889cf289e0a549e593df2c121e0c3bc868d049e361c42f8d8b213e5bca0cac07f004a0d343af8ac482a702d4057952912f203846f2807f004a2cc45d98b9116ee2edc1eb92c7049e2eacb048ba70b7619e414a829f170a1c5ca278831106620f447f96690de60d343af8bae816b05bc057952912f203846f280ed004a054c5988b91176e08045b2834f2e5223dc4208845170a208c41587eb053e5074b048783048254545d7819509ee2e9c37a80b506662ec40b3935e832b2d943e88bad0db2517c19388e51761054e4bc8dcd02de054a0c7d5290d1e196482380a7051505be057897900fe00941d581c72185054e1ac8225015e54a44bc80e11bca00941f7883d1062054c6549609155a0a5414f867302de1bd470a818f18265cbc61d418fa89e36920b7cc451cca513c6dd415386b2009405780dd02d654a44bc80e11bca08941f78841105620bc3f0807f12de090412889c1065a545462282f11cae353c455882112a636ec034813f053e50745ad877f2bf60ea2070c0e112f2009403f80af0dee1cbc0a983ff1a89057e4e08d4e82a70cac8619529004a2cc46218c1f18262fec112898502d65edc1798841107a20ac418832d066209043b3838b2c1103864bc802500fe02bc37b90c32a5203841279609155a252cb2882950f06054c5988c43183e304c11297b7107a20c4a068c4117e20b742d2815f2d0d)))) (q (q (ReplayFast.packedGroup 6 0x3c3223bc477004908063ba8200834b169c0d2822d03d12236615814f1a8921a62dd85b70b4630cc70d8e0f098e02c4576443d9e0a27f43de88690b1610f4adf822d03d2069420b860b0b6e16e4716842313123ea497848698f7a105c1ad88688d0f3c1c34348699dd6105c30595491d722624434443d887a3b12442c5110c2910f620b860b2a9216dc2dc835b084621ac4c484f70026005421e888d1d363bac77388851db21b0c9888309114354949628e2c910b16ec2db812f1e4e35ac4428edf10ce102c7708477160d22360dd8eb910d330147c0443d882e0d6c30585bb0b6e16e46168c31186628e421e840b138d1ef620b84291e091b964e189991e52409c75446bb963e266475e44d98d7604bc26c459d8bfe1072228c5ff1a3e2b4220fc9bf2bd1105e20f8ec5082e010c56e84170086109420b859d0a421b947928da1111a215c20b89fd0f7a102c7868f2108a23c5a3decf2513623c22372c41727723c6a30ac5b9030e18544cc459d882e4ee462d8f1a88a311d422844179e0a3c9428986e51e2e3c847928605090e16744518851082d1676243859c88b3026c04c84588dcb1b94782470d9d363bbc770899908e2000a372c8a10f7a27f445286e5118e3c94467870d1d5e21a477048cf806600e474d470daa523c9428985b9135e3174aec88511126157c38688cf10d227747738edb2b02019c6fc48a591421ef446388a51d5e24d4467ce9b1e4a144c01c89af1d7a27f42dc896b18ba212c4288eb50f4e224c2b995810abe4c1c2ee870d09363a9c75689c31a363a82452c9fd1e4a00cc5f68869109631743d38999114a233c7708f111dcd233e49a8e06918f3c9428988c7006621a43fc8c5d1b89231e75f8471004a3a8a452cf63126a3b7a450c9fd12be1ef2434c51f0b7234b45f647f9932e218cb3847bd9d8a107e4fe8f251e421ef401b848b1832107c517450f8b6e383a20fcf251e42143c3de80370c02122c20f88511146278c78b8f251e42143c3de87f90e6e00dc300848b083e214445189e3138221a40128f3c90d316dc2b989d3098a396c4e7802501fa1dc43b585b70eca1a8c46788dd1cba4d646ac47f9806e1804245841f10a2228c4f185b70ff23c5c2b98e4b0b5a397a3fcc60113823c323dec7f91e0a228478684cf13b6143c7908f250b721cd424689e31146231c3de8ef30cca0b7443448a18ff23c3478287f90a1e3c84792840b13962294450840b147228d2450c5b9278a528c5108f8311423ad251cd5010eee2ffa51ac2dd1e4202a465285b9098a495a452c5bb0b6e16e44528e531cd613142638e87162a199c0588e8927ba3162452c665081622942db8ba2914b28e479a8a350f7a22944f14a398a9e153410487770b8a28f476885bb0b6e04b47848d6b13623a7cab88f1a946b499c7c08f65147a270c773854d1e56061c0c486fd1d6a558c7a749cb90ba1ebc4518c4f13c6276a434ce5109b639623fcc50f1e4a3c8423c89cb0b761fe443487af189e11e451a8f130a42382a51ac4790b761fe443488a30b3a3c5a287cf2509ee143c51a8513201a331c7ae4a359e4a144c51a8a3d1e0928d628b8ed0945f00947a049c38b7616e4b3948a1aaae3d92287c50f1e49023e04785bb0b6e11dc45089c2936316e438489b1163d287e2948dfc942f4a647a849e3891a16724eec5b91dda406459049db9e1a3c5c0a88f12934f26fc4d349d38b7616dc2dc8e431c8a136c72049cf8a2626ba22ccf3108b23d5a4e5c0251e7527260128a1e935f16e44d749c38b6e11dc56949c188e62c1c4319348937f4b6c58f49af935e57624dcc037134f180c96b49998b7616e4552499788e21142208c09708221034b58875e8823169c2bb9587082125de4bb91069327406c89a848b228525de80d8fb101ee44d489b914300a2417a276d3a309d925b6514972b2b4d237e1138cd490ff182414947259dae0ad2388c79f0d551bde1878a428d1b16bc261d3dd0dd1114e10f8452815f0af4057439997b21aba171c4970fb507c631787de839333b4057c0af03ce007c0f880dd2cce02a4bc881c9173e1e5c6178d4910fe162c92c41c9aa52389a057c0dd03ce007cbc880af03e254a498f895d242212cc05481c91782314c7428d672ee639320e4c3e709860b8c0e48bc5175a199c1cc41c985c61e5c1f384c306de1c4442287eb185e07243468e690b363902346c2e30cf22c6ca0c41c9844a1e5c0e4887f0fa235a424c8d5e815f079c0f8952918d2328c5a280dd0f2e007cbc88bd72422326405480af194e166c43f8c72815f007c98f80dd2f22484405780a90d1a2f5ca948ca30f2e2d145e88c7320fa0d94bb083cb032e31ea346cbd7077231ca1cccb331fea2ee216ac7b10055079e67681f112ee0e641f381e6838f0eac0e3883883cf0eac0e3883901ba08a420c80c705aa079a2b1c7e900490e6667680dd03e225dc2b1822907324f7437b456392ee07c467680890d1a158c37bc6e907ce1a341be80dd04620db40c7824104a21bdc77187b1132e2d6c3779210831f0374556818f05991a3611880dd2a5209a41278aad02de1e0c346872522a638c4033472580f601f485b456387ce158a37bcb691a9e2704693456381ba382c11886f711be0df4044836d132e1c9495b82b3056a2514a1f83512dca169477185628e4b08c4151818f12da) (q (ReplayFast.packedGroup 6 0xc35d87a71096080c2ff849d0839080e0fb8003040509260fb80fd119e000c35d87a71096105c27b8523083a17fc101ceed1d7a22147c34009882e002404741f7800a3c4c0c4841703ee14ac76841f78312023c01d954d1da1062607e80030a2a107c78d40098082553a001c00308663d84004808f0b72080c75f8a311e5e270c42e889303ee3bbc28a85610312285a101c43300063d8400481f71dde145430a41f79d96105a004c003000a3e12001c62f0866001404781f700063d6c4f08009090e257c7c0400383ee029c219808f082e1b041018a1b000627b43b794fb011e029c3b793dd09ce105a101c1f7014e023c1018f01014e105c124916305ed092605392cd014e0074047803b082e181c216897527ba3c1a101c1f7011e28c40538005082e13dc29182030c06092424382b91e5a00e449689c2849318bc0044203882e148c27b801d011e00ec21985b71e523d744e1885d10b6228c433845917d206cc525859f0b4211d439d8f571ea6127c1af81db03a641047788a4f0e2507de3178433000a105c10181f709ee09247ad8ea90a56185476e42498406180c12484870011092627b8005082e0924467841d10961e9c4cc8eb50a463ae215cc249082e3b9c2918eea8493105c298852b1f01080e2198005082e286c4f08a130c06000c360899913da1e9c42588ed1816121c5128d39140d07de3178005011e105c00480fd08e2121c30181f713321e9c42582031f02302c0958ee6840700140fb89990f4e212c20b8c0b03723b2c77541f7811e3ad475c896f1d5d06e6047896f13221c3207ec4331e09002604780a901fa1dc42dd81f704061d947048025098a131c7088ae50faa1a8a001c5bb0b72180c23889970006215c21a884b2ca50016002808f082e002427b84f909fe092415c84d9037210a40958f5c801300140478009110621644e182b90866286c76e8f290c2a3aa401d81130ad110ce20b860b2586023a15cc88310b2001420b8429163e1b947af4009800a16ec2db85b915a2136426984d1001204942e986b50876218442e87b71126023c20b85b90abe0ae42198edd1db2182c9dc8eed2a921c3c74d8edb2c664d4c195901d1da510ce20b85331e8a1ffc450943c8573023c9548249811e105c9428edc800b16ec2db85b909f60ae426984d1000a092215cc5bb0b72220c3d7885910a210cc21a85cb2b2106e6047841714061f74503408f811e11cc2288ec5087a00dc2dd85b70b7213ec0dc84d309a2092600485cf125a10d20dcc43d08e6114404784fb1d8a00dc2dd85b911061ebc42c8851103a10ca047c47308a2105c463808f037216fc2878249087a3b9c28a841f05723e0a239c8c7011e06e421cc5bf0b7a126c2bd8439092d114620b88c7011e06e42df850f04923b1421e80371dbe11cc7b2851508a23daa287c5730bb223fa239c43d04923b7c28a84170573181c46381b90b7a3b142db82b91c4a4bc443442b98372023c20b85b90b4616942b98a010d0e388a0dcc2b91d8a10f412481b91dd6122428742b9849206e4239843d1d8a0ae47768eef1212212c3d385371dbe26644e18e9b204e3b4a29bc24903723b1421e8eeb0912023c463849b0a6d0ae6762843d049206e4775848908e6023c46385bb0b72175c7058edf0402126c70c41b99d8a10f415c848b118e14dc26284c7037114de2398249087a10542dd8e4113a614da0dccec5087a0ae42458473011e231c266849b0372189470541b99d8a10f415c848b10da373401282490b72394c72a81a5037230fa312c5b70402383a15cc473087a16dc4d88f890572167c45188511091175e21e85ff1d8a00dc4df841a88e7092424e843c811f092421e8473011e127628a850d1dd5023e76284730492023c7684473893a16942d1858b049210f476285d708e62c1c012885710962ce431285151da91896762843d08e600944638037082e1b443b8876b0b761fe47208e510d3e131472645d7893a16942d188c7087a3b142dd85d71eee122c72084c51635127621e8ec50c4a12744638ec50b6e392c2d788688c4b3b1421e85b70bae11cc70745d7849210f428a8ee083733b1407e8771037606e47b388a515310ae61248ec51dde06ec7c442498492105c2db82b90a62175c70785b9040238322ebc43d1d8a11cc2448f728573092421e8ec505721276239848b1eed0ae62db8e0f0bae16dc70782490112260c90242498572092420b8a9d27a2022215cc2491362231c20b852b057216ec2db849d09363914100cbff0eee080224ec54d2546153a15cc5b91c19092646384170a62092415c849d09361894762843d0916231c2de84171c1613ec2878f650b4a22944108f828c4b105c46382b9093a16f41ca82490a6224d4aaf89a68573105c3388ec10571125e24b8624934f3b1421e80371f0a3d2c7c584d909f64f042ce4935918e105c3ff943d114224d420b82490b7616e44d392c51c31269e20b82490b6e16e424d92670bae38b249ac8c7082e1ffca1e85b70b72269ca9289af126a38b24d3c4170ffe50f445089a6936310f4762848b09123e22450c4170b6e16e4298852b114126be2dd85b70b724b1473549a7934e0044a4e49a78d861ffc9b6870102f6269c24d8552934f118c54e8656926b126c93348c79d8a10f44fc848b13912296762843d006e269a047cf17011e) (ReplayFast.packedGroup 6 0x4b0c35985b1154e092c070828325fa54a477f82870b16099c00e85a311ee4c1c7d2855302ce43f453e839520a20bbc7e2821f2a6603d43f1908305f211c478e4395996235446a388711a950c662d887da856f54a400e84f716be25442da839d0e46418a0ffc0fd2a520c643208427056a07fc338901283ff190407082bb0506109c15a8ca92026196c0564179912e319c24d800f003605e42bd85bf10090386070879f0731038607e80e10c824b0c4af82890b6207fa070c5b1056a19c407093c52025038607e879f073216fc2d882b50ce222e415d8bd90c8218fca94801d0b5e16b41ea80e1053e0a9c1cb8f7d16de2394ab8929481fb2f64320863f2a52007407e92a727724f140088013056a0aec3cf85b1156e4f442e2886d0ce2081c6fa82b72092149c002843d01590ade320863f2a52007432883d51566038415384f481fb10841ca80fd05062f6432082b709f2137474044f98c7e54a400e8cab1e6e4cd4273c8b70159108621087e9056a16c4338442181fa108426ed52916d65e82210c53f14f654a43cf85b127a221b4ac3837d0fb6537207ec6410c7e54a400e80fd084217da26dc5ed0d911086a94879f0b622adc9e881ff09823c0421087e881fb2f643209529003a17b43cf85b1156e4f441b981ff1b46130478080fc89b30ae47404395872a0ad2168c7790d4a1a0c16844d3890e11f48be44a98ce20aca24ec3e90f8655ea239cffb0e6a3fe216bc05506bd0b461cc86af2e9625f20ffc6411a3654a40ff8473228507fe3208d1b050a0b5c133857d05a218fc49986a717b212747d881ff226912763208d1b2a5211ce9c59427020107fe3019529003a1a4c01981ff1816145442a884f173e1f0446286d91d3217dc8b4864d090e19aa0ffc6032112420424381fe85a315f4239952905a253743538bd905ae29ec36c92f10b5a3bfc32891f485a3190468d8473271654a417a80250d4e2f6431f82652b960b445b78ec322690b46a9482f50afa190468d82850c7e491c98386710ee617b42b982d11ce61c0a239c6411a360a1413384730afa4e2c5b7897688e7190468d9529049e4e2c08040fda7162dbc07e42d785ae350423986411a360a14133849d12ee16c42be449d8c82346c23982d709520ad424e8b6e895341a4044449d88e60aec16b86411a36125c53d42d7895211cc3208d1b050a0ad413382bb05ae109c4bb42d7885e127416b44d1a52a0092254c6411a3622e4511449d892e41a4af383c30412082c7fe884709ba315c75942d7aa520074217857d00ca1a0c24b958d20aa0a8c14f878505ad125e962897325a111ce239952928420084973847383c22daa1cdc04129ba0994ae5929b00550e5631f86070046120c3f48bd90d4e0e549bd43398cc20ba60129106856f0e6c37441ab84d641ca024c46f047e4ca417485dd0c0e0df4948838308f60ce419b807b00fa012411881aa809301f411f80dd0092320423982b685d308c4174447ba5224492174c46f0d860ba41b588c9066e457410d42e98d860ba423793292a5208fc06d847b16b60acc1be9291070611cc625804885d335d406e82e888f711bc15d447380420bfc156446f88de0f2cab5446f88de11cc3718a7a88e710d436186eb079650f449e446fa58a0f2c97744599736384c228c55b1c1910f64a68688887736fc18544358d860f2c1858013086d06b669b82608007000c0d643dd80060f72219c0032695107e00188cc882f000c4eb4387800622c2078c00301e10d6600187f0840b000c10242f980061ed217bc0030fe50ae63a8874b04b1092614984a90519080e848910a83ef07dc8ec847b23c107de0fb91c30902471a0fbc47d232d06e62d994948313426484d8471214104de50e919281fb198401240c3a796204a04fd2ef1485026604c865905190266b4197e10436027c7ee408f99a60a4a024c10b051900260569108800b181c1ca85f68007026478d841700061884303808f000a03f428a80390b723a7c0c386470012158413380491e16225204cc08f000a02640c38e9e811f023c4fe4099800a03f428a80390b7243ec2ce408f811e40cc00140098006001407e8515007227f47908c670ff23c32001c0031e1100160478417000a0024a988edc80131ef4002c003011e105c00286c100120104295936d0312030c04b80990a923d540ef93b28187023c02084170a561b049b680c3003a04dc17c802a8133023c20b852b0d824db402080030b76026c04c949d012e15244c88f471ece3ccc7b1846f070d062611693b2818704dc02093b3111e07340eb80c3190205e410d4009800a000c5128edf0012023c0868115022616ec2db85b912ba386470d89fb018a02fc26d83591c2e15dc24e400980123a6c0c480031dbe289400285bb0b6e06e470d84db1c2e12742df85bd0a8d06e60018edf144a126c7708eef1272218c4cb418980063b7c51285bb0b72386424d8ee11c1a11c4777400980063b7c92e808e800b3b444fe808f082e3c4c27d80091d3e00cc00287af2ace3c844288f151e2d0026001808f02262af47844005811e105c2db85b91e26134c26c81251dfa4aa4a1e88a12c65000e0028f13000607dc35d87a7109603f40478417001228245098189120e2894286813712c2281a004c18900120924101800303ee03f477685ff0371080e0fb80fd119e))) (q (ReplayFast.packedGroup 6 0x596a77923681f72a14685405d8f3e0172074c36901f50176001868503a2017401e81be80bb07440ee81d12a520594074805d2b1613020b2d2e9054207440018165116a0adc0fc804103ae0c7449442b780060baca9482b70b62118c8098d29004a3f2215bc19d06d10776a9493cd056a0acc105821512b1074615b80032a520d041a4850d0982188c0e88211041603a402e8f3f1cda579c968877d075229ecb4981dc83a3000c97482b706820d24342952928360744af383691dc621dc88341d1800654a42878cbb03a2441c7718c6f155208cc1708d3a8a1f0e7c53d450d800627a21a4c00313d2181c1a0800320b10d0615b80030d0a54a400e9571163218249dc88b50f520bac73e8647056a0b4c654826f1b46187c1c2829f0422082c10a86712bce154c1ae8341057220841ad85271f6d0d067718c74856f000c34282b706822694009801b1a6a4a9c260434180061a14a9491f6856f000c4f480030d0a54a400e82eb056e0b4c26082150c120d2215bc0030d0a4e4445a833f0682181c12c82b7053e3dc415942b799760adc1ff44ffa1c2444c37c910c89f31fd413144f5819e041c9e7947089bb4024860848b21a10ba617493d922890ba627a84dd081613e417444f58da213d226ec4dd05d213ee8a1913908f2406a27cd4a30a4255c489e91372282002c8a1449d806a06ec24e44f5aa92178c26e94a3007e14e427a8117021e007c03d90411eb21bbc9c5925902ed13d6ab884e7807e370223bd13f203644e423b910689bb4ee4089919089b703dc2f5443d82de2e5a210d38b015910463568e3a87b742b40124037806e00cc7c8439183563e7a154d3b9072105360a682a9165d0f160a48a58873b29040124399869a41a4511439799762dba1cad26d0e6e49ba1b9c0031ffe5d945824359a93e0d6218cc0030d590c36074941a85ef25745a442d79c1e0ec461542d1a396221c8e042a98296053c5b1414d829605345fc427384e61862153c631003e3f5212fc003051909760568a42849709743ef4247841e5d5446982b2842f54a4bd28231098e1de4a9482470496031c10b857d04be46dc3cc85c484bf029c0338288842f092c05f80c5021a091c11884c70c3a1e0c0539529054e21ec32485792ed2542c14482bd04a2097c1968216854f091c4c2425f8462097c0e487bf23e9097e27b878916bd092e11884c7014e54a459d9768848f54a4bd34217aa522d6c59d977683ff561c02b82d683bb0acc1ea872527a107567b785112131062e12f8ad882e30154258411f95464bc45cd8e130ab638345ff94dd23ce5cd41be4003800600940018aa302e24c6408f417182e20d34001879f25e212cc0c5903510d9062e2d8879f2a521c1c5728b9b1c2638246158dcd0ab61e5427880d107ae3834687884517fe060c7078199040905c600188b91ac1047e00185b10f3e4bc43209529003a34442e086af0b462c4c4e680f482070aec15a83c903c63a5c2b140f5804a03866e68e1515ca38346158e0f1c1203442a240cd87220f52001c64101c203d496182d1020616b400195290f3e4bc477f864125861accbd088f68007190407a92c30b6254a43cf810325e2561c3ed80e10b464c1c2d682d10152033431f801d139a17dc491811f1f4a15346b180030311047e15782a726660bec8844003a9ba1abc2599529003a403c2a6830d0aa6148c0b382151f5a315c8fe818714fa29640018b9c820754a407a879f0c824b0c16886af0b6203842df84b30152033431f801d14f6047cac38eff0fb656c494194dd09b617dc0b886292de6059c107821518ae07541598fa52dca4c1c4cd8309173e2ba46768103185e1cac0c583dd032e369a0eac64d258654a477f92832b0e56c400e86930ce216242da872f1afa080c5cf91190cd249320b8d529003a17dc77f896f081a1c8c2bb825920c60aa42a582a32ead047e00e81d503ca0784392811f0192030428c81dd10ea26d402e88b7082103d606685b11cf216c407080cd0c8255c49538427278a14b4290800f0022168c3ed8461048e03d48e790a1078a477207ad001221a0f1488940e18f3e033432093d101c2008cab8842701ea03f688a848d202d03d681e91e11fae42840dd921481c34b0c88c910b090e4452066c0f501c20a0c1cb879f073216c40708283063203d407e858b17b2190431f9529003a0ad415d83ab03fe0a7c83a86bf116e33740b287070bee085c0668211073a0dcc2c4906d07b605c42aa8a7d05ee0be444f87e32a662bb45739439158d07fe3cf839901ea02b4be4865103fe4f146e5855883ff0384056837706325f2407a82bb078643f43cf8bd904960e6432884b30b6207fc07e858b2a52168c1ca8e37084202c4522442195da2bcc1488a58872f0ad415d86711e9a32a41e180ac863303841418bd90c8218fca94801d097a02b445b85f706fa1bec838879f06e503d632092c301c20a0c5ec9529003a03d49ee80c9097a030418c801b002e02b218cc02b06fa293c7de857f056e139c83642b7929229ea07ac0f5266603841418bd90c8218fca94801d015a41d445b85f706fa41b437d86cb177503d60708283055e4bf405680fd01c207fc32092c32a52561c157831907562f6431f87a106ee239c1e183f51cee1acc12584b3056e03d46e58d7b1a92369c179913081eb2f6407e81ff0c82) (q (ReplayFast.packedGroup 6 0xf0cad68db108ee56b41798e3f0f7620b443687eb0b161f8223fc47f2b5a54a471e447fa5c60b1c23f83ab266511fea76847f08ed0ff638b88fd07f911fe244847f2a523842244d529186911fea94859b1b5a052410e95290e2e0ff43f588fb26b238ea10cc6670f1e1b5423f88e90d3a1d9c10c447f8daa1db43b488e321d90866996873e8147017c10c86570146086a23bd5ad2a522e945d48b9b0f1e199c999848f29da2d8c1d58b2f0b062e0c38b8adb11e223e441888d106822dd41bb801f167e25746a193bd17390d060cb94e0863754a42bc8985276e1bcc9944271aa52261437997a70d6505c63d19333045e0ddc033828d071e36e433940858af24eda02dd3d900b602145c3914c810b021492f95292ae212cc9e993330ef2122455680ac80b7528c02d94fb0f21016ea51805b14961e42042d4a302e214ccab88a47010a01642828271192902160b8803f010a53a415d8b0316121e1a0b8d571007e21ac305831a80b755242ee834100b60aec3bd81132b623c0496681710d6211921a0c68f003e014c884405b807e0aec23b805b0f061de43bf86830d1e4b0c304847f068202140298489996a46ec71d43418032283c3eb896712460d0223fd4a3057611dc02d92c30c121a3c3418521003e45440298cb523761ce4749405b85762fd401f8b032a92177423f805b056e00ac524924101be4ce4088838b25f511fe5818e0522c612ba23bd5310575109e1058814883f0094888431b948e0c6a201c60703f105c602d817087f3193c20f438584ce007c858433f9e06241a199ca271e710ba627b8b4b26f214020f3c08920f605360a6849283bb2bc471d82e71bb105ce3f48458827716bca72407f84625a6c19740738dde042c3d84061847600fc02c82e9147a1dec31e964527aa1dd44f382b50cca11da023c23b041e082410a866d00c204c40ee807f02e634d44a086a1057a011c08c842703ce4ee409d8508808f01fc0ee813100e619b40238013027605d46a78333190a1422199cb69050b156c6b2404780c205cc10782090d4201fc14281dd0cda04c403982150476011c8e483f906663a2c8834333a0f6144428b91b4808f01840b98d35041e08243508131008d05ce0b9824f067d05ce0b9817b00fe0a140ee813100e619b454686450cba3522142c0610509059e001830880ff0e1419f824f204e04c4039866d0412059c1208fb100fe24cc5ae407f9a9e41ec37a8333104e20f40c3800316da4e2caf28b6116e228a4b348a5100fe2caa19fc003204e19b403082150412083c311823b071e05ec0b991a3220e4e2c187430980ba500a142c003280619b402e41dd8c0e05e631181f8826319b4030813102f20a140ee8041220e0b2e4c9802483bb08ec0988061005605e4a0182a103ba0ad2142d4030c12011402e97051a05077611d8041005647247fe417982f219b40ee914482f30184098866d050a0b2cac5823b067e00ac02082670da2000c311847f00ee100c32185f9226a3ec4336901b01ee05e4959830888ff19b4142826712ed0cfeac582cb0262018433682150412083c311833f0cee11fc210838e88ff026c142800300c219b4104823b2796109c01284cd178d10861278420867f562c16582850cda0cfc80d8fc70cda099c142958b20360b2c19f80f7226a05e6336901b08fe1224368866d0c4608ec289893122764a540bc913e867f406c04583099f6244d407b860511210b2e336910682fb18240fc4047850a188c15a81f9059618240234073870a0a14030866d042a0824107862300e60cfc3d892ed06120c14472817d0d8e0a7c9e596f2884f2d6c59d40738a1e0e14142842704ce01843368623220e3b8c0988fb10a32406c88e914500e644dcaaa80770afa1504566913d0d1e13f400b9553008a1ebc89a885117d901ce8a2911d1dc6014403987b90f82220442a8bed226a182450f8dfd227a13dcad145199f6203dc80d44278cda143c7718131084d0fe698083f90ef240b2288ca05172a0b9c59b450f870a0776311860703b9109e77192e125190e1603094030cda017432440398072586a1a4c70b08bd08062d18200864317942ee81f884d35bb413441a5870a07e2069c1010d4e000c069860910d600449dc805d0f521f1c15a41018692034e304886b0022108c21393b9096618bc28781f91a3617942f3861d0642483c3738985099a1ea41d581a501aa45c4288810101a629a2080c1011485034e5fb8bdb1806089c0694511864218249dc850f03f217942f3861d1a36483c373898510d600443d4917101aa109c21184cd034a0eac259862f06fa1c1c46b86f718c6144480b80b1155106960fc85e5034a1d1c23282111bc50c869dc82bb0c1207e43538385000654a430f8d1b10d6004c00893b906420ad456f8ca920e21afc1bd45119ab634f40698cb28a1f18249dc850f03f2187430f82b90575143e304886b00224ee428781f91a36179430f879b04b2414c89583831342483a287c6092c26108a1d4c6090c4207e21a4c6092a92335a070c0e106920e4e6e784b715a90d261a48ae715da2bcc5388a37089a0ef42428570869312dc6168e1b12fe38821a0c5812b8e35b218ec39306d502f605e89190b26164470a40bd9c1e02f471c42e188863b9215bd5490bb655fa0fcc64703bb000c32141d18086018a0dfc21f1255) (ReplayFast.packedGroup 6 0x6cc2b643db880e48aa1dbc77f0ae90e76303874e871700cc7d340f3843e03ca1bcc1ab20ed0cee362854a863f0104348431386260c7c83c4309a11e44c41888ee284b708742cd814907f909268a886e121d508fe99980a3879a0f3c1e180a3191108d66478201192107d6423800d24f506f63d1807f2c21059e6158089037903860b380e1039f009488880d3039d04c6012927481c312cc0fa8693145654a401281310f3e2adc2e493ff041612cc98c8609278a39f4688898b0b46481c07041f582ce2c640984167800604c60b380252a92182c09841cf82ce073c95c806103df4e2cb2841cf839e16340b341cf804a059caa4860b062d059e01281671fce0a4c4978c9e82cf0094149892f02cd06f63e8907a82eb21b41c1416796e62d02098cb8d1c25047e01281bd03de30aa055c03b01361dbc053810b00f6044c08880830c1e0a2c015878701561994338806b071605d48a440ab9fda02ac4a292b6815702ac2f285ed14763e645bc40ab8056118c6008e050286189a041c111047e01ca035c2af241100b628a907a802b43844b8910c801b0c240208011001a0c8400a82670059005600683090082004c0358003002a15e404491d11222073c1be81f514f501ae006832106120104008802d870604c43244015801a0c24020811f00260a0c001857923a213dc3178099008a4c3401e8041005a003c80b910b080a10744258851109e446477a8fad21c2446c882888111962314245823522da1ae407c80150a4a44542e694fd20ca1e4c33a870507f1005627f91131f2e5552006c30900820aec15a8099008a047c986803d005a00540098011001e1834124911b02ce405c88b8709174e28445068c37192a08740338af1016202ac8858fad2232020c20d94ab00d6060c07787310e66215477a86110c2600340c9843282cf099c4c3838306fe17bc1e183f70676250c12c94650592059a041d10b0106445a124c309008200f448891d5039f0c2402082bb069a026402280150022003c0f581cf03c6096a08fc04105763b04436830900820aec02280991d82008c124803d0456100c1bc86e90a5605648bc9125159a047a1bcc6e90a560564760877507ee2f748f3424980820aec76082b5061200f400893dd20a60f2c3a5875101120e0c37086e306e61d0c1db824905710c269c580991446441a174c3090981096e15a829500460f241e693dd0756260456f8e970bda3c1c2c382e91bbe36cc5d68e4b044a24ec1f541d9a20e104c88d410980060a4a074c2d30676086a04cc379015a03a404c81d906f2042204cc099007a097c1bc838301d102661bc80e9007a011402082bb056a026412d917907b632a420c86490de6019c1ce441981d200f48ea43db86f203a412d810903b1096e1bc80ac82cf096c391844a8263067406a40e9a7161064020801301d204c473e91d08263059c09886ac82cf00f40208131023a106466640e9807a0104098811d0832333401e80410262047420c81672bba03a4543416783b24b44022803d098210bc20c804100220bac27083da826310640ec804500820da42218131150a126c2684131808200f4022800f0982059c098444388320da401e804500821924aee89770832010415a82bb03b22a1424d849708861a2c3fe44219c7a2bcc16f8cf68833076401e84210511076601e8041001e076420c828927160a4c311800304ca122404c917888330df41bcc48f0112011402082b510da168c3329013004907660ec837f27150d2e0b580f083b30de41ae804500820b2a098d5dd12ed026601e80411222026425781308133010448884190a020054008800f03d600f40228041002614141bb82bb056a581c1e481cf03b2040c2b1831b0132093c96382a308ce53ac964834b2cbe41d2282c03d008a0104144824f0205106601e8045008210640814501807a3334257c419015904c6666804105760044022804103c6040c2b18b97095e01040228103056a07640e78130895f00f4b4041318592086c5b7813089271ff414982890c460992244d3dd011201140208b6f0b5a0ce21cec4cd0739120e00184cc88ff1df47b8887d068d11de76690c70a2e498a1efd017221e442c4b28908806f000c043402f806e3ed4017901e870f0f0c1e790fc865b01fc1c1431b89060092163c4f72896245a138d6830159046619686770dde0462117c0030aad086603f8e6e834f1de4b5740a398de324c59f8c9717a631e4b20821d014505c625995291132037c560407fa7fa01fa051c78f0cce22ca03fc1a706ee05c418d80a308fe11dc16395ad266653b403f83ab21fa08740a482190daa0a4484786e9223e199c2cd90d907fa168c6d542199b0636bcad797cc834f05c418d847f01461e3c23b82c72b5a4ccc3d194ed0756069c7098daf186e199c2cd821d2489069e1bf801f034e59045e98c79191208742cd83fc834f0d34318898704320cf461591d71156217c2284171a666353c1fb827107860eac23f80a30f1e11dc16395ad2a522fe4697821d02e20ddc69186f5223e473491c8adb281e23c405483872f7619e46a34171aa52490c91c918c8147028cad68d5081474ccc18d847f2b5a08bc1fb817106ee007c71f8c9712ba18c44c38e1506760cf4051918c82e30b1cad68c392b5a12246c2407f87ee08bc0d383df228e01fc06e81708913))))) (q (q (q (ReplayFast.packedGroup 6 0xf247a69017223211e48874015803e01f41338113021e045c25980ed014221ac0e785db0bbe0aec92f805b06fa06cc195831d11ae55fc80b80b7002a1f0a050c049003e01f40878117014213dc494899a8143012405387c500a608f400f8113021e045c70587bf0dde022c15282bb07aa06cc88580b9202d016e029823d003e01f4089837d0666016a029c10f022e4f7400f864b047a012403d807d00a60af4150802b2082028429d835c8143045c0d0405382ee043c08b93dd003e044c325823d00923a5c0f5904125de1bbc05081a12d260cec029879b04b1014e02986ed133624fa0f5c1771d2e043c08b93dd0226192cad6804902f60686af294a282f754a429d8b5f1c16037c0e48acf24aa1bb20bbc23d003e01ec03e810f022e34ac22182a505a905ce012899a828708f4015811920822d7a052d02920561a5c80b404982e639ec0a1925f06c20124385822b27b2007c03e8113021e045c19c8b6f2ca209a43f482db014a28ea0b9c14324be4e2a0a1c113056a029c73f807f06fa0d8402486e927b2007c03d807d0226045c11e814303423d6438c81eb02f602940b94143821e045c325823d014e39fc03f837d00921c2c00f807b00fa044c15d817722f2033401582db2082050a1b0c36124be044cbc48b87009208ac374801f00fa043c08b938b0b5e0f540bb91791a5628ea1b0c1132f122e1c02486e9003e01f40538e7f00fe0df42d783d5066705dc6958a4f0e31012600f95ad021e045c9ee864b00f601f408990b30dc21b8c199925f00920df46ba88d7170e1d2c3aa9789056a0f2c74b8aaf10d61752199d0b30dc61b8400f95ad021e01f4089886b18ae0aec15a875507960ce474b90a4823f1fa408f405b87aa016a11ac2351ccd0cbe61a8a7105ce307218fc29f0e550bd644592530a2e4302174c1d105750b2e5758333090a2ff2164cf79135907e630381f9020208ac164879b06c10b2619081011606181c0fc861d04560e743cd886d24b2170424183828203181c08081f8856300341974039807241fa131c22308e50456096849c81d3188c0fc804781d20a0c36e804681d3011c30485dd022a098c00182b1049e0b241579107004a4f2c9238351178e03a410b93de859304548838609022a0b2a158c047022a0f3c056910684c7192408a8047079e441c02e80ac838354a4ac382e8822b011c1e78a2281d31d4c3a682f5099a4f2c8ed404787461774023828307f60aec1598ee5049e2dbc023828307460fec9ee88392265011e0e082b30bba0e8c15d8ee505922c2436b85df0c464f7407483fb008e0454062836b232613e43cd8eb0808f1d7436b85df0c460bd477f82630616011a074c2bb0eba0acc9ee958f0bba0e8c77282c9057a2c248a88623047619b41588263063e122477f85bf22a203a41e3838289130aec304811516b641043df835d96be072218fc31f2f41070692481c085634f0c17a932912b507062ee83a305760acc77281c10dae18249ee83fb07a6011c80a82b106ba2f1a023c34706d2011a0e0c75d22a20e8c30485df27ba57b443c82b307f64bbca1283d306d2441c5e385090cca16a490540ff879651ea077c0ef038103ce10f83eb108a1f4c3f580b1177e03cc07f40dfad2e2f0201ec0df046224844a9803d168d11ce06789ba8053065c1b28221077205ac179895507de1d843b18029068109664ab8258889f442c52192248897458cb41425384a632a202dc2fb00b5070e0e18ba088870f2c9b5443384664c0220dc4731fed027604e80a509611066108929683b30c5c5c6942503b2353a0eacf6f03aa471a1f1cb6f015a4692114c2290ac90c4e1f18419146200ec05395b11e020c4c02b805503fe08b4a7982b306423b9220cc3e3014e1de449193d11e010f8e05395712532409c96682d127160aec654835908320c8489583e30af24edc8098bcf089e39c41b64419814e0aec94c938b259a0d64631832122e244ac04281d687c74a6476442d1856a133416883e300490b462668419222108a669f82d083d308a410880d901b607ac0f4416182c2516a20cca4117410f8e52082b4815f54a40578cb687a7009486191088737000c924436185760acc19081a51a361c846548ee486b3458ca7489150be90c4e556851c861348bc64a42c3859a31b4167424b947e27ba0f0c59b1ef1077e2c7874083af3b8c1898308839b065c1ac417597a6165c6468bd30b2208d20b0d66527e904d648194ad05850406115861f0c3a0ae2071c2670495035e033872d0705025ebd080418082075c0e681e103be2c0c7ec8175018e035c1408659050617143bc80e32fc2093c12b83e3012e12fc0f584a3073629ea071c37d03be4cca06bc1df266607845b581751fb2035c080877b0519035e0f08b6b03ae171406080c702ea077c58180410566035c65483d3051a0c842bc82ad2526527409a8a1d1aee0d840718d0a81af07840eb85c50eea077c254920503c2075c2e2877727ba0304063817503be2c0c020837d02c2425c1b083d303020a3474e80d70a6905d60f0817488271c3c64a44078566077c15a42fd88fa0bf2124cb0304910d061d98340825312d409443b78eea0eda109c21104250c8e03f89d08107020c00f413b845a04ea0ffc96703fd0836010820c827f08941914027804e04fa1fcc4f71d8d0f1e3ce83c687ef) (ReplayFast.packedGroup 6 0x20c37791112d420494820917f2c3e4604842918312f645ec384800b00a63bec8b385670c2e0adcafa8d33002a43ba015c415021a045c08c803b0222007c0858967018e02fc09d806b04760a040159041015501ae20a9235023204ec05f80830012444405380ed172e01ac8bf90ef057e44048c0807d05d904ee0048aca8233002420a8380822f002420f410f8c0e335a086c0091f75036e0048b7f08b200245bf97bb1b9a043406d82152ca2002454f94970c5238542678aa329f6168c16b410d80123da207dc00922ca2ca467440f58012047206bc3d505f641f2051c02517363f2c0c291a4812f266c705403380661072032c68f2839014e872865509ad0056566854d258a153c37e820f071d002603281bd096654a4029800923fe025a004c4b3037a00240518065015a014c67484c71c1219f45cd8dcd044a54a4708801501da099c0e78c1b0bd2469c817923d1f91014e06b8015001206f403280ad00a60c84b338e910dd9035e02980a3001206f400a829306d2264a029c0a3002a034c14980d30146019411881bd098e0054259952906d2035c0c58a7b2bca014c5d28d431752199c9164053815a03d46ec8e3b1c3e014c71f40f5815a156c70c8cef1ba638bc33e850a81af0da405682312a52324c63f8c8b167e399c11284992bca325a057cbef0802345a051c4c7037a0194196801500ce028c22c80ad001202bc1ad82310dda02e605c94950dd21b3422f40b9abca168c1a440af80ce49649ea87750dd21c2cb3397892bf63a440f48587015a02f46cc91e681470054196806703f206f4263837d08f642a204bc0ad2a522e6c6448ce91b9a384433d899480ef140c7054065801208c400a8b3a80a7089424c4009837a00241c18009037a54a4324807700a60da48d84053837a019402980ac80ef031405f806500a600240de8077015a0da48d94077801254a48ff8053037a131c05684630bba21ac2f8846106d2469c24391af0872168c2b9921280cb54a40048649046212cc032943f2a62073c6ff95e519264a7c1844065801206f41b48015037a002403295290c9201dc90f8fe3243a09e40874077898e00540de800900ca0094a948649096601dcb30922d04f2322c226823480ef017c238869700ee3f82032d5290c920da48d891a7236611048d54053898e2f8490d4009802a014c03381f9051a131c2be80c500a60054033823b03f202fc063810d046206f41be85072d06293c5ad904122424b1441c8009184e0f52029c0150526014c10b8015229e043411881bd00ca025c15983210c46031405f84031dca0af400b82510f7e050c0e44097818e0f5492c875501d10196063810d04620ac4a9480530c46131c10b80152e4e031405f81bd283a28ec4c781af01f6091c201825d074601941d58a9a80cb188c20183a3283a2a5c1f14053802a0a22022c04522b202840298429198e13dc2978529229a562c03280972342467c8ce91990e12180435b85fd11b2236c3d588c522221a5c2e840978852331c29784f70a524534032958b0eba4444356809724e249cc34b8e3c812f01948bf8617259e1c248bd961f0d6e42fc31a4065937a0e52029c06513e6014a032c05324be10a403380970575014e21492a500a6353a022d159014202bc02280650852014e029922280cb497c02986ad00ca028c1c14065a2224c6413840538c1205e2022c0450172014c2998c9501ae0a0c88886ad26324754591405380a60222022c0b9008a325443f8dfc80a7078cae24045992a014c31680650a5214bc29980b9008a46fc5668447088a2e9c25280f51c7e4e1c013801681eb106c0c688ea80a714a429793190b82170cae2898b00a62a7c55b87ef1bb21dd41038c3715e238ec71f8585118203d2089c293192902e6ab8917f2ae244448c08697082102be05091592b1602bc8ce842923421c2431e919909fa02e2087c697192502e631e91990d6e467cac5919d10e6466c88894fd0d2e18ea057c0b90c7a45ec35b84fd230202bc3848429259e185cac591112c3e18d443988bd22fa232ca7e40b98852460a05bc0450fd902beac5917e814302848ac80af070a01146428267070a14bc55b8a8c815f45641c2957116f502860509159246a42c45bd80af04ce28b454640af84ce42c4857842b16f642147dd81f92306061c1bd832b066a02ba050d15904ce4214050917f2ae242bc5bd8fbb085607e49b0918306560cd40c380afa57e449a050c62f03e242c492f8276801b003450e407d84da204203dd4a524a2239203bc2791925016e25b948c80a7170421385c2802b044c00a82b480932e3c5b19729165d00863f48e0a802b06f408980210576007c03e886b0bb6014c11e807b021e045c053801500920f5402d91791a563db2024c02b0276528a00ac0b90029008600a823d003e01ec089810f022e008408c864b0542040a010c015004a014c11e8049003e01ec03e8113021e045c0508559159e145c05b8021005641043df817b066229ea010c02112260a84057853b00ee15242f391f4815f54a405788251a1a37da05bc015009208f400f807b00fa043c08b80b701730a8405640b7805641043df92128143044c05b40158226005405086ed016f5eec33840a18092007c03e8113021e045c053886b0bbe0aec050831703b20f2432540a182260aec00a925f00b6)) (q (ReplayFast.packedGroup 6 0xf0c1d584bd150e325c63c8c952c862f4c10f83fd02ea0092022c029001a0ad401587a1097a01143558683008d0116014800d05660fd415a802b0f4212f40fc80452582011eac380ea808b0854006822f005600a415992d907860ad404387a1097a1a4c9dc86a51dfe4b841ff807905de44bc32991ef07c211c44539757093e420a015c00d033a00a6014800d045e0e0a014c0ad001a1e7c02e93aa803701746ff400d8232011c0068d7103ba04940568045237215748fd801b008e003402291b916de02b49ee817700520cba00dc7931bb63ebc1948d9b053e2ad42ad8dd321ce37540c083f7016a3072006c047023202b4666824f001a016402281dd0ab632bc6e9400d808e02b4666824f02322b54197800d1b36011400d88390166288c078816d1ba6235c0fa80d7023a5a0a00dc579008e0cbc0068ccd015a093c022802b008e04646cd8ccd015a4b1c1278ad5069a46e4029816d1ba6235c274830b00361f6a006c047015a3334127816f02320a7c16682cf0586039418082ff124a00348e88faf0166045cbd3908e80b30a7c77c8926808f011c11f804727160dfc9c5812505ca016455441258232375c0238c930ff652246d68125027e38f471d878d15de0acc1e68d4d186a0ca410f8d811346037c5d2855b052238bca598e34827f0f3c15941258232375c0928139af9238f2092caef0232375c0238c930ff652246d68295091e30d4641802482330f9c666817f027e04941278139053e046416682cf07560844a28413987ce04fc0bf8ccd024a093c17381dd008a156c6578e2e824b04fc173822707ce46e40ee8367199a099c0bf82bd1b02050c09283ad05e60ca4bcf8e3d108220f49ee8165105620c41979537299a39d409c88af052a2ad48f64143827e0b9c1f391b902fe04640bb83bb1c7904fe1f381dd237205fc09f814302ee2bcc5778153065e09340124177a6b60f2c390820704220e84a2b88c90eb1050e1f381dd027e46e41b3806b27ba050a09fc3e7237233340bf824f00b20a2418996a482770eac1d683a11b5904e617882e715263604bc383e703ba05fc00e91b925da0ee4b9481191082049418383051056065ca6685e70bda177c00d8139027638bc22290ce82330f9c09f8119065d04fe173817f296238741e489272b9e0aac39484671c6a009426681c3247504661738d4d2f0e0f9c0ee83672e52210441181b305ce05fc4928e3d22f21b5405484531c6a0c7c1788119064d01661a6813f015a333456a824f00b207740228ac7124a054c5799747065e488436a817702925bea09fc047150e1feca448ac7027e0ed41d98af327ba29c209fc047150e1feca448ac715de2bc43c98a59027e5f242478af314e21b5438b82910d522bb4b248ae8827f065c2478a7080b30d341f3817f075a333412781dd008a04fc420883d104620c40bb8059032e29c49ee8af30daa0c920bbc2f111ae380a02cc38925ea547414a8aed15e60b3c02c97a705b905969ee8047045e02b4492834d02870cbc0148044827732a49e58241052a544c533402980520494029816b23a635c2092cd9b05ce36b2014cab915aa00a4563411d823a0a1c02c411d845e0474189828a823b011c11793dd065e46e4056824f16de41ec08cc149008901669ee80592b0e045e02395b104e101660238059015a2494023822f015a0df42258271049e4b1c16896452a92015c51985df0f065d3a02cc025045e011c0568a2305260a2c02c97c52c8a19845e59295099a10e42d2920c821b528c14940c59b4e0ca46bd40a19a7635c41948dd880fb065c1024047808e000c36f4047a9da011c482807d26660f34062810d1b5e2b1cbe480a10aba0a446d396491b55043699983cd018a08749c5834d2f9201ac029816b1b0636046c2879313460a446bd96491afd03161c39332808f2414a76807d008e351c5548d4d1a5e353c2478d2301a25f2411186790f262fe46a881970e2e105a03ed6ef296e522403e8b6280a705241d980f0808f011c9e5829519520904a5892c7091e03146918b631a5e353c5fc97c92a1235440298828818b4f2c14a807d26664e2cbe483ab070e0d340358149018a360c1a58dae818b05249c5834d26660eac0508025190602c42cd81f31b5902866c289d51b6101f65d397c91bd9014e419944e808f011cbe48420808f4a24b77872f091e4ccc9c5805307560f0c1a683770292011c03580f102d6330c16f8d8080d72ae45788aa9158e0ca4579405394e230d416f8be2808f36b456382df199d01165c78ba505ce2962015c313051100562868312801700240058069023a00248888025017e002c0349529002a0abc02290b12c3e324c0158293159601fc1d380ac808b00240058069002a0abc8888025017e4ee456583a7015a002497c83211d2100560049111004a02fc06380c51606453410c80152772456405682b323022b2c14f82a309a619c47ef89451296059417082fb073a011c1a24015843200248a69111018e002c03490b10012529405681c7002900aea9893b9128d00560568c1726b63fa2005c117001200ac8ac8015008a528c0058521204a4604246917c801700248ac95490c16176cab8917f2302460c8bd800b22ce4f8cafa404581ea0056004802b1f7600248ac92c30bc617e42ed943f09ee4ee4a9880bf01420114088801f0216) (q (ReplayFast.packedGroup 6 0xa465840b78daa077c36792f11c490286a948af114b215740654029907a203442287d328b202a4067889d056a01a414a82c104bd000e02980a12a5201241f38a230756016441e880d0006003415a82951a1219c407586ed0052162c05b80e507a902de0018cbf06e6116c96f402980a6028418c82b500060eac6848671001a54a402483e71446016441e880d052a03ac37687110cfe211406e8d99019a10d40149171016e16fc18b8337122503ae00691f319d103962c593ef0179037600686ed09660eaca948d99181e28f45218aa91ef22fe2050c00301421ab2062c00d008a0412050c4b3015254a402483e71446014c1d58059108a1f4c3f580c5044e0282062d529001a2aa453897a1078a41da050c00d28b204146588be3169e07ec16c405380a60034884405385760acc0018cbf00920f9ca94805301422a5c06481a32f82031423d8108818b0204116834e8143000c65f82bb063201241f39529001a4f749c08fff21a60ba41248be10256435c0a6818880a701241f38ee51072014c3784059801a0fb41f5822715e1014e86981b927010126a94804900b22b54029806b84462e3a029c3190092028437480591ba2000c6848dcf1f5e34ec6ed952915aa00346e6859500a637540358c1d152e02c406e805a80d7169c8f14053809201646e684b30f3e017466c80031a12373c0358ddb2a522b540068871089a014c60e8cad01520a5484a40a1809201643cf805d19b2000c6848dcf1bb2376c18c84b31b9a02846ea887113523072050c20103962e3a035c04900b2000c6848711171e376c6cd80a11bb2156c6e994dd21524bbc53a4059a6660f0c247886d0b164ccc1d580030d5a53dc35e8683096630f4a94800d00d6447c87e80b1008a400c0cb8a7d1b6236bc6978b830b4615740624049af9201640018693141654a40068cd915aa4f747ff8d3b183a01243418dcf1b5237346e8805b0162165c3e680530fca3754b8892eb1b3503763e6814f2d21035600184b30d59032ea9489a915d102ae00691b280cb2e94b4b80cb1c7a16b40658e3d0f3638442e080651bae02ac71a80d5186a164471d800d019638f451184f1108a1f4c3f5819909660024577953301620ebcaf294591b5a081c9ad8cf2819701946eb80d5186a02ac71a800d0b26032c70840d59c2201946eb8ba5015638d49ee8e3d0e2a38ec2c78d4d0daa3312032c0ab00c9032e1108a3702c20ef423c880a815702ac5d240b98b325aca055c2011c5e156c71d40a781ea020e041800b001a029ca9480dc8107002c00680a70172031c00f8111021654c41338083050203541588202810702e400f80bf010654c44b3810b0222031c005800d014e183c883910b220a2d6c065904120ee02ac188910f08d2351205cc0b91a26288c006910701734f6403f80092f7608c454f80b901b5037688b911b22321c240b140d5a22e438488c910b0d2a0bf205ac187173500dea9480370d5a02d4069952909cd02d69c58a230a1a1314259938b0f3e1a4c35584a10cfe00348d491a7236646c405a8267078222fc45d8853118a26e481792470e3e46aa05ac00d2a5201a45ab87df192a322c63f894f150d02b602681270f4901e6290956e80e70cac19f405b8162016a032c1391c6a1e8c03295171869019671d81bd15de35343c683bf0daa114c0588e1080bb000c9d54059800627fa029cdcf001a0e4ca3993cf00b5012610f82271839011e9809650808b033c0688cea805700348884029969a0ad41528ef6801b00340148267005602b403f83231bfd00ae00680090052099c00f931e805300a415d800d005208640568009004a00ac029800b00124d5c10c9529195210f456081c71e8500ae015800d0052086405682a116060114004952904624c7c8aa80a700e609a4b0f8ba51a9a36b46eb813b06a63602015c00d005208640244029801a002401480ad008e00ac029d25f263d012605680092a564f7a023c0dd00120b341578f688057003401480ad075600ac6378d3b04d2348c0238241031d011e0af8b62805700341d58029015a00aca9489df008a00249ab804717062e945c78b3f0f2e09a45b78b7500920bcc420883d105620c473a898d0681011e0068029015a00249ab952913be01141ea83ab0056002c06e8149046207f47b483d105620094a1f80bf0c663efc846404581ba507414f9609001208c47b488f321b62d6a015c00b00124d5ca948c1d186a2f4c5978bf9138a1e5c134836507de301c420882b005630440328b4880572cbc0b582f32ba230da014c1bd001b00a49c5802b001a00a43d0822f008a014c3558cbf0cfe011c3ef8b01066a06b400c82ad01aa0f0c0d340478052011c9994053801a0e6c022802b0052003411783c307ea014c10a82eb0329014e022800d045e0abc01483f5079e0f0c01592d903f2021c25e82b100b20dfc73e8321063a06547e2866d09aa06ac0a48a4501ee2962022c02b001a08bc0148087097a1a4c15983f525b2011415880530d5a239c0fc868106fe39f40be831d2d4244bc03c8fc505de194c1c54059801a08bc01592d9005212f464b9643211e1b5464a4053801a08bc01484bd05660fd402282b100564b6415a80870f42011c02981f90d4a04f47e2826b2b0e500c855839080a71e8465f87df2b0e06b2023c00d045e00ac01492d9079e) (ReplayFast.packedGroup 6 0x2c25a807b00aa0d34a948e1f16925bdc70b406780f6002401a8d07138a2a7c2d1858b0016020ca9480a900ce0ef417b4067801a01541a68a6d107e237442287eb010654a4a2487450ed21b4446a8067246602e41ab405b8106257403d8035173608940068055069a382433c88d513ea2e6c1188083001254a470991ff0aba50d470581210b46138a01ac07b0f2e015c0068055069a002c02d808100fa021c5cd8e09197a211441e883f101a237401a80c71c1e27d4118805500fe020c004811b052e036423080a1181a036c2c581e92041028602a807f2295021e005805700b6020403e807b00aa0d3425a8b9d1c3608942c787151f3a351a040ce21096a385203ec05700b601ec0068055069a020c00486671736382465e8845107a20347bf803590761fac7078715173608944fb83d7001a015403f834d0016020c07680bd185623d44708a3703320ec40e28495015200d4096820501f605a431c407b80aa01fc00580831b9a12d44ae8dce80af0024a4b405580aa015c3168083046200245374057814e015c9c58055047608c40058083001254a4a4b93d30eee1de47028293286a031c05f807b0242436c6408303026e08349db82fb07aa035c1258ce501462d9c25a8b6c80d72234705405780aa08c404180090f0241ac11881710015015602a82310016015c0b8405b8106257202bc08305110156041826e80930f6403e403b8106248a01bc03700764f6402d403b810600ec040805500ae021c01b828110da00741be803f27ba4f44116857f0eee177c480403f81063c0201dc037007600fc02d403781060124035805d10da021c0508083006e4a82035c037062621b402e806b0106139c011965081435a945b7406b806e020c189919080bb0034883405b8106016c1ac82ba80b7020c043828710da01ac388805b014217143bb805d042a3adc15d837d019a5ed202ec083010e0a0416982bb09b20df42ef831d2f6a235cadf805c8143020c043828700d61c44140886d041608b416982bb06fa033446b805d80ba41dc88a90170376155202dc083010e0a1c035871110da4b343cd85c50412082c05089b300b50286041808705020b4c966846f06fa0b145cc82b50cbe44aa035c86d0f061de415d85c527a208241be97b508de033202ec083061d016ea3e87d7023d012601b8312808b020ca7440298006019200dc02b0f3e131400d82330052387c6a38b9d0ab6157470c8e1725e25794a598c2d1c420a4470d4029803606740058003001a00a45cd8d291c262b94674822326261f2c437855b17de5a2c7064029803608cc0058003005229645b18ba7008a39dca3584bd07862ea41d584d50b062e0c36a878d016206fa022c19d169e002c0018233010e00ac262800d00b6002c52c8003167e003473b946b097a2ea41d587df165e0784120880f1a2d00a600d82330006002c0158087098a1e7c00680451552012402d8e7728d612f41e18af3005229c4563880f0b361fac3f0404995e22aa411980031cee51ac25e83c315e60eac26a825b158d011600d819d00561314001800d0656088c0228c9518ca017400184bd009101763e5880d10de156c0574045844600ac262801b033a0114001800b010e003403781070f96203402d87df048215f468b8cf50ab65374677405b81a60c847eb8fcd091611c47c992471f9d006e001800b0056006c04384c5001a31fc56a8b8f1b9a373c035806f01a2041c3e787cb1002203402d805d0142034c7eb8fcd091611c47c984f51f9e3364983924708ba2e5a050c00b003600ac00184c51b9e31fc56a8b8f00de0344006806b020e1f3c40087cb101a016c3ef805d869a000c63f800d0482345c13f8cd90c5e12b202dc00b00362b54006800318fe2e3c03780871fa10126006800b009213549898c2c809300340248bbe80b302c4617401b80360f9c029c003070500a60018a87001a4eac3ef840f1529006e1f38003001601643ca8369003600dc9ee802900a62a1c0068dff20d6100c8da86d30195014e00587950056131400183e706d200340298d0f11be34a405491b308f232948d540538006003426280d1173a014c6454049801a016c5ce806f1915006e01584c500b2000c1f38369001a002c3838f1f108a1f4c0438fc91a5213546268c8f0092006c05880c480b3002c5788003001a002c0438c95174e014e1b793a88093380c52c402995e638fc0148ba91352157471540299c2a089c006800307ce0da41f988450fa654a461c805b1c420124014858b0b2e171c68484c51c562c641009067219900a60068e15187202c45488db100060f9c1b48c9700520eac27580f28053012470a8c390162089c006800307ce0da41f988450fa6325c454802919ed012600682271c2a000c1f3836907e621143e98c3900b6388434180b1017a2a446d88049061a33da024c003192e0034014c2631751000e001879f00b9000e06a80032a5201241f38a2300a60eac02c800d014202dc0148cf4816f54a402483e71446014c1d580590006028400680b700522d3a05bc0e52a5201241f38a2300a60eac02c80030f3e20fc46e80dd01d6157405b40ebaa5201241f38a2300a60eac02c8003014200340148ce881cb54a402483e71446014c1d5805900064f74050800d005233da06ed52900920f9c51180530756016400180a1001a)))) (q (q (ReplayFast.packedGroup 6 0x14e88c91090e6e446a00dc01b00024ccc029401b8006026c00d805d0732070200dc6ad0966026c260800300362c04388409b801a4ee449793b90086000c64a8437171900b67c884791f7100a60a2802d030e00a400691a68053018489d8fb1003e3ec405580292ae21a5434c91b080c33ec403095711cfd021e00f864916e6021c8d840958f2e26aa049c0e1098102360678197032604d2045c4ab075a0ee460a40879a862cfa037c77500dd01e602080cc80e7093c07d40718252115a037c77f08fd019e01b8292809b2ea464b806f00f9012e00693dd019a16b40a69076807300940ea8e0a806747bc01c4001801a012c00086ad096600c6349801b00520dfa000c03300024f740f2803100e2026c0398067009a07dc24f835f079a0324043837c80e70004020803303ca2d2c018804b27ba06cc03c853d00e60f2404f923880e7472c8f28fd702aa05049768073232901e658d8dcb23d101c600081e5006608a4033c00100964f740f283ab01525714436806500ce4b2c2598dcd28464754674404d8e16491a025c04b0002010401981e503f22d2c9ee83ab069a14fc9e895c510da037c324877909660a0c9078ced0cf6374458d8c60809700040f28b6a80674ee400081d303ca01040ed90212a6214e4018803311360002019d3dd051a000c88c8141148648e2018c1ff015d000605080cd0062003401f800127724b0c14685df26a64ee4a98804d20ed0006006911900f20034025807100620abc000837700660f54385910b0e56022c8f3400180f200fc018804b00e2000414680b704ca5d742ed85e70c560ae4373408b88e24bec887404b806200fc03c828d001a028405b91190002012a038c079001a03340384079801a00c40fc8283019a00fc13390772216446c7d690e1136e25aa038d11709be113a026d1171f5a4414ac9911a80030af415793cb00620a34038800d123603341018267075602a488590f720ee445c8828fad0f92443c40992470bba17b4000804d0e5e1b9c3ec911a8003194c83b8ef5090e44542b9891d000101c6066800d04060abc050911926a617b4923910b21ee1f24887404b894e3ba2000c0010b3900ce01882af001a0334101872f00960a3419e8033009a442c88c847d090e44445f086ff2229013610191192216276496a40338e5e080c019404b81ae00ce88c90f72216443c329962880630034019801f019a02dc7d69077006207e488d93b92216012c87084310fb24412025d10b1f5a013c0fc911b109a25aa018c01f1f5a033483b8031055e43dc019808d0152445c02580432ab2446c0c382732b263a94870910526124432025cfad221614548859119222e17ec3298ef50b160eac483800190aa1f0442592b5030e242c6738001000e012c026821f039a0a72019c08d003e033415780a1016e44647d69077006200cc88d81f92aee246c3ef911722163dd40c38c0b0a2a212c4408071221e22b4272921880e311c43d9863102b900ce0669077003e3eb415780a1016e00cc3ef8071022e442c3ec8f75220901c688b87df012a038c195833525764412019d1190da2007c0669077055e43dc04680b7017a024c045809b221e01c49dc803280e310247d690e1009e41dc0188653046e02a403c910b016a11c40384093803e3eb405b808d055e43dc0669077017a438402786d10062446432982370152045c88580b5080a00cc084910f08e2024c038c7b32ce230ac4258857015a1e9458e814700e2087c0cd87c909720f72084c2eb2b0100ce88584050da23eb405a90e122321804329823722261adc01988090fee091440b910f087a14ec6764033a2163eb44298032817b18bc88c86530b160d341209403086234d413e82bd220a0cac40189691076206c40c8889100e205c14d8299221e532c045881f0e4e15cc88940b586f23fbc28f911a811b007c06682af0756003405a808d017a045c021808b058e446488a8fad21ee41dc88790ff046e00c420484751856382c0db81b50232446c300873512c619bc2b588c3256a215c05681b105362c74248959b0cfa203c41b810902460e3208cc03121ee08dc0fc85270fbe445c2729113221a04b42a183da811b0754101911522323eb487b910b20ee121c0c38e0b0f5a14fc0fc808d02b902d6006801f019a04640ba8fad016a41da08cc00d2229002600484e680c70024031411780120d52088c00924f9042e00483588213002409841078012124a082c00903a1002e00591c8800b002c00240fb8016095207ac0090f2103ce0048c5081e3002438340ed8012186a075c009232103960048b2481bb00241d240db801627aa06cc00922c5035e004876e81ab00246f840d180123152066c0092f41032e0048d28818f00241b840c5801247e205fc0090be502f60048d6c8173002c72440b78012561a058c00b2a1502be00495b0814f002c68240a380124b32050c0091dfd021e0058a4e8107002452e40818012294203fc00915d101f60048af280f7002452c406780122b9202dc0091621015e0048b0a80ab002457e403d80122aaa01ac009099900760048af880170074004d52900ca00d400580090cce2e6c709855d1c160804228400b80ae002c041895d0101002602d803500122a7c9e98d070b461de402a97bb007a4ceca1f80670ae6090c5cf4055806a002454f85a31a0e) (q (ReplayFast.packedGroup 6 0x4f7429989890b8a081c07f8b1700562e6cb28893700c100ae07884b31072288c006806120f602cc0c38b2f00f62e8c2c882c8804f00340114019800607e437086e3003600d405385ad0f3600dcbe4838306fa01cc1464009806e0a32001d3dd0b5a00a43cd85c5041608243ab871b0e3a03fca7a93870176000c074802b007a036c2a8860d25de18f4006800914863512001d3dd0b5a00a43cd85c504121d5c38d871d0eba0f3c07f9387017632a400c8553195e10fc2d6879b0b8a082c00d93dd0006012406e8117073d000e1be8b6f01463ff4144809f00050066a7a8cdf004e0ad4895801100320c5404e403d885e12c423283f11ffa14e2015c5db0b5618b455983f1096100a601a801a804f0284066899c803b1d5c811851a8037344400d845b1a224f7404487ef0b1637cc98c8027005630ac0128dcd1c1600a45cd801d0082338c021401d804a00f400e8365123d010688883ab0b163e8407c818d2d66523c05f402b9a220104052802b097601fa02ac36d014a03c402a977d172612ec17382c88083344400d879b0b9208249ee80890fde37cc98c80410f0645445c083ab0b1613b455881510aa60ea402c808903ae44bcb5096a3000211ac24286950136401a02cc0f11a9e34ec2ae805d01022cac25d82e721720b22020cd1100361e6c6f980411d2a1032020cd1127ba02245c0401ba7ba34443f780590036012c044804113ca11dc17a85130a2e1214802401b80b234449ee80890035016605687ee80af0004047405580b6020c2ad8056809b016403f4041814a02240a6804100fd011e9ee879b008e059a013d3dd007e044468887ef294602b400d800d004d01263ae875729ea0ad41698ade8087382c5cd8c2b029600946e690c30aba010c02a8dc70129011634d8062805316b403540278012455a005cba9001602d4bea800b808a00a471f837d0ab638cc2ae8e2b040238e4024807d00ca01146ed8a29107a203442287d307ae088c006870129ba009c216896d1c424b1c82b8cf7019e08e41208caf009a060c17c8191033230e411685af00160f240f6404d80fa01e444e4045805221b42c580450093013464b8065001a38fc00f82a6808b0ddc2478d851aa238fc61c9333078636c43f082f318521f9a014d38b00fa01946ed8a291086234441e880d0f2e0f5c1118a19142a00340148fb100da061c0c18045012630e40388e21296233dc33d80cf26620be4048808d0ca61cf470a404580fa01946ed8a29108a36c43788049016100a66a880290de201140a480b0808b41ec0859132805303646a8802920f617d4022822d03460d3a014c145005205247158c390b5e08b40d189f1069e02ba03cc0791c2902c60498c3880931fac0cb80ef0091024e9ee8e3f016e00349ee80931c2a15742ad8e2b1c6616bc97880230eee030406480b1004e10fc0054093a7ba00340498035222102de9ee8ba8816b376c1b28d508047002401140ad8b5a00bc551845b001a25f2055c6070349021e33280c28007000c04340a98006043a032c00300c9029600180de811f000c047409f8006041a042c0030109026e0018b368133000c91c4097800615e203cc00301a101a600191fe80bf000c947405d80062db201ac0030069010e0018e60808312ec26e402f8eaa169433282b2802f01e400b80890a6214cc0fc802f0636446402f9110805f14cc021925f005e01049fc81f90a5614c427b801700ba445488b90172226442c882859d025e212c1f48881221e554c2a0844880bb158c24d856301323ff40ad81331299010e0fc85330a6213dc00b811100061f7c1468c93014a010c02e8fc322c2463431b90f280bb1a5c331915f21e2136c7e04043851a445c7d690e122163c8c19f4041802e0444299853109ee00bc00691190046442c477884b0f4e44340fc852b1f5a445c4329112802f130c0ac81570a5614c429984f700824f740fc834d045a4f44a7d886d0e160df43c5877909660e0c96282bb0792005c2038103032a3a5c88c80232fc201a484980c5133e0f7a004d119008601740049017090a444423c809b0086025c04f911b0352443c205910c813f0544887409b8c16321c0214009aaee002204bd11700bb034c88884852772405a021c04301a644442428481277240e2021c0fd008610dc004c05d0011017e001805f222d024e00180d480bb010c212886b00f200042ee85df020a16bc4869045045a4bc429c80e50436067c3bc80b9087e1062004c009171a0172031c6952231017e34a806480bb24bc0894031a532132a016c02d079e0da41c1805c805b4f742d6879b136651eca3e802d0022010c3eb933307060da41a883d2805b4f74031401f8c92000e00f80028037009404b400380061ab425980310059000e001809f0036017c06980a880bf006c001809f2025000e012800301963eb2016c01f005a4e2c001809a805b027c016801b09f500b6001802d00be09ec209405f805a024c04f801b00061a4c05580d300be40a48f2827501ee03b2055c01b202500b604f801f003600b47e14093813e000c9c5801f0036024c5bf809b957e032c7d84093813e000c04980e70f3e170400f938b0056006c0708a3d01362a3a049c01f013e006c04980a9801a11b204fc5b10ce2006c15a409b8056006c00180c7059612dc1ba8b428037006c00fc003003d) (ReplayFast.packedGroup 5 0x61c78540199c9e41da007c00d00ca4464000800e8027080c885899b08390016ab88005002307e4054400f8cce002a002c0972b161824007800308760012007d58b00060aa4002c00d1485000e0328003004a0012001c0030cce003488c40058002026488c40038016000600d80050b7e0f94002879b002200043a480aa80030064007800120f6004c00280110036034c001879b16be132400e8acf03dd007600285a500064f740508cb907460e5c27740198002004c00780050022006c06985a50b7e000c3cd93dd0f0620bc5af875f081a17640508acf008d0006009801b000a004406985a500061e6c0fc8b5f00021e0c36b88350e020f3c1be4001800a1694001801b0022034c00981f916be003c2df879b003200040b9401981a61d648a8871b076e084c1fc84a305c5004e007801b000a004406980031c16004c00c801d00024cca00ec1f9079e1b5a00cc01b000a004400780031c16004c069858b27ba0df400c83ab00021c0402a401980260044007800307060a0c1be81f927ba338c83e8caf173e4dbc04582848003000437f856f159d004e007800320f632e41b6401180064f740a680050036012c01a85a50b7e000c3cd93dd00320044567802f0ade127c847875f26ce0034714804d2075004600285a50006108c51084250bba177c008801308ca13cc865900b08f2435200cc0031545003e00193dd02990016007947b000a1e6c3ad871d27f6003c15d4005801e26cc007879b28f633ec3ae8019266e001400193dd105e03d4497800d182e442200cc00f2492001600793dd266600143ae80f503f24752002c0870d12003c00d879b006a094c347875d000a019a007c00f0f36171410493dd0006022443680290002007422d8423084a4e1c16e85df002613cc4bc85510031007600180270071006616e800f000641bc000805f004601da007c00f0006006c01580192946034c147886d06d1006600c802b00061e6c0168021003a21b41b640218f3600ac0078beb004100b6015800f08de1e6c219834316dd003e007802b80064f740f3400f8f36003c010c43316dd003e3cd961700560d1c237879b0eae01bc00182dd1562006c016938b004200dc2118035084a176c007801104c21f5c5de9030806f0d1c237851b01e60d8c7d8402d80560d1c237802d0f36095c06d80e90c1900b600193c50219008616e80030f3658c44878c5f0fae146c010402b8e02000c53d4019a556000e00186e30b5a1e6c9ee8019005600dc01e866106a200fc016805713663d2201ec0191972288a01bc003003232e42d6801b006e59447d880cb0dc6023a015c0191972000c2d6801b0f36))) (q (ReplayFast.packedGroup 3 0x4400380050005002600a8007801a099c83b911722320064032800f008a44440048fad051a061c003910b13120d6ca989113123a445480b8b0d025a045403a910f00a21b6c88640078bf6577c2f0884b000e014442b910d0afa1b6c2488455221d002600c93d9222e004c14090e10c2e000c007801920ee099c88582032956445c1408065008a444406c801b0076002200dc2bb216a006c1e7891106ee0f0c0058cd102923e6a00dc00f06fa235c0048a7b0d1a40d200cd117001e2cd488d40138006132c8838293003203ac06c90b4800b003488c80052216180c13384cb00620a0c01990771f5a004c8708855009e) (q (ReplayFast.packedGroup 1 0x1400191172212446415d806500160114029873b222204ac88a4003800e00340014007800a005c080810b0525000e88d8003001e429a002c0070012) (ReplayFast.packedGroup 0 0x68001003e445c0078068800300040068003000a002c0428052800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35772 : (runProg 6 (evenMask 217) (s35772,get4 s35772 0) p35772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R Z6887 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R (R Z4562 u36 36) u100 100),Z7629,(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),(R Z5110 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z5746,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3697,(R (R Z7044 u18 18) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1004,Z4767,Z1004,Z1004⟩,⟨Z1938,(R Z5259 u102 102),Z1938,Z1938⟩,⟨(R u127 Z2837 127),Z5842,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z375,Z3881,(R (R Z7195 u18 18) u82 82),Z375⟩,⟨Z1274,Z4876,Z1274,Z1274⟩,⟨Z2141,(R (R Z5479 u102 102) u124 124),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R (R Z6190 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z568,Z4188,(R (R (R Z7276 u18 18) u82 82) u118 118),Z568⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z4991 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2342 u111 111),(R (R Z5614 u36 36) u100 100),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3256 127),Z6659,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z6908 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4593 u102 102),Z7669,(R u15 Z761 15)⟩,⟨Z1758,Z5141,Z1758,Z1758⟩,⟨(R u113 Z2623 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R (R Z7093 u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),Z4812,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2009,(R Z5284 u102 102),Z2009,Z2009⟩,⟨Z2883,Z5967,Z2883,Z2883⟩⟩,⟨⟨(R Z404 u88 88),Z4004,(R (R Z7217 u18 18) u82 82),(R Z404 u88 88)⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z2167,(R Z5510 u90 90),Z2167,Z2167⟩,⟨(R u127 Z3154 127),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4336 u102 102),Z7382,(R u79 Z646 79)⟩,⟨Z1494,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1494,Z1494⟩,⟨(R Z2371 u48 48),Z5660,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3299 127),(R Z6734 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z6961,(R u65 Z66 65)⟩,⟨Z917,Z4698,(R Z7716 u118 118),Z917⟩,⟨(R Z1812 u100 100),(R Z5160 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2686,(R Z5789 u102 102),Z2686,Z2686⟩⟩,⟨⟨(R u86 Z281 86),Z3800,Z7130,(R u86 Z281 86)⟩,⟨Z1150,(R Z4836 u124 124),Z1150,Z1150⟩,⟨(R (R Z2055 u36 36) u48 48),Z5431,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2946 113),Z6026,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4044 u124 124),(R (R Z7235 u18 18) u82 82),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z4928 u76 76) u102 102),Z1382,Z1382⟩,⟨Z2189,(R Z5539 u90 90),Z2189,Z2189⟩,⟨Z3200,(R Z6379 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z692,(R Z4420 u90 90),(R Z7523 u88 88),Z692⟩,⟨(R Z1526 u22 22),(R Z5039 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5690,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3359,(R (R Z6761 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R Z7014 u118 118),(R u65 Z128 65)⟩,⟨Z966,(R Z4748 u76 76),(R Z7766 u118 118),Z966⟩,⟨(R Z1919 u102 102),Z5191,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2750 u118 118),(R (R Z5814 u102 102) u124 124),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R (R (R Z7174 u18 18) u82 82) u88 88),(R u79 Z340 79)⟩,⟨Z1199,(R Z4857 u124 124),Z1199,Z1199⟩,⟨Z2115,Z5459,Z2115,Z2115⟩,⟨Z2997,Z6139,Z2997,Z2997⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4092 u76 76),(R (R (R Z7255 u18 18) u82 82) u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R (R Z4968 u76 76) u90 90),Z1404,Z1404⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z5563 u90 90),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u63 Z3232 63),(R Z6563 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R (R Z4516 u36 36) u100 100),(R (R Z7562 u88 88) u118 118),Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5091,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5719 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z6819,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z6894,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R (R Z4572 u36 36) u100 100),(R Z7641 u118 118),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3704,(R (R Z7049 u18 18) u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4775 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1942,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1942,Z1942⟩,⟨(R u127 Z2847 127),Z5856,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z379,Z3886,(R (R (R Z7204 u18 18) u82 82) u88 88),Z379⟩,⟨(R Z1285 u90 90),Z4882,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,Z5487,Z2145,Z2145⟩,⟨(R u44 Z3085 44),(R (R Z6199 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4214 u36 36) u100 100),(R (R Z7287 u18 18) u82 82),(R u44 Z581 44)⟩,⟨Z1468,(R Z4999 u76 76),Z1468,Z1468⟩,⟨(R Z2347 u111 111),(R Z5619 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6695 u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R (R Z6914 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4604 u102 102),Z7677,(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),Z5147,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3763,Z7100,Z247⟩,⟨(R u86 Z1059 86),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2024 u111 111),(R Z5310 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2906 u118 118),Z5991,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4012 u36 36) u100 100),(R (R Z7221 u18 18) u82 82),(R u1 Z411 1)⟩,⟨(R Z1314 u18 18),(R Z4906 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2171,(R Z5515 u90 90),Z2171,Z2171⟩,⟨(R u127 Z3165 127),Z6255,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u124 124),(R Z7503 u88 88),(R u79 Z657 79)⟩,⟨Z1499,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1499,Z1499⟩,⟨Z2380,(R (R Z5666 u36 36) u100 100),Z2380,Z2380⟩,⟨Z3319,(R (R Z6748 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z6978,Z88⟩,⟨Z937,(R Z4732 u124 124),Z7744,Z937⟩,⟨Z1817,Z5166,Z1817,Z1817⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z5796 u102 102),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z290 86),Z3816,Z7136,(R u86 Z290 86)⟩,⟨Z1167,(R Z4840 u102 102),Z1167,Z1167⟩,⟨Z2066,(R Z5441 u124 124),Z2066,Z2066⟩,⟨(R u113 Z2955 113),Z6071,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,(R Z4064 u76 76),(R (R Z7239 u18 18) u82 82),Z471⟩,⟨Z1392,(R Z4953 u76 76),Z1392,Z1392⟩,⟨Z2230,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2230,Z2230⟩,⟨Z3209,Z6423,Z3209,Z3209⟩⟩,⟨⟨Z696,(R (R Z4432 u36 36) u100 100),(R Z7528 u88 88),Z696⟩,⟨(R u86 Z1534 86),(R Z5046 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z5705 u124 124),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3380,(R Z6794 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3666,Z7021,Z141⟩,⟨Z975,(R Z4754 u90 90),Z7814,Z975⟩,⟨Z1925,Z5215,Z1925,Z1925⟩,⟨(R Z2775 u22 22),Z5822,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R (R Z7178 u18 18) u82 82),(R u79 Z346 79)⟩,⟨(R Z1203 u22 22),(R (R Z4861 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2125,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2125,Z2125⟩,⟨(R (R Z3014 u90 90) u124 124),Z6154,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4104 u76 76),(R (R Z7261 u18 18) u82 82),(R u15 Z517 15)⟩,⟨Z1408,(R (R Z4972 u76 76) u90 90),Z1408,Z1408⟩,⟨Z2300,(R Z5571 u90 90),Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z6590,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,Z4534,(R (R Z7566 u88 88) u118 118),Z719⟩,⟨Z1617,Z5096,Z1617,Z1617⟩,⟨(R u113 Z2532 113),(R Z5724 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z6827 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z6900,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4583 u36 36) u100 100) u124 124),Z7646,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5128 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3727,Z7067,(R u1 Z211 1)⟩,⟨(R Z1021 u88 88),Z4801,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1977,(R (R Z5272 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2855,(R Z5868 u124 124),Z2855,Z2855⟩⟩,⟨⟨Z390,Z3980,(R (R (R Z7208 u18 18) u82 82) u88 88),Z390⟩,⟨Z1291,(R Z4887 u124 124),Z1291,Z1291⟩,⟨(R u44 Z2149 44),Z5496,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3093,(R (R Z6210 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4244,(R (R (R Z7292 u18 18) u82 82) u118 118),Z618⟩,⟨Z1478,(R (R Z5003 u76 76) u102 102),Z1478,Z1478⟩,⟨Z2357,(R Z5624 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R (R Z6714 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z6948 u88 88),(R u1 Z37 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4622,Z7688,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1785,(R (R Z5151 u36 36) u100 100),Z1785,Z1785⟩,⟨Z2665,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2665,Z2665⟩⟩,⟨⟨Z262,Z3771,Z7111,Z262⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4820 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2029 u111 111),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2910 u88 88),Z6003,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R (R Z7226 u18 18) u82 82),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z4912 u76 76) u102 102),Z1364,Z1364⟩,⟨Z2181,(R (R Z5523 u90 90) u102 102),Z2181,Z2181⟩,⟨Z3182,Z6311,Z3182,Z3182⟩⟩,⟨⟨Z669,(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7509 u88 88),Z669⟩,⟨Z1504,(R (R Z5024 u76 76) u102 102),Z1504,Z1504⟩,⟨(R u112 Z2390 112),(R (R Z5671 u36 36) u100 100),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3325,(R (R Z6752 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z6993,(R u1 Z92 1)⟩,⟨Z949,(R (R Z4737 u76 76) u90 90),(R Z7752 u118 118),Z949⟩,⟨Z1892,Z5172,Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R Z5801 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R Z7156 u118 118),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R Z4847 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,Z5447,Z2104,Z2104⟩,⟨Z2965,(R (R Z6103 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z481,(R Z4080 u76 76),(R (R (R Z7246 u18 18) u82 82) u118 118),Z481⟩,⟨Z1396,(R (R Z4957 u76 76) u102 102),Z1396,Z1396⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3216,(R Z6487 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z704,(R (R Z4474 u36 36) u100 100),(R Z7539 u88 88),Z704⟩,⟨Z1542,(R Z5059 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R (R Z5710 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z6800 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3682,(R Z7036 u118 118),(R Z163 u36 36)⟩,⟨Z979,(R (R Z4758 u36 36) u100 100),Z7831,Z979⟩,⟨Z1930,(R (R Z5226 u90 90) u102 102),Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z5827,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z356,Z3873,(R (R Z7185 u18 18) u82 82),Z356⟩,⟨Z1235,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1235,Z1235⟩,⟨Z2133,(R (R Z5468 u36 36) u100 100),Z2133,Z2133⟩,⟨Z3018,(R (R Z6174 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4136 u90 90),(R (R Z7265 u18 18) u82 82),(R u15 Z531 15)⟩,⟨Z1412,(R (R Z4978 u76 76) u90 90),Z1412,Z1412⟩,⟨Z2319,(R (R Z5598 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z6607,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z723,Z4550,Z7601,Z723⟩,⟨Z1630,Z5101,Z1630,Z1630⟩,⟨(R u113 Z2536 113),(R Z5730 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z6846 u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,(R (R Z6904 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R (R Z4587 u36 36) u100 100),Z7660,(R u79 Z754 79)⟩,⟨(R Z1734 u36 36),(R Z5136 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2606 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7085 u88 88),(R u65 Z226 65)⟩,⟨(R Z1045 u22 22),Z4806,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2002,(R Z5278 u102 102),Z2002,Z2002⟩,⟨Z2875,Z5958,Z2875,Z2875⟩⟩,⟨⟨(R Z400 u88 88),(R Z3994 u90 90),(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),(R Z400 u88 88)⟩,⟨Z1298,(R Z4892 u124 124),Z1298,Z1298⟩,⟨Z2153,Z5502,Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R (R Z6222 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4316 u90 90),Z7377,(R u15 Z622 15)⟩,⟨Z1482,(R (R Z5010 u76 76) u124 124),Z1482,Z1482⟩,⟨Z2367,Z5651,Z2367,Z2367⟩,⟨(R u127 Z3292 127),Z6723,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3604,(R Z6955 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4652,Z7698,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z5782 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3794,Z7122,(R Z272 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4828 u36 36) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2040,(R Z5425 u90 90),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6015,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4032,(R (R Z7230 u18 18) u82 82),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z4919 u76 76) u124 124),Z1371,Z1371⟩,⟨(R Z2185 u108 108),(R Z5531 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3196,(R Z6354 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z688,(R Z4390 u90 90),(R Z7518 u88 88),Z688⟩,⟨Z1512,(R Z5029 u76 76),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5677 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R Z6756 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z6999 u118 118),(R u65 Z117 65)⟩,⟨Z960,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7758,Z960⟩,⟨Z1897,Z5178,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z5806 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,(R Z7168 u118 118),(R u79 Z328 79)⟩,⟨Z1189,Z4852,Z1189,Z1189⟩,⟨Z2109,(R (R Z5454 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2984,Z6119,Z2984,Z2984⟩⟩,⟨⟨Z503,(R (R Z4086 u76 76) u102 102),(R (R Z7250 u18 18) u82 82),Z503⟩,⟨Z1400,(R (R Z4964 u76 76) u124 124),Z1400,Z1400⟩,⟨(R u44 Z2246 44),(R (R Z5554 u90 90) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3225 u118 118),Z6543,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z709,Z4502,(R (R Z7550 u88 88) u118 118),Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5071 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3689,(R (R Z7040 u18 18) u82 82),(R Z167 u36 36)⟩,⟨Z989,Z4762,(R Z7849 u118 118),Z989⟩,⟨Z1934,(R (R Z5248 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u63 Z2814 63),(R Z5835 u124 124),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3877,(R (R Z7189 u18 18) u82 82),Z366⟩,⟨Z1254,(R Z4871 u102 102),Z1254,Z1254⟩,⟨(R u44 Z2137 44),(R Z5474 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4154 u102 102),(R (R Z7271 u18 18) u82 82),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4984 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z6631,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4556 u36 36) u100 100) u102 102),Z7614,(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2541,Z5740,Z2541,Z2541⟩,⟨Z3467,(R Z6867 u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z6889,(R u1 Z4 1)⟩,⟨(R u15 Z739 15),(R (R Z4564 u36 36) u100 100),Z7633,(R u15 Z739 15)⟩,⟨Z1659,(R Z5112 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z5750 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3699,(R (R Z7045 u18 18) u82 82),(R Z190 u100 100)⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨Z1939,Z5261,Z1939,Z1939⟩,⟨(R u127 Z2840 127),(R Z5850 u124 124),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z376,Z3882,(R (R Z7201 u18 18) u82 82),Z376⟩,⟨Z1277,Z4877,Z1277,Z1277⟩,⟨Z2142,(R Z5480 u102 102),Z2142,Z2142⟩,⟨(R Z3068 u124 124),(R (R Z6194 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4196,(R (R Z7277 u18 18) u82 82),(R u44 Z574 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R Z2343 u111 111),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3257 127),Z6663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z6909 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z4594 u102 102),Z7670,(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5143,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R Z7094 u88 88),(R u65 Z238 65)⟩,⟨(R u86 Z1053 86),(R Z4813 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2010,Z5295,Z2010,Z2010⟩,⟨Z2884,(R Z5975 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R Z405 u88 88),Z4006,(R (R Z7218 u18 18) u82 82),(R Z405 u88 88)⟩,⟨(R Z1309 u18 18),(R Z4901 u124 124),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2168,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R (R Z6230 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4340,(R (R Z7499 u88 88) u118 118),(R u79 Z647 79)⟩,⟨Z1495,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨(R u112 Z2375 112),(R Z5661 u124 124),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6737,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z6972,(R u65 Z68 65)⟩,⟨Z922,Z4708,(R Z7730 u118 118),Z922⟩,⟨(R Z1813 u100 100),(R Z5162 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z5790 u102 102),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z284,Z3810,Z7131,Z284⟩,⟨Z1153,Z4837,Z1153,Z1153⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z5433 u36 36) u100 100),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u113 Z2947 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,Z4046,(R (R (R Z7236 u18 18) u82 82) u118 118),Z455⟩,⟨Z1388,(R Z4929 u76 76),Z1388,Z1388⟩,⟨(R u44 Z2191 44),(R (R Z5540 u90 90) u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,(R Z6387 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z693,Z4424,(R Z7524 u88 88),Z693⟩,⟨(R u86 Z1528 86),(R (R Z5040 u76 76) u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z5691 u124 124),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3372,(R (R (R Z6762 u18 18) u82 82) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7015,(R u65 Z129 65)⟩,⟨Z967,(R (R Z4749 u76 76) u124 124),(R Z7768 u118 118),Z967⟩,⟨(R Z1920 u102 102),Z5211,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R Z5815 u102 102),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R (R Z7175 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨Z2116,Z5461,Z2116,Z2116⟩,⟨Z3008,Z6143,Z3008,Z3008⟩⟩,⟨⟨(R Z510 u90 90),(R Z4096 u76 76),(R (R Z7256 u18 18) u82 82),(R Z510 u90 90)⟩,⟨Z1405,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1405,Z1405⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5565 u90 90),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3233 63),Z6571,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R Z4518 u102 102),(R Z7563 u88 88),Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5092 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),(R Z5720 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z6821,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z6895,(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R (R Z4578 u36 36) u100 100),Z7642,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3706,(R (R Z7050 u18 18) u82 82),Z194⟩,⟨(R (R Z1018 u82 82) u88 88),Z4781,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1943,(R (R Z5269 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u127 Z2849 127),(R Z5860 u124 124),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,(R Z3974 u76 76),(R (R (R Z7205 u18 18) u82 82) u88 88),Z380⟩,⟨(R Z1286 u90 90),Z4883,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,Z5491,Z2146,Z2146⟩,⟨Z3086,(R (R Z6202 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4216 u36 36) u100 100),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u44 Z583 44)⟩,⟨Z1469,(R (R Z5000 u76 76) u124 124),Z1469,Z1469⟩,⟨Z2348,(R Z5620 u102 102),Z2348,Z2348⟩,⟨Z3264,(R Z6703 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R (R (R Z6915 u18 18) u82 82) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4610 u102 102),(R Z7683 u118 118),(R u79 Z787 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5148 u36 36) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3765,Z7106,Z249⟩,⟨Z1063,(R (R Z4817 u90 90) u102 102),Z1063,Z1063⟩,⟨(R Z2025 u111 111),(R Z5418 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2907 u88 88) u118 118),Z5994,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4014 u102 102),(R (R Z7223 u18 18) u82 82),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4907 u76 76) u90 90),Z1341,Z1341⟩,⟨Z2172,(R Z5518 u90 90),Z2172,Z2172⟩,⟨(R u127 Z3166 127),Z6271,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R Z7504 u88 88),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5021 u76 76) u102 102),Z1500,Z1500⟩,⟨Z2381,(R (R Z5667 u36 36) u100 100),Z2381,Z2381⟩,⟨Z3320,(R (R Z6749 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z6980 u118 118),(R u1 Z89 1)⟩,⟨Z940,(R Z4733 u76 76),(R Z7746 u118 118),Z940⟩,⟨Z1871,Z5167,Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z5797 u102 102),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,Z7146,(R Z295 u102 102)⟩,⟨Z1168,Z4842,Z1168,Z1168⟩,⟨(R u112 Z2076 112),Z5442,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2956 113),Z6087,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,(R (R Z4068 u76 76) u90 90),(R (R Z7240 u18 18) u82 82),Z472⟩,⟨Z1393,(R Z4954 u76 76),Z1393,Z1393⟩,⟨Z2231,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2231,Z2231⟩,⟨Z3210,(R Z6443 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z697,Z4444,(R (R Z7529 u88 88) u118 118),Z697⟩,⟨(R u86 Z1535 86),(R (R Z5054 u76 76) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2509 49),Z5706,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z6795 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3668,Z7031,Z146⟩,⟨Z976,Z4755,(R Z7817 u118 118),Z976⟩,⟨Z1927,Z5219,Z1927,Z1927⟩,⟨(R Z2776 u22 22),Z5823,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z349,Z3864,(R (R Z7179 u18 18) u82 82),Z349⟩,⟨(R Z1204 u22 22),(R (R Z4862 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2128,(R (R Z5465 u36 36) u100 100),Z2128,Z2128⟩,⟨(R (R Z3015 u90 90) u124 124),Z6155,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4112 u76 76),(R (R Z7262 u18 18) u82 82),(R u15 Z518 15)⟩,⟨Z1409,(R (R Z4974 u76 76) u90 90),Z1409,Z1409⟩,⟨Z2303,(R Z5580 u90 90),Z2303,Z2303⟩,⟨(R u63 Z3239 63),Z6591,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4542,Z7567,Z720⟩,⟨Z1627,Z5097,Z1627,Z1627⟩,⟨(R u113 Z2533 113),Z5726,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z6828,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R (R Z6901 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4584 u36 36) u100 100) u124 124),Z7648,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3729,(R Z7082 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4802,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1978,(R (R Z5274 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2859,(R Z5872 u124 124),Z2859,Z2859⟩⟩,⟨⟨Z392,Z3982,(R (R (R Z7209 u18 18) u82 82) u88 88),Z392⟩,⟨Z1292,Z4888,Z1292,Z1292⟩,⟨(R u44 Z2150 44),Z5498,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3124,(R (R Z6211 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R Z4248 u124 124),(R Z7308 u88 88),(R u15 Z619 15)⟩,⟨Z1479,(R Z5004 u76 76),Z1479,Z1479⟩,⟨Z2358,Z5635,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z6717 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R Z6949 u88 88),(R u1 Z39 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4638,Z7690,(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1786 u36 36),(R (R Z5152 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z5778 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z265,Z3773,Z7112,Z265⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4821 u90 90),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,(R (R Z5422 u90 90) u102 102),Z2030,Z2030⟩,⟨(R (R Z2911 u88 88) u118 118),Z6006,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4022,(R (R Z7227 u18 18) u82 82),(R u65 Z437 65)⟩,⟨Z1366,(R Z4914 u76 76),Z1366,Z1366⟩,⟨Z2182,(R Z5525 u90 90),Z2182,Z2182⟩,⟨Z3188,Z6315,Z3188,Z3188⟩⟩,⟨⟨Z671,(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z7510 u88 88) u118 118),Z671⟩,⟨Z1506,(R (R Z5026 u76 76) u102 102),Z1506,Z1506⟩,⟨Z2393,(R Z5673 u102 102),Z2393,Z2393⟩,⟨Z3326,(R (R Z6753 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z6994,(R u1 Z104 1)⟩,⟨Z950,(R Z4738 u76 76),Z7753,Z950⟩,⟨Z1893,Z5175,Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R Z5802 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,Z7159,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z4848,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,Z5449,Z2105,Z2105⟩,⟨Z2977,Z6107,Z2977,Z2977⟩⟩,⟨⟨Z483,(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z7247 u18 18) u82 82),Z483⟩,⟨Z1397,(R Z4958 u76 76),Z1397,Z1397⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z5551 u90 90) u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3219,Z6495,Z3219,Z3219⟩⟩,⟨⟨Z705,(R (R Z4476 u36 36) u100 100),(R Z7542 u88 88),Z705⟩,⟨(R u86 Z1546 86),(R (R Z5063 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),(R (R Z5711 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R Z6802 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3684,(R (R Z7037 u18 18) u82 82),(R Z164 u36 36)⟩,⟨Z980,(R Z4759 u102 102),(R Z7832 u118 118),Z980⟩,⟨Z1931,(R Z5228 u90 90),Z1931,Z1931⟩,⟨Z2806,Z5829,Z2806,Z2806⟩⟩,⟨⟨Z357,Z3874,(R (R (R Z7186 u18 18) u82 82) u118 118),Z357⟩,⟨Z1236,(R (R Z4867 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2134,(R (R Z5470 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R Z6175 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,(R (R Z7268 u18 18) u82 82),(R u79 Z550 79)⟩,⟨Z1413,(R Z4980 u76 76),Z1413,Z1413⟩,⟨Z2326,(R Z5599 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4553 u36 36) u100 100) u102 102),Z7604,(R u15 Z726 15)⟩,⟨Z1631,(R Z5102 u90 90),Z1631,Z1631⟩,⟨(R u113 Z2537 113),Z5735,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,Z6847,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R (R Z6905 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z4588 u36 36) u100 100),Z7663,(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1735 u36 36),Z5137,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R Z7087 u88 88),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z4807,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,(R Z5280 u102 102),Z2004,Z2004⟩,⟨Z2878,Z5959,Z2878,Z2878⟩⟩,⟨⟨Z401,(R Z3996 u90 90),(R (R (R Z7214 u18 18) u82 82) u88 88),Z401⟩,⟨Z1300,Z4893,Z1300,Z1300⟩,⟨Z2154,(R Z5506 u124 124),Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R (R Z6223 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4328,Z7379,(R u15 Z630 15)⟩,⟨Z1490,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1490,Z1490⟩,⟨Z2368,(R (R Z5653 u36 36) u100 100),Z2368,Z2368⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6729 u118 118),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z6956 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4668 u124 124),Z7705,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z5157 u102 102),Z1791,Z1791⟩,⟨(R Z2672 u36 36),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z273 u22 22),Z3795,(R Z7126 u118 118),(R Z273 u22 22)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4829 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2046,(R Z5426 u90 90),Z2046,Z2046⟩,⟨(R u49 Z2932 49),Z6018,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R (R Z7231 u18 18) u82 82),(R u65 Z447 65)⟩,⟨Z1375,(R Z4920 u76 76),Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3197,(R Z6363 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z689,(R Z4392 u90 90),(R Z7519 u88 88),Z689⟩,⟨Z1513,(R Z5030 u76 76),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5678 u102 102) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R (R Z6757 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z7000,(R u65 Z118 65)⟩,⟨Z961,(R (R Z4742 u76 76) u102 102),Z7763,Z961⟩,⟨Z1911,(R Z5185 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z5808 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3845,Z7169,(R u79 Z331 79)⟩,⟨Z1190,Z4853,Z1190,Z1190⟩,⟨Z2110,(R Z5455 u102 102),Z2110,Z2110⟩,⟨Z2986,Z6123,Z2986,Z2986⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4087 u76 76) u102 102),(R (R Z7251 u18 18) u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R Z4965 u76 76),Z1401,Z1401⟩,⟨(R u44 Z2252 44),(R (R Z5556 u90 90) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3227 u118 118),Z6547,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z711,Z4512,(R Z7553 u88 88),Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5088 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z5716 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z6812,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3690,(R (R Z7041 u18 18) u82 82),Z173⟩,⟨Z990,Z4763,(R Z7851 u118 118),Z990⟩,⟨Z1935,Z5251,Z1935,Z1935⟩,⟨(R u63 Z2815 63),Z5836,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z369,Z3878,(R (R Z7190 u18 18) u82 82),Z369⟩,⟨Z1259,(R Z4873 u102 102),Z1259,Z1259⟩,⟨(R u44 Z2138 44),(R Z5475 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),(R (R Z6182 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4158,(R (R Z7272 u18 18) u82 82),(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z4988 u76 76),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2330,(R (R Z5610 u36 36) u100 100),Z2330,Z2330⟩,⟨(R u127 Z3252 127),Z6639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4558 u36 36) u100 100),Z7619,(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R (R Z5106 u90 90) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2542 49),(R Z5741 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,Z6868,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z6891,(R u1 Z5 1)⟩,⟨(R u15 Z741 15),(R (R Z4566 u36 36) u100 100),Z7635,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5114 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5751,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3701,(R (R Z7046 u18 18) u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,Z4773,Z1006,Z1006⟩,⟨Z1940,Z5265,Z1940,Z1940⟩,⟨(R u127 Z2841 127),Z5851,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,Z3883,(R (R (R Z7202 u18 18) u82 82) u88 88),Z377⟩,⟨(R Z1282 u90 90),Z4878,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,Z5483,Z2143,Z2143⟩,⟨(R u44 Z3074 44),(R (R Z6195 u18 18) u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z579,Z4210,(R (R Z7280 u18 18) u82 82),Z579⟩,⟨Z1447,(R (R Z4993 u76 76) u102 102),Z1447,Z1447⟩,⟨(R Z2344 u111 111),(R (R Z5616 u36 36) u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3259 127),(R Z6667 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R (R Z6910 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R Z4596 u102 102),(R Z7671 u118 118),(R u15 Z764 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5145,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3747,Z7098,(R u65 Z239 65)⟩,⟨(R u86 Z1057 86),(R Z4814 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,(R Z5296 u124 124),Z2015,Z2015⟩,⟨Z2891,Z5982,Z2891,Z2891⟩⟩,⟨⟨Z406,Z4008,(R (R Z7219 u18 18) u82 82),Z406⟩,⟨(R Z1310 u18 18),Z4902,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2169,(R (R Z5512 u90 90) u102 102),Z2169,Z2169⟩,⟨(R u127 Z3163 127),(R (R Z6231 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4352,(R Z7501 u88 88),(R u79 Z648 79)⟩,⟨Z1496,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1496,Z1496⟩,⟨(R u112 Z2377 112),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,Z6741,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z6974,(R u65 Z70 65)⟩,⟨Z924,(R Z4724 u124 124),Z7731,Z924⟩,⟨(R Z1814 u100 100),(R (R Z5163 u102 102) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2695 u124 124),(R Z5791 u102 102),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z3813,Z7133,(R u86 Z285 86)⟩,⟨Z1154,Z4838,Z1154,Z1154⟩,⟨(R u112 Z2064 112),Z5436,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2952 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,Z4048,(R (R Z7237 u18 18) u82 82),Z459⟩,⟨Z1389,(R Z4930 u76 76),Z1389,Z1389⟩,⟨(R u44 Z2193 44),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3202,Z6411,Z3202,Z3202⟩⟩,⟨⟨Z694,Z4428,(R Z7525 u88 88),Z694⟩,⟨Z1529,(R Z5041 u76 76),Z1529,Z1529⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5699,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3373,(R (R Z6763 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z7018,(R u65 Z130 65)⟩,⟨Z969,(R Z4750 u76 76),(R Z7801 u118 118),Z969⟩,⟨(R Z1922 u102 102),(R (R Z5212 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,(R (R Z5816 u102 102) u124 124),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R (R Z7176 u18 18) u82 82),(R u79 Z343 79)⟩,⟨Z1201,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1201,Z1201⟩,⟨Z2119,(R Z5462 u124 124),Z2119,Z2119⟩,⟨(R Z3012 u124 124),Z6146,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4098 u76 76),(R (R Z7257 u18 18) u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1406,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1406,Z1406⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z5566 u90 90),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u63 Z3235 63),Z6579,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,(R Z4520 u102 102),(R (R Z7564 u88 88) u118 118),Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5093 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z5722 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z6822,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z6897,(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4581 u36 36) u100 100) u124 124),Z7644,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5125 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z5755 u36 36) u100 100) u102 102),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3725,(R (R (R Z7051 u18 18) u82 82) u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4782 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1944,(R (R Z5270 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u127 Z2850 127),Z5861,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z383,(R Z3976 u76 76),(R (R (R Z7206 u18 18) u82 82) u88 88),Z383⟩,⟨Z1287,Z4884,Z1287,Z1287⟩,⟨(R u44 Z2147 44),(R Z5492 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3087 44),(R (R Z6203 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),Z4232,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u44 Z585 44)⟩,⟨Z1470,(R Z5001 u76 76),Z1470,Z1470⟩,⟨Z2355,(R Z5622 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R Z6710 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z6916 u18 18) u82 82),Z35⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4616 u102 102) u124 124),(R Z7685 u118 118),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1765,(R (R Z5149 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z256,Z3767,Z7107,Z256⟩,⟨Z1075,(R Z4818 u90 90),Z1075,Z1075⟩,⟨(R Z2027 u111 111),(R Z5419 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z2908 u88 88) u118 118),Z5995,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4016 u102 102),(R (R Z7224 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1362,(R Z4910 u76 76),Z1362,Z1362⟩,⟨Z2179,(R (R Z5519 u90 90) u124 124),Z2179,Z2179⟩,⟨Z3175,Z6279,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4372 u90 90),(R Z7505 u88 88),(R u79 Z659 79)⟩,⟨Z1501,(R (R Z5022 u76 76) u102 102),Z1501,Z1501⟩,⟨(R u112 Z2386 112),(R (R Z5669 u36 36) u100 100),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R (R (R Z6750 u18 18) u82 82) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z6983,(R u1 Z90 1)⟩,⟨Z941,(R Z4734 u76 76),Z7747,Z941⟩,⟨Z1873,(R Z5170 u124 124),Z1873,Z1873⟩,⟨Z2700,(R Z5799 u102 102),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3826,(R Z7150 u118 118),Z300⟩,⟨(R Z1176 u88 88),Z4844,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5443,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z6095 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,(R Z4072 u76 76),(R (R Z7241 u18 18) u82 82),Z475⟩,⟨Z1394,(R Z4955 u76 76),Z1394,Z1394⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3213,Z6446,Z3213,Z3213⟩⟩,⟨⟨Z702,(R Z4464 u124 124),(R Z7530 u88 88),Z702⟩,⟨(R u86 Z1540 86),(R Z5055 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2510 49),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3393,(R Z6796 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3671,(R Z7032 u118 118),Z152⟩,⟨Z977,Z4756,(R Z7828 u118 118),Z977⟩,⟨Z1928,(R Z5222 u90 90),Z1928,Z1928⟩,⟨(R Z2777 u22 22),Z5825,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z353,Z3866,(R (R Z7180 u18 18) u82 82),Z353⟩,⟨(R Z1205 u22 22),(R (R Z4863 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2130,(R (R Z5466 u36 36) u100 100),Z2130,Z2130⟩,⟨(R Z3016 u90 90),Z6159,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4116 u76 76) u124 124),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u15 Z519 15)⟩,⟨Z1410,(R (R Z4976 u76 76) u90 90),Z1410,Z1410⟩,⟨Z2317,(R Z5585 u90 90),Z2317,Z2317⟩,⟨(R u63 Z3241 63),Z6598,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4544,Z7569,Z721⟩,⟨Z1628,Z5099,Z1628,Z1628⟩,⟨(R u113 Z2534 113),Z5727,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z6832,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R (R Z6902 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z4585 u36 36) u100 100),(R Z7650 u118 118),(R u79 Z751 79)⟩,⟨Z1712,Z5131,Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R Z7083 u88 88),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z4803 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1981,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1981,Z1981⟩,⟨Z2871,Z5915,Z2871,Z2871⟩⟩,⟨⟨Z394,Z3990,(R (R (R Z7211 u18 18) u82 82) u88 88),Z394⟩,⟨Z1294,Z4889,Z1294,Z1294⟩,⟨(R u44 Z2151 44),Z5500,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3127 63),(R (R Z6218 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4252,(R (R Z7318 u88 88) u118 118),(R u15 Z620 15)⟩,⟨Z1480,(R Z5005 u76 76),Z1480,Z1480⟩,⟨Z2365,Z5644,Z2365,Z2365⟩,⟨(R u63 Z3271 63),Z6719,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R Z6951 u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4646,Z7691,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2669,(R (R Z5780 u36 36) u100 100),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u22 22),Z3774,Z7117,(R Z270 u22 22)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4823 u90 90),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2033,(R Z5423 u90 90),Z2033,Z2033⟩,⟨Z2912,Z6007,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R (R Z7228 u18 18) u82 82),(R u65 Z440 65)⟩,⟨Z1369,(R Z4915 u76 76),Z1369,Z1369⟩,⟨(R Z2183 u108 108),(R Z5526 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3194,Z6327,Z3194,Z3194⟩⟩,⟨⟨Z678,(R (R Z4386 u90 90) u102 102),(R Z7511 u88 88),Z678⟩,⟨Z1507,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1507,Z1507⟩,⟨(R Z2399 u102 102),(R Z5674 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,(R (R Z6754 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z6997,(R u65 Z115 65)⟩,⟨Z951,(R Z4739 u76 76),Z7755,Z951⟩,⟨Z1894,(R Z5176 u124 124),Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R Z5804 u102 102),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7161 u118 118),(R u15 Z318 15)⟩,⟨Z1187,(R (R Z4849 u36 36) u100 100),Z1187,Z1187⟩,⟨Z2107,(R Z5452 u124 124),Z2107,Z2107⟩,⟨Z2978,(R Z6115 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z484,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7248 u18 18) u82 82),Z484⟩,⟨Z1398,(R Z4959 u76 76),Z1398,Z1398⟩,⟨(R Z2241 u111 111),(R (R Z5552 u90 90) u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3222,Z6499,Z3222,Z3222⟩⟩,⟨⟨Z706,Z4484,(R (R Z7544 u88 88) u118 118),Z706⟩,⟨(R Z1549 u90 90),(R Z5064 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z6803 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3686,(R (R Z7038 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z987,Z4760,Z7839,Z987⟩,⟨Z1932,(R Z5229 u90 90),Z1932,Z1932⟩,⟨(R u63 Z2808 63),(R Z5830 u124 124),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z359,Z3875,(R (R Z7187 u18 18) u82 82),Z359⟩,⟨Z1248,(R Z4868 u102 102),Z1248,Z1248⟩,⟨Z2135,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4150 u36 36) u100 100),(R (R Z7269 u18 18) u82 82),(R u79 Z551 79)⟩,⟨Z1414,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1414,Z1414⟩,⟨Z2327,Z5605,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z6622 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7608,(R u15 Z728 15)⟩,⟨Z1644,(R Z5103 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2538 113),(R Z5736 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3464,(R Z6861 u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,(R (R Z6906 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4590 u102 102),Z7664,(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),(R (R Z5138 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7089 u88 88),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z4810,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2006,(R Z5282 u102 102),Z2006,Z2006⟩,⟨Z2880,(R (R Z5962 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R Z402 u88 88),Z4000,(R (R Z7215 u18 18) u82 82),(R Z402 u88 88)⟩,⟨Z1301,Z4895,Z1301,Z1301⟩,⟨Z2155,Z5507,Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4330 u36 36) u100 100),Z7380,(R u15 Z634 15)⟩,⟨Z1491,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1491,Z1491⟩,⟨(R Z2369 u48 48),(R Z5654 u102 102),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3294 127),Z6730,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R (R Z6957 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4672,Z7706,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R Z5158 u102 102),Z1808,Z1808⟩,⟨(R Z2673 u36 36),(R (R Z5787 u36 36) u100 100),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z275,Z3797,Z7127,Z275⟩,⟨Z1129,Z4831,Z1129,Z1129⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5428 u90 90),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2940 113),Z6019,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R (R Z7232 u18 18) u82 82),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z4923 u76 76) u90 90),Z1376,Z1376⟩,⟨Z2187,(R (R Z5533 u90 90) u102 102),Z2187,Z2187⟩,⟨Z3198,(R Z6371 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z690,(R Z4396 u90 90),(R (R Z7520 u88 88) u118 118),Z690⟩,⟨Z1516,(R Z5031 u76 76),Z1516,Z1516⟩,⟨(R u112 Z2494 112),(R Z5679 u102 102),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3355,(R (R Z6758 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,Z7009,(R u65 Z126 65)⟩,⟨Z964,(R Z4744 u76 76),(R Z7764 u118 118),Z964⟩,⟨Z1917,Z5186,Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R (R Z5809 u102 102) u124 124),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R Z7172 u118 118),(R u79 Z334 79)⟩,⟨Z1191,Z4854,Z1191,Z1191⟩,⟨Z2112,Z5457,Z2112,Z2112⟩,⟨Z2989,Z6131,Z2989,Z2989⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4088 u76 76) u102 102),(R (R Z7253 u18 18) u82 82),(R Z507 u76 76)⟩,⟨Z1402,(R (R Z4966 u76 76) u90 90),Z1402,Z1402⟩,⟨(R u44 Z2258 44),(R (R Z5558 u90 90) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3228 u118 118),Z6555,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z712,(R (R Z4513 u36 36) u100 100),(R (R Z7555 u88 88) u118 118),Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5089,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5717 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z6814,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z179,Z3691,(R (R Z7042 u18 18) u82 82),Z179⟩,⟨(R Z992 u18 18),Z4765,(R Z7852 u118 118),(R Z992 u18 18)⟩,⟨Z1936,(R Z5256 u124 124),Z1936,Z1936⟩,⟨(R u63 Z2826 63),Z5840,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z372,Z3879,(R (R Z7193 u18 18) u82 82),Z372⟩,⟨Z1260,(R (R Z4874 u102 102) u124 124),Z1260,Z1260⟩,⟨(R u44 Z2139 44),(R Z5476 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R (R Z6183 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4164,(R (R Z7274 u18 18) u82 82),(R Z562 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z4989 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2331,(R (R Z5611 u36 36) u100 100),Z2331,Z2331⟩,⟨(R u127 Z3253 127),Z6643,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4560 u36 36) u100 100),Z7622,(R u15 Z734 15)⟩,⟨Z1655,(R Z5107 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2543 49),Z5744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z6873,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z6893,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R (R Z4568 u36 36) u100 100),Z7640,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5117 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5752 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3703,(R (R Z7047 u18 18) u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1016,(R (R Z4774 u36 36) u100 100),Z1016,Z1016⟩,⟨Z1941,(R Z5266 u124 124),Z1941,Z1941⟩,⟨(R u127 Z2846 127),Z5854,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z378,Z3885,(R (R (R Z7203 u18 18) u82 82) u88 88),Z378⟩,⟨(R Z1283 u90 90),(R Z4881 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,(R Z5486 u124 124),Z2144,Z2144⟩,⟨(R u44 Z3083 44),(R (R Z6198 u18 18) u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4212,(R (R Z7282 u18 18) u82 82),(R u44 Z580 44)⟩,⟨Z1452,(R Z4995 u76 76),Z1452,Z1452⟩,⟨(R Z2345 u111 111),(R Z5618 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3261 127),Z6691,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z6913 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4602 u102 102),Z7672,(R u15 Z766 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5146 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3756,Z7099,Z244⟩,⟨(R u86 Z1058 86),(R Z4815 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2019,Z5297,Z2019,Z2019⟩,⟨Z2902,Z5983,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4010 u36 36) u100 100),(R (R Z7220 u18 18) u82 82),(R u1 Z408 1)⟩,⟨Z1311,(R Z4903 u124 124),Z1311,Z1311⟩,⟨Z2170,(R Z5514 u90 90),Z2170,Z2170⟩,⟨(R u127 Z3164 127),Z6246,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4360,(R Z7502 u88 88),(R u79 Z656 79)⟩,⟨Z1497,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1497,Z1497⟩,⟨(R u112 Z2378 112),(R (R Z5665 u36 36) u100 100),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,(R Z6746 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3619,Z6975,(R Z87 u82 82)⟩,⟨Z936,Z4726,Z7741,Z936⟩,⟨(R Z1815 u100 100),(R Z5164 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z5795 u102 102),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z287 86),Z3814,(R Z7135 u118 118),(R u86 Z287 86)⟩,⟨Z1155,(R (R Z4839 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u112 Z2065 112),Z5438,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2953 113),Z6063,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z465,(R Z4052 u76 76),(R (R Z7238 u18 18) u82 82),Z465⟩,⟨Z1390,(R (R Z4952 u76 76) u90 90),Z1390,Z1390⟩,⟨Z2229,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2229,Z2229⟩,⟨Z3203,Z6415,Z3203,Z3203⟩⟩,⟨⟨Z695,(R (R Z4430 u36 36) u100 100),(R Z7527 u88 88),Z695⟩,⟨Z1530,(R (R Z5045 u76 76) u124 124),Z1530,Z1530⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z5700 u124 124),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3376,Z6767,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7020 u118 118),Z139⟩,⟨Z970,Z4753,(R Z7813 u118 118),Z970⟩,⟨Z1923,(R Z5213 u102 102),Z1923,Z1923⟩,⟨Z2767,Z5817,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R (R Z7177 u18 18) u82 82),(R u79 Z344 79)⟩,⟨Z1202,(R (R Z4860 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2121,Z5463,Z2121,Z2121⟩,⟨(R (R Z3013 u90 90) u124 124),Z6147,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z512,(R Z4100 u76 76),(R (R Z7258 u18 18) u82 82),Z512⟩,⟨Z1407,(R (R Z4971 u76 76) u90 90),Z1407,Z1407⟩,⟨Z2295,(R Z5569 u90 90),Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z6587,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,Z4522,(R Z7565 u88 88),Z718⟩,⟨Z1606,Z5095,Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R (R Z5723 u102 102) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,Z6826,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z6899 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4582 u36 36) u100 100) u124 124),Z7645,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3726,(R (R Z7052 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R Z1020 u82 82),(R Z4799 u90 90),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1948,(R (R Z5271 u36 36) u100 100),Z1948,Z1948⟩,⟨(R u127 Z2852 127),(R Z5862 u124 124),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z386,Z3978,(R (R (R Z7207 u18 18) u82 82) u88 88),Z386⟩,⟨Z1289,Z4886,Z1289,Z1289⟩,⟨(R u44 Z2148 44),Z5493,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3091 44),(R (R Z6207 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z586,Z4242,(R (R Z7291 u18 18) u82 82),Z586⟩,⟨Z1471,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1471,Z1471⟩,⟨Z2356,(R (R Z5623 u102 102) u124 124),Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6713,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z6947 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R Z4618 u102 102),(R Z7687 u118 118),(R u79 Z792 79)⟩,⟨Z1784,(R (R Z5150 u36 36) u100 100),Z1784,Z1784⟩,⟨Z2647,(R (R Z5776 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨Z258,Z3769,Z7108,Z258⟩,⟨(R u86 Z1110 86),(R Z4819 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2028 u111 111),(R Z5420 u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z2909 u88 88) u118 118),Z5999,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R (R (R Z7225 u18 18) u82 82) u118 118),(R u1 Z426 1)⟩,⟨Z1363,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1363,Z1363⟩,⟨Z2180,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2180,Z2180⟩,⟨Z3177,(R Z6287 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R Z4376 u90 90),(R Z7508 u88 88),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5023 u76 76) u102 102),Z1503,Z1503⟩,⟨(R u112 Z2387 112),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R (R Z6751 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z6986,(R u1 Z91 1)⟩,⟨Z948,(R Z4736 u76 76),Z7750,Z948⟩,⟨Z1875,Z5171,Z1875,Z1875⟩,⟨(R u49 Z2705 49),(R (R Z5800 u102 102) u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3827,Z7151,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4846,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R (R Z5444 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2961,(R (R Z6102 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z478,(R Z4076 u76 76),(R (R Z7245 u18 18) u82 82),Z478⟩,⟨Z1395,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1395,Z1395⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3215,Z6471,Z3215,Z3215⟩⟩,⟨⟨Z703,Z4468,(R (R Z7537 u88 88) u118 118),Z703⟩,⟨(R u86 Z1541 86),(R (R Z5056 u76 76) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2511 49),(R (R Z5709 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,(R Z6798 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3680,(R Z7034 u118 118),Z158⟩,⟨Z978,Z4757,Z7829,Z978⟩,⟨Z1929,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R Z5826 u124 124),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z354,Z3868,(R (R Z7181 u18 18) u82 82),Z354⟩,⟨(R Z1206 u22 22),(R (R Z4865 u36 36) u100 100),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2131,(R (R Z5467 u36 36) u100 100),Z2131,Z2131⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6163 u118 118),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4120 u76 76),(R (R Z7264 u18 18) u82 82),(R u15 Z529 15)⟩,⟨Z1411,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1411,Z1411⟩,⟨Z2318,(R Z5589 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3242 63),Z6603,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z722,(R Z4548 u124 124),(R Z7595 u118 118),Z722⟩,⟨Z1629,(R Z5100 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z5729,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z6840,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R (R (R Z6903 u18 18) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R (R Z4586 u36 36) u100 100),Z7651,(R u79 Z752 79)⟩,⟨(R Z1733 u36 36),Z5135,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z5761 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z7084 u88 88),(R u65 Z225 65)⟩,⟨(R Z1044 u22 22),(R Z4804 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2001,(R (R Z5276 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2872,Z5954,Z2872,Z2872⟩⟩,⟨⟨Z397,Z3992,(R (R (R Z7212 u18 18) u82 82) u88 88),Z397⟩,⟨Z1295,Z4891,Z1295,Z1295⟩,⟨(R u44 Z2152 44),(R Z5501 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3128 63),(R (R Z6219 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4314 u90 90),Z7340,(R u15 Z621 15)⟩,⟨Z1481,(R Z5009 u76 76),Z1481,Z1481⟩,⟨Z2366,(R Z5650 u124 124),Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z6721,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z6952 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,Z7697,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2670 u36 36),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z271 u22 22),Z3793,Z7119,(R Z271 u22 22)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4825 u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2034,(R Z5424 u90 90),Z2034,Z2034⟩,⟨(R u49 Z2920 49),Z6014,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R (R Z7229 u18 18) u82 82),(R u65 Z441 65)⟩,⟨Z1370,(R Z4918 u76 76),Z1370,Z1370⟩,⟨(R Z2184 u108 108),(R Z5529 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3195,Z6346,Z3195,Z3195⟩⟩,⟨⟨Z684,(R (R Z4388 u90 90) u102 102),(R Z7515 u88 88),Z684⟩,⟨Z1510,(R (R Z5028 u76 76) u102 102),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5675 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,(R (R Z6755 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z6998,(R u65 Z116 65)⟩,⟨Z952,(R Z4740 u76 76),(R Z7757 u118 118),Z952⟩,⟨Z1896,Z5177,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R (R Z5805 u102 102) u124 124),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7162,(R u15 Z320 15)⟩,⟨Z1188,(R Z4850 u102 102),Z1188,Z1188⟩,⟨Z2108,Z5453,Z2108,Z2108⟩,⟨Z2981,Z6118,Z2981,Z2981⟩⟩,⟨⟨Z492,(R (R Z4085 u76 76) u102 102),(R (R Z7249 u18 18) u82 82),Z492⟩,⟨Z1399,(R Z4963 u76 76),Z1399,Z1399⟩,⟨(R u44 Z2245 44),(R (R Z5553 u90 90) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3224 u118 118),Z6539,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z708,Z4488,(R Z7548 u88 88),Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5066,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3412,(R (R Z6804 u88 88) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3688,(R (R (R Z7039 u18 18) u82 82) u88 88),(R Z166 u36 36)⟩,⟨Z988,Z4761,(R Z7842 u118 118),Z988⟩,⟨Z1933,(R (R Z5237 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u63 Z2811 63),Z5831,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z365,Z3876,(R (R (R Z7188 u18 18) u82 82) u88 88),Z365⟩,⟨Z1251,(R Z4870 u102 102),Z1251,Z1251⟩,⟨Z2136,(R (R Z5472 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4152 u36 36) u100 100),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u79 Z555 79)⟩,⟨Z1425,(R (R Z4982 u76 76) u102 102),Z1425,Z1425⟩,⟨Z2328,(R Z5606 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z6623 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4555 u36 36) u100 100) u102 102),Z7611,(R u15 Z730 15)⟩,⟨Z1645,(R Z5104 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2540 113),Z5737,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z6865,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z6907 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4592 u102 102),(R Z7665 u118 118),(R u15 Z760 15)⟩,⟨Z1737,(R Z5139 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7091 u88 88),(R u65 Z233 65)⟩,⟨(R u86 Z1051 86),(R Z4811 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2007,(R (R Z5283 u102 102) u124 124),Z2007,Z2007⟩,⟨Z2881,(R (R Z5963 u18 18) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R Z403 u88 88),Z4002,(R (R Z7216 u18 18) u82 82),(R Z403 u88 88)⟩,⟨Z1304,(R Z4896 u124 124),Z1304,Z1304⟩,⟨Z2156,(R Z5508 u124 124),Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4332 u36 36) u100 100),(R Z7381 u118 118),(R u79 Z645 79)⟩,⟨Z1492,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1492,Z1492⟩,⟨(R Z2370 u48 48),Z5656,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z6731 u18 18) u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z6958 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4688 u124 124),Z7715,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,(R Z5159 u102 102),Z1809,Z1809⟩,⟨Z2680,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u86 Z276 86),Z3799,Z7129,(R u86 Z276 86)⟩,⟨Z1130,Z4833,Z1130,Z1130⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5430 u90 90),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2943 113),(R Z6023 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4042 u124 124),(R (R Z7234 u18 18) u82 82),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z5535 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3199,(R Z6375 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z691,(R Z4400 u90 90),(R Z7521 u88 88),Z691⟩,⟨Z1519,(R (R Z5034 u76 76) u124 124),Z1519,Z1519⟩,⟨(R u112 Z2495 112),Z5682,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3357,(R (R Z6760 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,Z7012,(R u65 Z127 65)⟩,⟨Z965,(R Z4746 u76 76),Z7765,Z965⟩,⟨(R Z1918 u102 102),(R Z5190 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),(R Z5810 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R (R Z7173 u18 18) u82 82),(R u79 Z335 79)⟩,⟨Z1192,Z4856,Z1192,Z1192⟩,⟨Z2113,Z5458,Z2113,Z2113⟩,⟨Z2990,Z6135,Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4090 u76 76),(R (R Z7254 u18 18) u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R (R Z4967 u76 76) u90 90),Z1403,Z1403⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5559 u90 90),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R Z3229 u118 118),Z6559,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z714,(R (R Z4514 u36 36) u100 100),(R Z7556 u88 88),Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5090,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R Z5718 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,Z6818,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3694,(R (R Z7043 u18 18) u82 82),(R Z188 u76 76)⟩,⟨Z995,(R Z4766 u124 124),Z995,Z995⟩,⟨Z1937,(R (R Z5258 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u127 Z2834 127),(R Z5841 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z374,Z3880,(R (R Z7194 u18 18) u82 82),Z374⟩,⟨Z1273,(R Z4875 u102 102),Z1273,Z1273⟩,⟨(R u44 Z2140 44),(R Z5478 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R (R Z6186 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,(R Z4184 u124 124),(R (R Z7275 u18 18) u82 82),Z567⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z4990 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2340,(R (R Z5612 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R Z6647 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4561 u36 36) u100 100),Z7627,(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z5108 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2544 49),(R Z5745 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R (R Z6884 u18 18) u82 82),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35772 ok35772)
