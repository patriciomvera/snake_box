import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s23431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837748699420786704) (lf 57349) (lf 57349)) (node (lf 3825541157) (lf 138546787516480) (lf 3825541157) (lf 3825541157)) (node (lf 120410953392339) (lf 846758101591228436) (lf 120410953392339) (lf 120410953392339)) (lf 2039929)) (node (node (lf 42333143965709) (lf 819738700165857304) (lf 42333143965709) (lf 42333143965709)) (node (lf 101167016476820) (lf 945837291984273428) (lf 101167016476820) (lf 101167016476820)) (node (lf 68725718605901) (lf 8707809048879858073636) (lf 68725718605901) (lf 68725718605901)) (lf 8658067577)) (node (node (lf 1237015) (lf 7896161312436369653788) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 936838887815544840) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 8707854098070271393852) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 88521223348365) (lf 954873077803057196) (lf 88521223348365) (lf 88521223348365)) (node (lf 127556839325892) (lf 7231862344203410636812) (lf 127556839325892) (lf 127556839325892)) (lf 62129722712141) (lf 3440993))) (node (node (node (lf 1089541) (lf 954842291477413904) (lf 1089541) (lf 1089541)) (node (lf 1925259) (lf 963886874261880908) (lf 1925259) (lf 1925259)) (node (lf 64327672045651) (lf 8707800032884510294036) (lf 64327672045651) (lf 64327672045651)) (lf 2056315)) (node (node (lf 44531361898505) (lf 1008889885857775640) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 13288333382) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 114361155321906) (lf 123709890977949) (lf 123709890977949)) (lf 3219847)) (node (node (lf 13745439023113) (lf 1116985074618040360) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 936852081955274760) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 945863681672626244) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 778273) (lf 1008923970718318636) (lf 778273) (lf 778273)) (node (lf 51132458688581) (lf 8707691942095406694412) (lf 51132458688581) (lf 51132458688581)) (lf 15906717924) (lf 3260781))) (node (node (node (lf 13221798021) (lf 8265105194513416765456) (lf 13221798021) (lf 13221798021)) (node (lf 7583670313) (lf 9298122900026426048596) (lf 7583670313) (lf 7583670313)) (node (lf 117112082825364) (lf 7674647265562168016932) (lf 117112082825364) (lf 117112082825364)) (lf 70926889558077)) (node (node (lf 5570256915) (lf 85766202294300) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 1044956066809110620) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 8707755016679445807160) (lf 778327) (lf 778327)) (lf 3326221)) (node (node (lf 101165808427156) (lf 1008898683024703528) (lf 101165808427156) (lf 101165808427156)) (node (lf 56630687883271) (lf 936857579513495560) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454243881) (lf 129755660517446) (lf 62129454243881) (lf 62129454243881)) (lf 3457353)) (node (node (lf 2214797329) (lf 900819988549009462) (lf 2214797329) (lf 2214797329)) (node (lf 14027415751) (lf 8117477196528920117260) (lf 14027415751) (lf 14027415751)) (lf 7852679219) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 6715371531134182948888) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550824083) (lf 111057050353672) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7453367401470543560740) (lf 1794139) (lf 1794139)) (lf 1153060609606779068)) (node (node (lf 10182981046451145187346) (lf 9297996768450533867548) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738222026797) (lf 738671705165299720) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 1062950674914705464) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 18143888187405) (lf 102259682132012) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 120954064437256) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 13959594064) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342675)) (node (node (lf 10773096719422698307588) (lf 1117002666804314176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12396716473473078755400) (lf 7231862348601457147924) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 13724936103172250566740) (lf 5756068777307456864272)))) (node (node (node (node (lf 90119) (lf 954842291477250064) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 1008916274136842312) (lf 57727112224777) (lf 57727112224777)) (node (lf 133604958691475) (lf 8117450179329202356244) (lf 133604958691475) (lf 133604958691475)) (lf 13872528070710259515448)) (node (node (lf 81000834017446539126980612) (lf 837753097870065688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544570728498) (lf 11006631972) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 68725987057749) (lf 11006804004) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801)) (node (node (lf 5838921751) (lf 963856089681149980) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 882803388063301640) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 8560181070686570725444) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 103914386137229) (lf 1135017065582231596) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519691929477186) (lf 8117306059743079727116) (lf 12175328519691929477186) (lf 12175328519691929477186)) (lf 68727060930637) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1134986279256588304) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 981902372551442508) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158293) (lf 8560235087493820203028) (lf 64327135158293) (lf 64327135158293)) (lf 16980599027)) (node (node (lf 5435957257) (lf 7896161310237346398232) (lf 5435957257) (lf 5435957257)) (node (lf 31339772715033) (lf 1044946171204460618) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 129754318340146) (lf 139103322218709) (lf 139103322218709)) (lf 3293443)) (node (node (lf 10330320810210796666888) (lf 9150404808059149271080) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115943859833552900) (lf 1062952873400696840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 13154287684) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 778263) (lf 1117015860944044076) (lf 778263) (lf 778263)) (node (lf 51132458688525) (lf 7674692288364302270476) (lf 51132458688525) (lf 51132458688525)) (lf 1648379043718709350) (lf 3285391))) (node (node (node (lf 1237127) (lf 981863891120898064) (lf 1237127) (lf 1237127)) (node (lf 4362412049) (lf 981902374027870294) (lf 4362412049) (lf 4362412049)) (node (lf 12617996332616565440534) (lf 7674674287159932289060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 114852675792889672658288700)) (node (node (lf 10403094675) (lf 1008892084880769052) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232307) (lf 738667307118723080) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695200) (lf 114361557975096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178773)) (node (node (lf 10537361555) (lf 100059853537324) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 1044946171204288520) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 8117504252211544850506) (lf 66528037642313) (lf 66528037642313)) (lf 3342667)) (node (node (lf 6509830161) (lf 8265123229802647207990) (lf 6509830161) (lf 6509830161)) (node (lf 1654982) (lf 8117504218126684389388) (lf 1654982) (lf 1654982)) (lf 16846315731) (lf 3219847))) (node (node (node (lf 5033271307) (lf 837753097467297816) (lf 5033271307) (lf 5033271307)) (node (lf 12685090995) (lf 129749620613128) (lf 12685090995) (lf 12685090995)) (node (lf 121510733439179) (lf 8560172045895129923620) (lf 121510733439179) (lf 121510733439179)) (lf 1056863)) (node (node (lf 86321931657363) (lf 1008892084880932892) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570860077) (lf 882786895388639240) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 8560172059089269456956) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 51129237020685) (lf 102262098051116) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 6567707499954620760076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129196200) (lf 127557442535506) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3424599)) (node (node (lf 10773348923200854310916) (lf 7516815424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206729) (lf 7231925398996240449556) (lf 15101206729) (lf 15101206729)) (lf 7986798647) (lf 7895891089861657165840)))) (node (node (node (node (lf 1106053) (lf 1134986279256424464) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 8265105225299742343240) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361344659) (lf 108861583835156) (lf 133605361344659) (lf 133605361344659)) (lf 136905775456441)) (node (node (lf 702640716170477700) (lf 954846689523925016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416639155) (lf 11946156082) (lf 12416639155) (lf 12416639155)) (node (lf 68725987057693) (lf 1062939679798427684) (lf 68725987057693) (lf 68725987057693)) (lf 8657969217)) (node (node (lf 14429659287) (lf 837761893560320040) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 1062947375842476040) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8560199085085080240196) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 6936696433977169445004) (lf 7516815404) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15772377291) (lf 97865930522636) (lf 15772377291) (lf 15772377291)) (lf 110016824881924623630630988) (lf 3424615))) (node (node (node (lf 2483200005) (lf 954842291477512208) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 1135024762163740748) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 129752305074196) (lf 64327135043605) (lf 64327135043605)) (lf 16846315739)) (node (node (lf 114359947894924) (lf 981868289167409176) (lf 114359947894924) (lf 114359947894924)) (node (lf 66524816023593) (lf 990907373118521426) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520916) (lf 7674728341350577111096) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3449251)) (node (node (lf 10330428900450345582600) (lf 1008898681950699560) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 125908377182341) (lf 936856480001851400) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 8707908145663846449220) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 1319063) (lf 1135043453861691436) (lf 1319063) (lf 1319063)) (node (lf 44535388872717) (lf 7674728317161321299980) (lf 44535388872717) (lf 44535388872717)) (lf 7584194665) (lf 3195253))) (node (node (node (lf 22541129293831) (lf 702645107706527768) (lf 22541129293831) (lf 22541129293831)) (node (lf 1369129474045837328) (lf 9298276023513268551766) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 118211661586583) (lf 7231970443788607258660) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180221)) (node (node (lf 14161207443) (lf 819740898383806492) (lf 14161207443) (lf 14161207443)) (node (lf 12685107379) (lf 891789696731021320) (lf 12685107379) (lf 12685107379)) (node (lf 123709890896033) (lf 945857084602859576) (lf 123709890896033) (lf 123709890896033)) (lf 3293461)) (node (node (lf 12550627475) (lf 963870381587218476) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 1062963868517138440) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 129755928952906) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260753)) (node (node (lf 15100813469) (lf 102262098100282) (lf 15100813469) (lf 15100813469)) (node (lf 44535388905489) (lf 120955675049996) (lf 44535388905489) (lf 44535388905489)) (lf 68727597867123) (lf 3383707))) (node (node (node (lf 13624254603) (lf 954846689523761176) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 9396019212) (lf 12685041813) (lf 12685041813)) (node (lf 1126020867820241098) (lf 8560181053094384680996) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 974943)) (node (node (lf 86321931657349) (lf 900805692481929244) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311901) (lf 990873288056143880) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 8707773033276978577468) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 85837127663781805736280084) (lf 5100797996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532530700077006856) (lf 7305577262904345001996) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742795) (lf 127558113624156) (lf 7315742795) (lf 7315742795)) (lf 3178845)) (node (node (lf 1499305) (lf 116555749425216) (lf 1499305) (lf 1499305)) (node (lf 123159329702032) (lf 97866467393556) (lf 123159329702032) (lf 123159329702032)) (lf 16712130775) (lf 702640709660016656)))) (node (node (node (node (lf 1204359) (lf 837748699823554576) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 1008916275210747976) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206032956583854226) (lf 8117477200926966628372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140754200477880)) (node (node (lf 85771370446980) (lf 1134990677303099416) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388631) (lf 12617244732) (lf 12282388631) (lf 12282388631)) (node (lf 68725718491165) (lf 107764085456946) (lf 68725718491165) (lf 68725718491165)) (lf 17249018081)) (node (node (lf 14429642887) (lf 954855485616783400) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 1044936275599491080) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8560226106682844512324) (lf 15638241477) (lf 15638241477)) (lf 3326269)) (node (node (lf 8117414155484147122316) (lf 116555749425196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921925) (lf 7674674273965792755724) (lf 44535388921925) (lf 44535388921925)) (lf 110016824868412175078228012) (lf 3211625))) (node (node (node (lf 11074117765) (lf 79172354015248) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 1135030259721961548) (lf 59927477723149) (lf 59927477723149)) (node (lf 117112149942421) (lf 990873289667346452) (lf 117112149942421) (lf 117112149942421)) (lf 16846119099)) (node (node (lf 1204243) (lf 756690503600504860) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 15570108511) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763703452) (lf 8707746009480191049784) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326217)) (node (node (lf 87971199107220) (lf 8265042157312772997160) (lf 87971199107220) (lf 87971199107220)) (node (lf 8412670170696942895236) (lf 1044942872669356040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892551) (lf 8560226107782356140102) (lf 1892551) (lf 1892551)) (lf 3260743)) (node (node (lf 2214830105) (lf 1008906378532094006) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 8707745985290935238668) (lf 59929625468997) (lf 59929625468997)) (lf 111225898279995991999184976) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 8264843990133075312664) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920815357227327522) (lf 1135043453861691504) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211594469526) (lf 8560136017098110894116) (lf 118211594469526) (lf 118211594469526)) (lf 141304224522429)) (node (node (lf 7748434236364146507923) (lf 837755297698627612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845856947) (lf 9395339272) (lf 16845856947) (lf 16845856947)) (node (lf 140752589652128) (lf 12348981304) (lf 140752589652128) (lf 140752589652128)) (lf 3490073)) (node (node (lf 14698373275) (lf 1116992771199516716) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 15570108424) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 115462680232016) (lf 136904835899593) (lf 136904835899593)) (lf 3195219)) (node (node (lf 1008894837687255184) (lf 109956263641152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 62128917192777) (lf 8560280119092047478796) (lf 62128917192777) (lf 62128917192777)) (lf 13724936103172250681444) (lf 107212584615960))) (node (node (node (lf 1155085) (lf 83570400264216) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 801722103908155412) (lf 12416491669) (lf 12416491669)) (node (lf 1810525) (lf 8707773020082839044132) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 10537312389) (lf 963856087936237596) (lf 10537312389) (lf 10537312389)) (node (lf 11658900736126696652828) (lf 846766893925957640) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990891) (lf 115461338054716) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 86322065875085) (lf 7516717100) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035269) (lf 8559955859918876213260) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250187) (lf 15570206824) (lf 16846250187) (lf 16846250187)) (lf 3342685)) (node (node (lf 1892535) (lf 123152819290176) (lf 1892535) (lf 1892535)) (node (lf 102158438020456222141603906) (lf 8117396136133673811988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577781975) (lf 756683905188560912))))) (node (node (node (node (node (lf 90117) (lf 79169132527632) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 954873077803089992) (lf 2751766537) (lf 2751766537)) (node (lf 118211795902611) (lf 7453367392674450538516) (lf 118211795902611) (lf 118211795902611)) (lf 66528440393833)) (node (node (lf 42334217707533) (lf 7822239225953552613400) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366039732372) (lf 9932890132) (lf 103366039732372) (lf 103366039732372)) (node (lf 51133398229021) (lf 120957285662756) (lf 51133398229021) (lf 51133398229021)) (lf 8658067569)) (node (node (lf 3691192343) (lf 8265096193911231774748) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 11006148616) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 8707908141265799938108) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 121506840682645) (lf 1008916274136809516) (lf 121506840682645) (lf 121506840682645)) (node (lf 127557309112518) (lf 7453223273088327909388) (lf 127557309112518) (lf 127557309112518)) (lf 62129722712109) (lf 3473761))) (node (node (node (lf 872488965) (lf 963849490866372624) (lf 872488965) (lf 872488965)) (node (lf 15772115083) (lf 1008922871206674508) (lf 15772115083) (lf 15772115083)) (node (lf 51132995624981) (lf 936830094138802196) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707)) (node (node (lf 1140957193) (lf 83570400526360) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 945866978798223434) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 115460666966066) (lf 139103053766869) (lf 139103053766869)) (lf 3252619)) (node (node (lf 31337759301653) (lf 1134999473395957800) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943860034904130) (lf 12616957960) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1062977070777794724) (lf 120959433146436) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506497)) (node (node (lf 221207) (lf 1008926169741606956) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 828739305035202572) (lf 59928551710789) (lf 59928551710789)) (lf 16913375466) (lf 3309933))) (node (node (node (lf 882795696851353733) (lf 963849492611383312) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4362444817) (lf 1008922872280514644) (lf 4362444817) (lf 4362444817)) (node (lf 990909030104334484) (lf 97867541135396) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727329366109)) (node (node (lf 5570453523) (lf 900805692213264412) (lf 5570453523) (lf 5570453523)) (node (lf 136901614182553) (lf 1062970465587028060) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843297) (lf 7674755362948341383224) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 3959660571) (lf 9150593959243499175976) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504451858498) (lf 13288128520) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66527500755017) (lf 13288505414) (lf 66527500755017) (lf 66527500755017)) (lf 3162443)) (node (node (lf 4362346521) (lf 1008906378532192310) (lf 4362346521) (lf 4362346521)) (node (lf 13960298694) (lf 8560199054298754662412) (lf 13960298694) (lf 13960298694)) (lf 7718199347) (lf 3506553))) (node (node (node (lf 79791760605869320014209030) (lf 756688304577249304) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16308986035) (lf 115455096930312) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 7674728330355460833316) (lf 51133398278219) (lf 51133398278219)) (lf 1139548160517701820)) (node (node (lf 10182981044251920580612) (lf 900805692213428252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026781) (lf 801722100888010760) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 7453367414664683094076) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 33537319477269) (lf 954865381221548076) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259986953) (lf 1062977062656868360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 8707854109065387671632) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424597)) (node (node (lf 10773348923201055662114) (lf 1135017065582231616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12396644407632368042000) (lf 90169885884436) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023543) (lf 684626311150501904)))) (node (node (node (node (lf 155655) (lf 1008885487811002384) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 109958679593032) (lf 3825541129) (lf 3825541129)) (node (lf 133605361377491) (lf 8707745989688981749780) (lf 133605361377491) (lf 133605361377491)) (lf 13872496543863466164280)) (node (node (lf 81000834017453136196747268) (lf 9297996766251510611992) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855638) (lf 990882084351082532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 8707854084876131860516) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 10268893331) (lf 9298122869240100470812) (lf 10268893331) (lf 10268893331)) (node (lf 4362575929) (lf 909824986230177800) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 7674755369545411149892) (lf 7852630117) (lf 7852630117)) (lf 3522871)) (node (node (lf 121506572181645) (lf 116553870311468) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175256454401242972170) (lf 8560027917512914272268) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 1409392645) (lf 900799095412162576) (lf 1409392645) (lf 1409392645)) (node (lf 7315234853) (lf 1008923970718318668) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045637) (lf 945837293393559572) (lf 64327672045637) (lf 64327672045637)) (lf 16980599019)) (node (node (lf 82209907356971112272592904) (lf 8043735262827291246616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279136297) (lf 1062960569982378058) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890928797) (lf 11946328114) (lf 123709890928797) (lf 123709890928797)) (lf 3318163)) (node (node (lf 10330428900450345598996) (lf 900812289283194920) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125908377215173) (lf 103361878130696) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 8560280149878373056580) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 778255) (lf 1135030259721961516) (lf 778255) (lf 778255)) (node (lf 59928551710733) (lf 103363488743436) (lf 59928551710733) (lf 59928551710733)) (lf 62129856946281) (lf 3457393))) (node (node (node (lf 13355901063) (lf 1008885488885170192) (lf 13355901063) (lf 13355901063)) (node (lf 7583834153) (lf 1008923971792142422) (lf 7583834153) (lf 7583834153)) (node (lf 12618104422856248672278) (lf 101166076067876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 114852675792889672121417788)) (node (node (lf 12013707411) (lf 85769423519772) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 828739301008310280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 8560226100085774745656) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195157)) (node (node (lf 10537361547) (lf 900819985864507436) (lf 10537361547) (lf 10537361547)) (node (lf 14430052551) (lf 1062960569982205960) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642281) (lf 8707800062571324244042) (lf 66528037642281) (lf 66528037642281)) (lf 3178833)) (node (node (lf 6510092321) (lf 1116992771199991862) (lf 6510092321) (lf 6510092321)) (node (lf 1712209) (lf 8560226075896518934540) (lf 1712209) (lf 1712209)) (lf 16846315699) (lf 3391869))) (node (node (node (lf 9814001127880497659915) (lf 83567179038744) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 12416606373) (lf 738667311078342668) (lf 12416606373) (lf 12416606373)) (node (lf 138003542139091) (lf 8707745998485074772004) (lf 138003542139091) (lf 138003542139091)) (lf 1007735)) (node (node (lf 10268876947) (lf 85769423683612) (lf 10268876947) (lf 10268876947)) (node (lf 68723570860061) (lf 891794094777597960) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 8707746011679214305340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 51131384569877) (lf 1116994970222805036) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874249) (lf 6789068428839538032652) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020815994978472) (lf 129756465823826) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359067)) (node (node (lf 11342749829) (lf 136347495530560) (lf 11342749829) (lf 11342749829)) (node (lf 14027399313) (lf 7305712375291212873748) (lf 14027399313) (lf 14027399313)) (lf 7986667575) (lf 8043465042451602014224)))) (node (node (node (node (lf 1138821) (lf 819734301314039824) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 963880278936961096) (lf 12416524453) (lf 12416524453)) (node (lf 8929206034056162730178) (lf 8707754996888236507156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 141303956185273)) (node (node (lf 702640716170477700) (lf 1008889885857677336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 12348547128) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556749) (lf 101167015591986) (lf 68725718556749) (lf 68725718556749)) (lf 8657838145)) (node (node (lf 12282159251) (lf 92363272060968) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 882806686598234120) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8707773037675025088580) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 8117288054694580748428) (lf 136347495530540) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14698504331) (lf 7231952416195958210572) (lf 14698504331) (lf 14698504331)) (lf 110016824881924623630630956) (lf 3506535))) (node (node (node (lf 4630683653) (lf 963849490866470928) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 1008926169741606988) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544200348022960848916) (lf 9933062164) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16846315707)) (node (node (lf 13959831692) (lf 1116976278525575192) (lf 13959831692) (lf 13959831692)) (node (lf 66524816023577) (lf 1044950569250971730) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008927827197329564) (lf 7748515317645549535288) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211529)) (node (node (lf 101715094462613) (lf 92366493450280) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276696404162) (lf 945863679390810120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908967) (lf 1044942873474957380) (lf 1908967) (lf 1908967)) (lf 3342661)) (node (node (lf 1269911) (lf 900819985864589366) (lf 1269911) (lf 1269911)) (node (lf 59929625501773) (lf 107761535320076) (lf 59929625501773) (lf 59929625501773)) (lf 7584194641) (lf 3228021))) (node (node (node (lf 40133315338247) (lf 6715317487938654404632) (lf 40133315338247) (lf 40133315338247)) (node (lf 1369155862324903952) (lf 1008926170815397978) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 135804116164759) (lf 7305757420083579682852) (lf 135804116164759) (lf 135804116164759)) (lf 139105067049149)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 12685107355) (lf 909804095508938760) (lf 12685107355) (lf 12685107355)) (node (lf 141302345474209) (lf 120958627840056) (lf 141302345474209) (lf 141302345474209)) (lf 3326229)) (node (node (lf 14698111123) (lf 981884780365135916) (lf 14698111123) (lf 14698111123)) (node (lf 15503909063) (lf 14093533192) (lf 15503909063) (lf 15503909063)) (node (lf 108807751456828358694338600) (lf 13556940874) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293521)) (node (node (lf 10805780625) (lf 1116994970222854202) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192781) (lf 127552744914956) (lf 62128917192781) (lf 62128917192781)) (lf 68727597867093) (lf 3408255))) (node (node (node (lf 1269899) (lf 963853888912719896) (lf 1269899) (lf 1269899)) (node (lf 12013838485) (lf 1044912086343999500) (lf 12013838485) (lf 12013838485)) (node (lf 1126020867820241050) (lf 8707755005684329529380) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 909407)) (node (node (lf 10537345173) (lf 900805694897848348) (lf 10537345173) (lf 10537345173)) (node (lf 68723570745373) (lf 1062930883167813640) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 114361826410556) (lf 1876163) (lf 1876163)) (lf 3506477)) (node (node (lf 85837127663781805736280076) (lf 116553870213164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 7453151215494289850380) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 129757136912476) (lf 16846266603) (lf 16846266603)) (lf 3195229)) (node (node (lf 1384583) (lf 1117009263874179136) (lf 1384583) (lf 1384583)) (node (lf 1728595) (lf 8560090972305744085012) (lf 1728595) (lf 1728595)) (lf 16712130743) (lf 702640711002193936)))) (node (node (node (node (lf 1204363) (lf 9297996761853464100880) (lf 1204363) (lf 1204363)) (node (lf 127555698237604) (lf 9298167929425630068808) (lf 127555698237604) (lf 127555698237604)) (node (lf 8929206034056095482002) (lf 8707773011286746021908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905708339384)) (node (node (lf 85771571798148) (lf 8265042148516679974936) (lf 85771571798148) (lf 85771571798148)) (node (lf 16577388723) (lf 13154115652) (lf 16577388723) (lf 16577388723)) (node (lf 105181121531399715726983244) (lf 108863597101106) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304157634784)) (node (node (lf 14429905047) (lf 963862685005742120) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 1062950674377408520) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 8707800059272789360708) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 1117009263874179116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132727140427) (lf 101164465455116) (lf 51132727140427) (lf 51132727140427)) (lf 110016824881924623227781164) (lf 3309929))) (node (node (node (lf 13221601413) (lf 7896161305839299887120) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 136347495825484) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510330671253) (lf 1062930883705405460) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 1812111379) (lf 7379454319987958022172) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 15838576735) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471708) (lf 882806689819557944) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3440907)) (node (node (lf 828750302635278484) (lf 900812291967615016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026937276495052932) (lf 1062957271447273480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 115462009143366) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 2214830097) (lf 100063074844726) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 108861046964236) (lf 51132458639373) (lf 51132458639373)) (lf 1990771) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 9150287705672744402968) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920813158002606098) (lf 76972189384712) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135254360342678) (lf 8707709969688055742500) (lf 135254360342678) (lf 135254360342678)) (lf 139104127525053)) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 16845856923) (lf 990868890009567240) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214430625952) (lf 8707854095871248138296) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 1135007169977434156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 15838576648) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 120960238452816) (lf 136904835899561) (lf 136904835899561)) (lf 3227987)) (node (node (lf 303139) (lf 954873077803057216) (lf 303139) (lf 303139)) (node (lf 53331750363153) (lf 8707854071681992327180) (lf 53331750363153) (lf 53331750363153)) (lf 13724936103172250681428) (lf 138546787147820))) (node (node (node (lf 42332338626571) (lf 1116976278525018136) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684927125) (lf 828743701672427540) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057755) (lf 114360215797796) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 14295474325) (lf 1008892084881031196) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 882795691481792520) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 127555966140476) (lf 1925315) (lf 1925315)) (lf 3227955)) (node (node (lf 121506572230805) (lf 136347495432236) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044949476249747652) (lf 8707529812508821061644) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056427) (lf 15838642284) (lf 2056427) (lf 2056427)) (lf 3318163)) (node (node (lf 1892487) (lf 1117015860944044096) (lf 1892487) (lf 1892487)) (node (lf 102158438002440724053245970) (lf 8707691946493453205524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781943) (lf 756683906530738192))))) (node (node (node (node (node (lf 155653) (lf 900799095143497744) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 963880277192048712) (lf 7046766629) (lf 7046766629)) (node (lf 133605361361107) (lf 7748515297854340235284) (lf 133605361361107) (lf 133605361361107)) (lf 70926621122665)) (node (node (lf 42334217805837) (lf 819738702581776408) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442385556) (lf 909817291058266148) (lf 103366442385556) (lf 103366442385556)) (node (lf 68725718605853) (lf 127554355527716) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 5838675991) (lf 9298113862040845713436) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1044925280483049480) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 7674737355146901635140) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 103914654638221) (lf 109958679560236) (lf 103914654638221) (lf 103914654638221)) (node (lf 127557309112516) (lf 7674584201973245181964) (lf 127557309112516) (lf 127557309112516)) (lf 68726792478797) (lf 3490145))) (node (node (node (lf 1409359877) (lf 79172353916944) (lf 1409359877) (lf 1409359877)) (node (lf 15704998026) (lf 116555749425228) (lf 15704998026) (lf 15704998026)) (node (lf 64327135158341) (lf 115458653700116) (lf 64327135158341) (lf 64327135158341)) (lf 8389615675)) (node (node (lf 44531361882121) (lf 1116976278525280280) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 13556768842) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733455517) (lf 120958225186866) (lf 121510733455517) (lf 121510733455517)) (lf 3260675)) (node (node (lf 18143619751945) (lf 819747495453573160) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681079912863791333380) (lf 990895278289027080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 221199) (lf 119854284357676) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 7231970430594467725324) (lf 42336231399437) (lf 42336231399437)) (lf 138554371817700) (lf 3342701))) (node (node (node (lf 1105927) (lf 9150548910053085855760) (lf 1105927) (lf 1105927)) (node (lf 7583834157) (lf 9298167936022699835476) (lf 7583834157) (lf 7583834157)) (node (lf 120960574849172) (lf 6936804524210208047140) (lf 120960574849172) (lf 120960574849172)) (lf 68727329366077)) (node (node (lf 82814444134824463330082835) (lf 85767007600668) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1116994424628641944) (lf 1062977062656868447) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12987084341976450695248) (lf 111063023042616) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424531)) (node (node (lf 6107144219) (lf 1134999473396514856) (lf 6107144219) (lf 6107144219)) (node (lf 12027664485213765386246) (lf 1044943972181000200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500754985) (lf 8707854103567829532742) (lf 66527500754985) (lf 66527500754985)) (lf 3195211)) (node (node (lf 6509830169) (lf 1116992771199696950) (lf 6509830169) (lf 6509830169)) (node (lf 1704138) (lf 8707773006888699510796) (lf 1704138) (lf 1704138)) (lf 16577880275) (lf 3539321))) (node (node (node (lf 79791760605869320014209028) (lf 9150341748868272947224) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619585683) (lf 778248) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 107763145932836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060608667254972)) (node (node (lf 10182981046450943836164) (lf 85767007764508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 828743699054886920) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 7674728343549600366652) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 33537319477261) (lf 981886979388424236) (lf 33537319477261) (lf 33537319477261)) (node (lf 57729796874309) (lf 129750157590536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 8707908152260916215888) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063)) (node (node (lf 88255274378863047984037892) (lf 116553870311488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396716465226405969936) (lf 8707601874500905631764) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8121147479) (lf 6715299469142098378768)))) (node (node (node (node (lf 155659) (lf 79172353753104) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1135017065582264392) (lf 7046897705) (lf 7046897705)) (node (lf 120410953375891) (lf 882786898610257940) (lf 120410953375891) (lf 120410953375891)) (lf 13872528070710259417144)) (node (node (lf 86321394720907) (lf 900803493190172696) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512784544570728470) (lf 1044925280483532836) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 68725987057741) (lf 8707908128071660404772) (lf 68725987057741) (lf 68725987057741)) (lf 8658034753)) (node (node (lf 10268893319) (lf 9298167905236374257692) (lf 10268893319) (lf 10268893319)) (node (lf 96718788228421268288241696) (lf 11945787400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 111063828348996) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 121508719730837) (lf 117653516156972) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328511995280900106) (lf 7231925394598193938444) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 62129722466349) (lf 3260771))) (node (node (node (lf 2483134469) (lf 8043681215233716191248) (lf 2483134469) (lf 2483134469)) (node (lf 4094009357) (lf 117655261069388) (lf 4094009357) (lf 4094009357)) (node (lf 51132995510293) (lf 120956211920916) (lf 51132995510293) (lf 51132995510293)) (lf 16980599003)) (node (node (lf 114909770817677) (lf 9150539907251877609496) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136281) (lf 13959422032) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 103366441533496) (lf 139103322218653) (lf 139103322218653)) (lf 3326211)) (node (node (lf 10330428896601853558792) (lf 92364077531176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 891820483057057800) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012188368966) (lf 8707854102468317904964) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 136347495825452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132727140421) (lf 8707709956493916209164) (lf 51132727140421) (lf 51132727140421)) (lf 7584211053) (lf 3482023))) (node (node (node (lf 1630343) (lf 1116971880479064080) (lf 1630343) (lf 1630343)) (node (lf 7583637521) (lf 9298167937122211463254) (lf 7583637521) (lf 7583637521)) (node (lf 12618104422856248573974) (lf 8560118002699601379364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792886373586534460)) (node (node (lf 14161191059) (lf 1116978477548273692) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091610) (lf 846753699786227720) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12987084341976450596896) (lf 8707800052675719594040) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227925)) (node (node (lf 12550643867) (lf 100060658843692) (lf 12550643867) (lf 12550643867)) (node (lf 15503794375) (lf 13959299080) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 120959835799626) (lf 62129453998121) (lf 62129453998121)) (lf 3211601)) (node (node (lf 10805813401) (lf 900822184887844922) (lf 10805813401) (lf 10805813401)) (node (lf 53331750395977) (lf 8707800028486463782924) (lf 53331750395977) (lf 53331750395977)) (lf 16309182643) (lf 3416479))) (node (node (node (lf 10403029131) (lf 900803493190008856) (lf 10403029131) (lf 10403029131)) (node (lf 12416606357) (lf 909804096918732812) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439131) (lf 882795694703280164) (lf 121510733439131) (lf 121510733439131)) (lf 1007727)) (node (node (lf 10537312403) (lf 1116978477548437532) (lf 10537312403) (lf 10537312403)) (node (lf 35738221912093) (lf 909808493555515400) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 882808888842813500) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 51131384569869) (lf 1135009369000722476) (lf 51131384569869) (lf 51131384569869)) (node (lf 12101532530700077023300) (lf 6936642381429482881036) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1925227) (lf 14093811794) (lf 1925227) (lf 1925227)) (lf 3391835)) (node (node (lf 15369314469) (lf 963886874261880896) (lf 15369314469) (lf 15369314469)) (node (lf 15101206673) (lf 7453286327881157722132) (lf 15101206673) (lf 15101206673)) (lf 16712130803) (lf 684626315713904656)))) (node (node (node (node (lf 1204357) (lf 819734304535265296) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 8265123239698251857992) (lf 15637749925) (lf 15637749925)) (node (lf 8043744303020015894674) (lf 891794097865015316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200477928)) (node (node (lf 79174300680324) (lf 83570400428056) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416639127) (lf 12348809272) (lf 12416639127) (lf 12416639127)) (node (lf 51132995575837) (lf 7231970451485188653106) (lf 51132995575837) (lf 51132995575837)) (lf 17249050873)) (node (node (lf 14429642899) (lf 900812289283031080) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 936849882931986440) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 114362363281476) (lf 6778560549) (lf 6778560549)) (lf 3178813)) (node (node (lf 8117414157133615939732) (lf 138546787221548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15772246155) (lf 7305739392490930634764) (lf 15772246155) (lf 15772246155)) (lf 110016382146554406048989228) (lf 3539303))) (node (node (node (lf 4630814725) (lf 981863889644388368) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 119854284357708) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785989) (lf 8560280123490093989908) (lf 121510330785989) (lf 121510330785989)) (lf 16846250203)) (node (node (lf 114359947894924) (lf 1134990677303492632) (lf 114359947894924) (lf 114359947894924)) (node (lf 66524279021593) (lf 1062964968028889170) (lf 66524279021593) (lf 66524279021593)) (node (lf 9298167940976811344028) (lf 107764488110136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227913)) (node (node (lf 101715631349909) (lf 1116985074618204200) (lf 101715631349909) (lf 101715631349909)) (node (lf 954873085387358340) (lf 13153894408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781959) (lf 1062957271984472132) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 10738679958) (lf 100060658925622) (lf 10738679958) (lf 10738679958)) (node (lf 51132727140365) (lf 8117450174931155845132) (lf 51132727140365) (lf 51132727140365)) (lf 8657969257) (lf 3277173))) (node (node (node (lf 40133852209159) (lf 702645109048705048) (lf 40133852209159) (lf 40133852209159)) (node (lf 11216124835160998084624) (lf 9150593986731289870426) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804116066455) (lf 7674692301558441803812) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653533)) (node (node (lf 14161240211) (lf 837755296893321244) (lf 14161240211) (lf 14161240211)) (node (lf 16845873339) (lf 936825693675814920) (lf 16845873339) (lf 16845873339)) (node (lf 140752589652176) (lf 127555697705016) (lf 140752589652176) (lf 140752589652176)) (lf 3375385)) (node (node (lf 12550627467) (lf 1008906378532012076) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 1062964968028782600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8560280153176907939914) (lf 136904835915977) (lf 136904835915977)) (lf 3342673)) (node (node (lf 15100813465) (lf 1135009369000771642) (lf 15100813465) (lf 15100813465)) (node (lf 53331750395921) (lf 129751768203276) (lf 53331750395921) (lf 53331750395921)) (lf 68727329300565) (lf 3441023))) (node (node (node (lf 13624369291) (lf 981868287690637336) (lf 13624369291) (lf 13624369291)) (node (lf 12685090981) (lf 1062926485121916940) (lf 12685090981) (lf 12685090981)) (node (lf 1126020867820175514) (lf 111061680865316) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 115457138689183988937637950)) (node (node (lf 10268876933) (lf 9298059818845317169180) (lf 10268876933) (lf 10268876933)) (node (lf 11658900736126696767516) (lf 81371645247496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925351) (lf 8560226102284798001212) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 85837127663780156267462668) (lf 117653516058668) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147973) (lf 7674512144379207122956) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 14764900444) (lf 15906726091) (lf 15906726091)) (lf 3244381)) (node (node (lf 1892521) (lf 1135023662652096576) (lf 1892521) (lf 1892521)) (node (lf 50033618231379) (lf 7231952420594004721684) (lf 50033618231379) (lf 50033618231379)) (lf 16577880279) (lf 7895909104260166680592)))) (node (node (node (node (lf 1597579) (lf 900799095143661584) (lf 1597579) (lf 1597579)) (node (lf 1532043) (lf 1117002666804641864) (lf 1532043) (lf 1532043)) (node (lf 1744981) (lf 909808496374530068) (lf 1744981) (lf 1744981)) (lf 1153058410315186360)) (node (node (lf 1187857) (lf 900803495874592792) (lf 1187857) (lf 1187857)) (node (lf 16577388695) (lf 990899676537126980) (lf 16577388695) (lf 16577388695)) (node (lf 123709890978005) (lf 111062620389426) (lf 123709890978005) (lf 123709890978005)) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 1008898681950535720) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 882808885621522440) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 115461874925636) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 270363) (lf 1135023662652096556) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 8117396131735627300876) (lf 59928820162635) (lf 59928820162635)) (lf 138554371817700) (lf 3178861))) (node (node (node (lf 11074183301) (lf 954842293356625936) (lf 11074183301) (lf 11074183301)) (node (lf 4362444841) (lf 8265105231896812109908) (lf 4362444841) (lf 4362444841)) (node (lf 120960574963908) (lf 7305712384087305895972) (lf 120960574963908) (lf 120960574963908)) (lf 68727732084845)) (node (node (lf 3422724115) (lf 8264898035527627112476) (lf 3422724115) (lf 3422724115)) (node (lf 12416524441) (lf 950335) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 7674737348549831868472) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 101165338640532) (lf 92366493548584) (lf 101165338640532) (lf 101165338640532)) (node (lf 1630279) (lf 107759924707336) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 120959567364166) (lf 66528037642343) (lf 66528037642343)) (lf 3342663)) (node (node (lf 4362346525) (lf 1116992771199598646) (lf 4362346525) (lf 4362346525)) (node (lf 59928551661581) (lf 7674755338759085572108) (lf 59928551661581) (lf 59928551661581)) (lf 8255348851) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 9297861658262689251352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11289920815357025861650) (lf 81370235961352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135254360244374) (lf 846766897684250660) (lf 135254360244374) (lf 135254360244374)) (lf 1153060609606910172)) (node (node (lf 46731190542357) (lf 837755300114546716) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 1044912086343319560) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589553824) (lf 990893080876646456) (lf 140752589553824) (lf 140752589553824)) (lf 3440925)) (node (node (lf 1286173) (lf 102258876825644) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 950280) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 127557308317776) (lf 128108474212521) (lf 128108474212521)) (lf 3277139)) (node (node (lf 417827) (lf 1008916274136809536) (lf 417827) (lf 417827)) (node (lf 62127843385361) (lf 8707908114877520871436) (lf 62127843385361) (lf 62127843385361)) (lf 13724918087124272316500) (lf 116561319460940))) (node (node (node (lf 42333143932939) (lf 1134990677302935576) (lf 42333143932939) (lf 42333143932939)) (node (lf 103366442500260) (lf 891794096455729172) (lf 103366442500260) (lf 103366442500260)) (node (lf 53332555816989) (lf 8560226089090658467876) (lf 53332555816989) (lf 53332555816989)) (lf 17181917430)) (node (node (lf 14295408773) (lf 85769423781916) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 891802890870751240) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 129754989428796) (lf 1990851) (lf 1990851)) (lf 3277107)) (node (node (lf 103914386186381) (lf 138546787123244) (lf 103914386186381) (lf 103914386186381)) (node (lf 114362699792580) (lf 666609718449569804) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925323) (lf 1062977063193772136) (lf 1925323) (lf 1925323)) (lf 3375457)) (node (node (lf 126456052383878) (lf 1135030259721961536) (lf 126456052383878) (lf 126456052383878)) (node (lf 102158438020455122562727954) (lf 828743703081713684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577650871) (lf 756683909751963664))))) (node (node (node (node (node (lf 286725) (lf 79169937834000) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 981894675969966152) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 107762072190996) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077753)) (node (node (lf 80999653353768227677749252) (lf 9150404799263056248856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437260579666835947542) (lf 945846088077295652) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 53332555767885) (lf 129753378816036) (lf 53332555767885) (lf 53332555767885)) (lf 8658067521)) (node (node (lf 5838659603) (lf 8265105201110486532124) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 1062939679260966920) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 108864805060676) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 121506840682637) (lf 1117002666804314156) (lf 121506840682637) (lf 121506840682637)) (node (lf 50032947060747) (lf 90169349013516) (lf 50032947060747) (lf 50032947060747)) (lf 68726792478765) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1116971880478670864) (lf 2483101701) (lf 2483101701)) (node (lf 4094009381) (lf 1135023662652096588) (lf 4094009381) (lf 4094009381)) (node (lf 46734814781461) (lf 8117513229723985657876) (lf 46734814781461) (lf 46734814781461)) (lf 8255135803)) (node (node (lf 5435957261) (lf 1134990677303197720) (lf 5435957261) (lf 5435957261)) (node (lf 66524816023607) (lf 990902975072010314) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 127555295051826) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 31337759285257) (lf 7896026211044618059816) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 1044938474622779400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 129755526299716) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 778267) (lf 123152819290156) (lf 778267) (lf 778267)) (node (lf 59929625469003) (lf 7453331359479384997900) (lf 59929625469003) (lf 59929625469003)) (lf 16913375460) (lf 3211631))) (node (node (node (lf 4764803079) (lf 9298122862643030704144) (lf 4764803079) (lf 4764803079)) (node (lf 7583670289) (lf 8265123247394833252438) (lf 7583670289) (lf 7583670289)) (node (lf 1761367) (lf 7305739405685070168100) (lf 1761367) (lf 1761367)) (lf 68727329235005)) (node (node (lf 10134659219) (lf 954848888547016732) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 666609712007053320) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 8707773031077955321912) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490067)) (node (node (lf 6107389979) (lf 837769590141796396) (lf 6107389979) (lf 6107389979)) (node (lf 12027736542807803314182) (lf 13556596744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 114362765934666) (lf 66528037642341) (lf 66528037642341)) (lf 3244363)) (node (node (lf 4362346513) (lf 9150539923744552026166) (lf 4362346513) (lf 4362346513)) (node (lf 1704134) (lf 114358605185036) (lf 1704134) (lf 1704134)) (lf 16577880243) (lf 3187075))) (node (node (node (lf 1138699) (lf 819738698689380376) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322962) (lf 120952655151112) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 8117450188125295378468) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056887)) (node (node (lf 10182981046451145187332) (lf 954848888547180572) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064438813) (lf 846758097832804360) (lf 33539064438813) (lf 33539064438813)) (node (lf 843811) (lf 107764756545596) (lf 843811) (lf 843811)) (lf 3195173)) (node (node (lf 33537050976269) (lf 1008908577555300396) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120437257) (lf 6051198665889813790732) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 120960372670546) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408215)) (node (node (lf 10773348921001831055364) (lf 123151745384512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12396716473473078722576) (lf 738671710534139924) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8121147447) (lf 684626312492679184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116971880478507024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 954873079682203720) (lf 7046766601) (lf 7046766601)) (node (lf 133605092909203) (lf 7748524305053594992660) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710125199416)) (node (node (lf 86321394720901) (lf 83567984508952) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512784544503578646) (lf 1062939679261450276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555702301) (lf 1044925281288912932) (lf 53332555702301) (lf 53332555702301)) (lf 8657969249)) (node (node (lf 12282175639) (lf 819747494782402600) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 990889780730806280) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 8117477227315245695044) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 121508719730829) (lf 123151745384492) (lf 121508719730829) (lf 121508719730829)) (node (lf 99740291233316286277107722) (lf 7305712370893166362636) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68726792233005) (lf 3342691))) (node (node (node (lf 4630618117) (lf 900799097828081680) (lf 4630618117) (lf 4630618117)) (node (lf 7315365933) (lf 1117010363385823308) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045589) (lf 127553281785876) (lf 64327672045589) (lf 64327672045589)) (lf 16980598971)) (node (node (lf 10738606220) (lf 8265123213309972791320) (lf 10738606220) (lf 10738606220)) (node (lf 35737953443865) (lf 14093639762) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053717661) (lf 7453367412465659838520) (lf 139103053717661) (lf 139103053717661)) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 963862685005905960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125907571875973) (lf 909834881834975240) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 990899677946413124) (lf 16577798375) (lf 16577798375)) (lf 3260741)) (node (node (lf 1319067) (lf 138546787516460) (lf 1319067) (lf 1319067)) (node (lf 59928820162629) (lf 7453367388276404027404) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695761) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 1134986279256981520) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583834129) (lf 1117010363386036310) (lf 7583834129) (lf 7583834129)) (node (lf 135804116164807) (lf 8707691955289546227748) (lf 135804116164807) (lf 135804116164807)) (lf 139105067180253)) (node (node (lf 12013723795) (lf 1134992876326191132) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 882782497342062600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474257) (lf 115461069619256) (lf 141302345474257) (lf 141302345474257)) (lf 3277077)) (node (node (lf 14698127515) (lf 954863182198259756) (lf 14698127515) (lf 14698127515)) (node (lf 13490512007) (lf 1044949469739221000) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 127556905664586) (lf 66527500509225) (lf 66527500509225)) (lf 3244369)) (node (node (lf 10805813393) (lf 102259682181178) (lf 10805813393) (lf 10805813393)) (node (lf 62127843418185) (lf 115458116829196) (lf 62127843418185) (lf 62127843418185)) (lf 1126035163082014898) (lf 3539325))) (node (node (node (lf 1155211) (lf 83567984345112) (lf 1155211) (lf 1155211)) (node (lf 12685041829) (lf 945832893937762316) (lf 12685041829) (lf 12685041829)) (node (lf 121510733373595) (lf 108862657576996) (lf 121510733373595) (lf 121510733373595)) (lf 1007711)) (node (node (lf 14295408787) (lf 1134992876326354972) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311917) (lf 9932275720) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 108864268189756) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 85837127537679366701088780) (lf 109955995140140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12101532530700077023240) (lf 7231790286609372577804) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449976939) (lf 990907374527807570) (lf 7449976939) (lf 7449976939)) (lf 3490139)) (node (node (lf 125355601207428) (lf 1008922871206674496) (lf 125355601207428) (lf 125355601207428)) (node (lf 123709085524113) (lf 7674647256766074994708) (lf 123709085524113) (lf 123709085524113)) (lf 16712130791) (lf 9150269686876188377104)))) (node (node (node (node (lf 1138823) (lf 9150404794865009737744) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 981894677446475848) (lf 15637881001) (lf 15637881001)) (node (lf 8929188018558074372242) (lf 111060607123476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153058410315186360)) (node (node (lf 85771571798154) (lf 1116976278525181976) (lf 85771571798154) (lf 85771571798154)) (node (lf 16577405111) (lf 1062950674377728056) (lf 16577405111) (lf 16577405111)) (node (lf 68725718556701) (lf 103366038880306) (lf 68725718556701) (lf 68725718556701)) (lf 17249050849)) (node (node (lf 12282159239) (lf 92364077367336) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 12348489736) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8117504248913009967172) (lf 15906709733) (lf 15906709733)) (lf 3277117)) (node (node (lf 8117414157133615939724) (lf 1008922871206674476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053962173196812426) (lf 7453313345080875483148) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 110016824881924623630434348) (lf 3178857))) (node (node (node (lf 10000375941) (lf 1008885487811264528) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 123152819290188) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 8707854076080038838292) (lf 121510330785941) (lf 121510330785941)) (lf 16846250171)) (node (node (lf 13959954577) (lf 756690502258327580) (lf 13959954577) (lf 13959954577)) (node (lf 12416639145) (lf 14764728412) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520860) (lf 8117450199120411656248) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293449)) (node (node (lf 828750302635278484) (lf 7822320299542938452008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026930679425286276) (lf 990899676335603720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023655) (lf 114362497499206) (lf 2023655) (lf 2023655)) (lf 3211591)) (node (node (lf 1318945) (lf 954863182198341686) (lf 1318945) (lf 1318945)) (node (lf 59928820162573) (lf 8560172032700990390284) (lf 59928820162573) (lf 59928820162573)) (lf 7584161873) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 8043483061248158040088) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 1135030259722092640) (lf 1466419) (lf 1466419)) (node (lf 135254360342726) (lf 103365099356196) (lf 135254360342726) (lf 135254360342726)) (lf 141304224653501)) (node (node (lf 14161436819) (lf 7379535384781250838556) (lf 14161436819) (lf 14161436819)) (node (lf 12550824091) (lf 945832893064773640) (lf 12550824091) (lf 12550824091)) (node (lf 123709823778976) (lf 129754720993336) (lf 123709823778976) (lf 123709823778976)) (lf 3424537)) (node (node (lf 14698111115) (lf 100063074762796) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 14764703752) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 8707908148962381332554) (lf 136904835915945) (lf 136904835915945)) (lf 3162451)) (node (node (lf 15100813457) (lf 900822185156345914) (lf 15100813457) (lf 15100813457)) (node (lf 62127843418129) (lf 9396191244) (lf 62127843418129) (lf 62127843418129)) (lf 112434676557187077582389332) (lf 954870333050617872))) (node (node (node (lf 1663115) (lf 1008889885857513496) (lf 1663115) (lf 1663115)) (node (lf 12685090965) (lf 738671709124853780) (lf 12685090965) (lf 12685090965)) (node (lf 1126020317460381850) (lf 8117477209723059650596) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105595)) (node (node (lf 14295441557) (lf 954848888547278876) (lf 14295441557) (lf 14295441557)) (node (lf 11658900734477227884572) (lf 828752495148040200) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990887) (lf 8707800054874742849596) (lf 1990887) (lf 1990887)) (lf 3326257)) (node (node (lf 85837127663781805736230924) (lf 123151745286188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107132035271) (lf 81373255860236) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941739) (lf 129757942218856) (lf 1941739) (lf 1941739)) (lf 3277149)) (node (node (lf 1499271) (lf 981902372551442496) (lf 1499271) (lf 1499271)) (node (lf 63228026183699) (lf 101165002326036) (lf 63228026183699) (lf 63228026183699)) (lf 16577880247) (lf 9150287701274697891856)))) (node (node (node (node (lf 873778601320824964) (lf 79169937997840) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1925307) (lf 1135017065582559304) (lf 1925307) (lf 1925307)) (node (lf 51132995625029) (lf 114359142055956) (lf 51132995625029) (lf 51132995625029)) (lf 140754200363192)) (node (node (lf 1140973581) (lf 981868287690899480) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675685277846) (lf 945864779774967878) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 8117477217419641045042) (lf 139103322218715) (lf 139103322218715)) (lf 3187075)) (node (node (lf 1253401) (lf 92366493286440) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 909830483788398600) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8117513256112264724548) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 270359) (lf 981902372551442476) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 8560117989505461846028) (lf 44535388921869) (lf 44535388921869)) (lf 138554371817700) (lf 3244397))) (node (node (node (lf 13221666949) (lf 8043744265628499492880) (lf 13221666949) (lf 13221666949)) (node (lf 3020234769) (lf 963886876006727764) (lf 3020234769) (lf 3020234769)) (node (lf 120960574963860) (lf 7453286336677250744356) (lf 120960574963860) (lf 120960574963860)) (lf 70926889558125)) (node (node (lf 5570207763) (lf 819740897712635932) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 950367) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 108863999754296) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 101165808427158) (lf 1134999473396219944) (lf 101165808427158) (lf 101165808427158)) (node (lf 56630687899719) (lf 909835981346619400) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 127556637229126) (lf 62129454243913) (lf 62129454243913)) (lf 3424585)) (node (node (lf 6509830173) (lf 8265042165009354391606) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468941) (lf 111060070252556) (lf 59929625468941) (lf 59929625468941)) (lf 7852679251) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 756688303235072024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550856883) (lf 90166329114632) (lf 12550856883) (lf 12550856883)) (node (lf 1108003719927611542) (lf 7305793448880598712356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606910140)) (node (node (lf 10182728842672787832836) (lf 9150422815860589019164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 1062926485121237000) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 8707908139066776682552) (lf 876645) (lf 876645)) (lf 3490077)) (node (node (lf 15944730714125) (lf 900822184887795756) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874311) (lf 1062970465587003400) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835670185) (lf 129756331606096) (lf 136904835670185) (lf 136904835670185)) (lf 3293523)) (node (node (lf 1351717) (lf 109958679560256) (lf 1351717) (lf 1351717)) (node (lf 62128917192721) (lf 6936714443421567451156) (lf 62128917192721) (lf 62128917192721)) (lf 13724936101522781798484) (lf 7516815427))) (node (node (node (lf 24740957921293) (lf 819738699360550936) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366442500244) (lf 909808494965243924) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133398294557) (lf 8707800041680603316260) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 7822122132367603810436) (lf 1134992876326453276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 139100906021021) (lf 909817289648668680) (lf 139100906021021) (lf 139100906021021)) (node (lf 1089999768121016514) (lf 12617416764) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309875)) (node (node (lf 121506572230797) (lf 109956263641132) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044949476249747652) (lf 6789140486433576091660) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1941613) (lf 3408225)) (node (node (lf 1384489) (lf 136347495825472) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 103364025614356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 9150697582724241866934) (lf 819734300642869264))))))
set_option maxRecDepth 524288 in
private def p23431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146c62585171bb1041e11a81e8803b017466a8519196a145c66b86ed0d561cc4083805d19aa336437686ab0e62187c65685d119261704372869f0e861be428c8cb50a36145c66b830f189600d40ed850109e613c42778325065237a400e841d084a37346678cc5083215c4230838f001a0974351c2c70449187e37686ab0e621bac35387b50dd21a8c3cf805d19aa146465a830f0a36312c01a8cd90a2e335c2808645046a187c19485991b9a15c4662461f80ba335466c8519196a145c66b850109e613bc1d18dd5077233146698dcd072e376c23485bf199d174602e8cd50a3232d428b8cd70ba2041e1d18cc51baa041c58b45d180ba335428c8cb5061e33646e0827117ed041e02e8cd50a3232d4187851b189600d466c8dd106ba0d9c65f83c1199102860ae84b880bb2c5c0838c4b04120284280861f0a3a335c11581e50dd21a8c3cf86e50d3e1e2c02e8cc50ae2076c29d861b19b2086c2d889210b26174c2e889191bda0cac2a189148d5f0574230863b0971187e58b8107189608240ed80a10a02079c3578b17196a0da4050805d198a0c4c66c85010dda1aac3988325064e0e941d0841d0862109430f8b9b19a62fdc667804d006e062c6f3845101fe04fc0e9809a8d5f2c5c65a836901420174662831319b2140427984f10c3e013435786ed0d561cc4193841d086210945fb8ccf1bce105a357cb17020e312c10481db014214040f3461f962e041c625820901421404357869f0c3d1abe0ed86e503cd187e58b8cbf008e32d41b480a100ba331418987351b29041e58b820f020d186e30f86790c350f960c78098820f147c66b8b170a4232d4050805d198a0e8c2d881ed1279028601480271bba32d202ec07709e613bc02e830f06220c5465a8cbf199e147466b839708d20f046698cc9076616bc3ef405d962e140402e8cb50a4214746258cd70412041c5cd803b0d421b94377869f0d5e1d8439a83e501423322350c1db03cd0f962d78b1706d613cc2778077072e118466c85010dce1a843a687990aa213942958cbf009a007c05c83e50766334c2348ccf07fa10a45fb818b01310f961f2809d0129041e104823703ca1b94373869f0d421cd43a680a1199203061b583b71bf102866e983c106c632fa02ec07709e613bc1cb805d19a633646e68077162e0da46e887290d3e1cd418f853b09e613b46e98cc9070a0eb4501843d0802028402280471bc9028629d831f19b201dc58b83691ba21ca434f87351ba60e146ca84f309da32fc026835480bb33646e68077162e0da46e8872b0d421acc394869f0eae1cd418f853b15262a546fd846108d236dc6678bf70b7e0ff41fc800b020e03046e98cc9070a01741d883af1736335c01b818b0126147c04e8c4b0412017a02ec47914061294251849d11e2283450481bf0d0a13246dc878101421ac402e86d7025537ee03b84f309de0e5a6fcc0a50b5e0f926e6c431085610945fb8cd3199e03346e64dd18a0213cc2778327085610946e883969bef08240f24df580460edc05280889be736743944dcd89e613c420e84251b9937c632d81129bdf1e743e3878a9bdb0c4c2b884ea9bd7190c21785de9b8f076c0168dc69bcf02e437686ab0e621b9434f8757061e336428080cb019a324c66785c1084a0fec19384471bcd37a61878dc106522fdc21280cd199d379e27984ed06ae0d6c6f2c355197d02460488179030206d26f1c3250b3237863968ddf8f761e7a6eec5211895376e32285de9bb308ac66b4dd7840a07926eac3a3077a33140388b9a9ba70f0465f852b008e0d1a6e8ccd308d2333a6e7c6a70f6a177a6e3c23703d1370e2fe811b053d007600e8077198900766e1801d0e521a7c3a1830f00ce0e342b88cd700de147c5cd8c4b045201bc5cd872d0d461af40338dc90111007666c830f0a020ca420e8425199e0074278801b08321184187850100ce0e2c3a1869f0dca2c5c1b48cd50a36145c6258cd703b6371c0f44dcd999e11a420c4dcb8e861f1c3944dc981462c5a6e3c23700de2e6a6e2c5b10b29370e0148b169b8314440198431065113f627e84f1067536fe21480bf01c936f628981e89b7717f408d845a9b7306fc0d684c90dc61f443be4db788c211a466783150b7e02fc1fe4db581ca36ce37586cf8f521b3a6d8c03b066d36be08285e51b5b04bc6d5c60d0f871b643c387c29b530c2408185e7051a18346d3c7030fa21ef2564cac9045608a456f4ac9959208c45834da380de0242600c533042e166e14a8597809207f226fc59b09be165a5fecc0104ea2ff2003c007000a368a332c0c9018e06d2331c6630cee19926d2c04b003d368e2e0825a9b43043c15c81368e771dec39d4d9f8f8e1d0a6cec69f0e69366e39a87c70f2d366608881b49b2f1a9c3ae4d958a560d1a6c9c6a10f31175e2a984e50bad169e28c85a68dfb1a9c37e47378d421cda361c5990e861f1c3ce45a7862e0de419b45a38f0604663d686c2822f045408c801e8227169c27785a2821b045c089801e82170434085801e9b2318b46c7c14f08e5363602681fc9b17321c1188b869b1316dc2d98cde995f362466383bd195d36261d583a51971338e1de8ce29b0f0d6c1b48b4283cb076c0f24d038b6616dc6814d85809206d26c1c03b067536066c08bd5077635ca6c0c3bd07722f426bfc1cb0619) (q (ReplayFast.packedGroup 6 0x1eae11e8e308f530eac70647a7877a382a3cac0291c310cee18d833a85570aac4324305860a37fa3aec1db0eb91e4e1878e088f0f0c3c6ec4311862236523bdc0311b791a7e0ed869e8d4f00cc353476f8d2a19820f0c1db03c1132e25e84ca86870c441a1434986220d22146c30905190e36189838c851f0c24147428986120a22143c309050d078e0ed81e283d3076c0f4425d83ba097212cc1dd04b11c9e1828d7e861b0c141864325861e0c92191c30f06450ca6187832887f70c541fd434586220d121a3c311068d0fe618a83f887ff0c541ff4467897e119a392c7270e491c2e393870a818b1e1c06246df8f0e1b7a38dc7870edd1b663c386d8801f1c6c00747198e361c6237bc71b0ded1bbe38d86ee8d831c6c36046b98e361ae2380c71b0e011aa63bd86a88ea71dec3a946bf8ef61afa3afc77b0ebd1e463d687aa8e831eb43a046f18f5a1bc2371c7c10dc51ab63e086ac8ec71f043b147698f821da239fc7c10e7d1e3e3e687ca8edb1f343b6470f8f9a1c3a0d6c7d103591dae3e8876a8ecb1f443b2470d8fa21c32381c7d10e051e363d487b48eef1ea43bb47178f521c5a3bac7bb0ee91d3e3dd874e8e8f1eec3a346f58f761bd235ec7bb0d7916a63e485a88e9b1f243a646c58f8e1b1234ec7c70d391d5e3e387568ceb1f4c33a478b8faa19d22d4c7a70b5114b63ca852c8dc71e4429646c78f2614b2275c78d09d51b163c584ea8d771e3c27541ad8dc606b2062c6c701891ab636280c480d71aec035400f8d5a003a354c6a9001d1a96352800e8d3b1a74007410783b6142c0834307807e10ec72b42cf860e0b3a165c30705950b3618382cc88cb12fc232444b8982112a224c4c108911136260844c87170c4c1c5438f86260e3a1c4c31307110ff618a83fc9cb312f426444c5897a1312263c4bd098d38ee18b8e3a9c6b072c71a4ddd842a37726c1c3171b05221e18b88869c570c747154dd58a723752649c31b192537061878dc09b8f143c6e346b1860e1ac227ec03b09f9066e18b819a9b630c5c6d84d91894e364219cc31706710cde18b8336866b0c5c19a4e57862e0cea199c3170665104e18e841288370c7420d4415863a10521aac31906a90e5e18d839688330c7420c4e558a3e37322d3c03b0b4d37e605e825b1bf20392729c12b1ca31e0436bc7c10dad393e6c681fd0a660e02726c033064d392e0728e499c0a0c9a383c7c10e0d391e0e980b69c8b1774721c3271c831cc43db4e3f817a225a71ec6d10f6d38ee28e833a9c7301341c04e378c5e18a41334327861e0c9a71ac4bd0d261322719c4a909b138c611f8241104938be349848b01ba21846a58e2c984b30942148425180d309661284311a39105e18e84169bbb14cc6ee801103f938b60de82e3028605c268fc4291a3d24960df878902e21b8639386e0826f074c09b44cd897a133243fc5330acd218e3c087bf8f821efa430c4bd037e122c26442ab855621fc43182a710c121fe15982ad12490aae15a82ab056221fa592cb251c5a05ac0b68ac69c5b2bc40b38ada9c0714cc2b14b2595ce2b340b48b249adf14847014d2f987234bc2138d6e937b19e433d865c912f0c3c01980e31c0a0c9a20bc5cd082d219644b886491bf26f447688df05c223321a8c5f906a2117220bc0d7082d274e18d857d09fd26f64e9897b05c625aa494c1d509b1225e44b82af054a24a244bc935055226f2443c0410675219644388650546225a715c0cd083138a6133821d003d389e29b867c84b7077412d49d385ce0bb44e94e25863a033420b4e238c5e0b72710c31d082d07be28f81ee8f371e6c35bc77b0d6d387e0a681969c3b15f403b822491e312b41f8482b905623c403f897e9c37386c69283631a0d386e1b4835d1a7d385e5cd812716ed385670a8e17176a0e8c5ed4e179c2a385c1d08bb89c330da428383269c2f0e9c70acbc517820ee45d74d0f876a0ec41cf8d0e9c27029c0548aca9c2319ec33b861c9c1f044422d4e0d87520e946964e0b805e382628683288e631dec3984e07835e06cc09f475d817e00c42148dbd1b66038a368c77b0da1079e28981db0eba1d5c3d487c70dd61ebc0f382b50bb9381639986d38e361b4a701c04103dd363629c8d8c9c030fb41e24dff8d0e0c326fec30f075e14341924dfb8a1619142cc4df98df21b226f7c09b0d2a19f26f6c1d7016d37a630886130cf91be63e386f89bcf379c2c5858d1471379e4c78589135505060a085130a1e34d20a0cc6b0a1631b209ec13d03620502145c3090515379602e872a9bbb146c0f74dd980520c926eac2911b19374e68a83bd178d374628d8dcd807207ba6dcc117003e05240da4db7897a132c0b78d4b8efe1b6e3e686da9a37044409f409b8c5618a427f4097812e004c04d4bcd979a346c6db8d0a979b352c1d283a31799352e6a583bd177936de1d583a31761324e038839696a318c4202847295272cc45a883bd15a91f7e3ef8d1b07762f323efc3b9077e2ec23cfcbc91ac60ef468b47998a2e1e162ba85a08e871c8c39ac7870f091ace01b8665003d1ac631381470595066e01f8336833306640d7819a8d5713ac6f785988d4f10c405e80e48d3f14240f3461f83a604fa2e8c1e509e7017c11ac6e700bb1f24359401d8a02017466a851b0a32312c65a81db006a00740f4805d19aa) (ReplayFast.packedGroup 6 0xfec6df80e3088e059c7c2812706aa0d8c623826918a53e1e27685011e3216fc27785dd0c0e3e0c3b086d31b7e059c62b826900393e16501808513013e0e2df80bf07f60ff4223846106aa0e5c6438c7518de3e061d5836314053c662df80bf062a076c10486a10dca1bb478c87570da208dc1fd8dbf088e02141aa8a031eff0d8c6a04f7b8b7e02fc5c382090d421b9437686eb0eae1b443c683fd1b7e177c230815d0c7612147bd4f7d852207f27bdc4b917a13de67bc8bd68aa714ac1b185529ef335ec5ae80bf0a02008418a8f751912076c11b820903ca1b9437686bf00a63de46b0405380d20eac34e808900a6280a7bcc98106c6354c7bbc3c11a853dd61db836b14053dce1d5838c9ee30d8c1884f198dda1b440718f1900aa260278ccf1913153dbe134821a9edb30bc6bc80bf0a0200842df8d77190a2f4c5ac81db046e3db43bd83fd0dda1bac23086d10f1a36fc2ef87bb02ba18ec25c8d709edb076c3b087570da61bbc3d780e30ef61a842ef858f00b6280a7b5c6d301c53da61de83249ecf19ec33c865e88bf17f422f46c380d215c41d586c307193d960168027159d3d8e2348e2a9ec31e347afc25d0d4e0bac2ef4f5d82e618343df86dc8b87030c2e14f5b8a2a00d40f445c38b860ff27acc3a30ae216627abc78d0f413d5637c871492db0bc44b64f538036005404a4f51802e02527a7c0150036024a7a6c01b01313d2e28b85609bb710a42df8dda9e93181c2ee4f47846e07923cdc05f0f3615427a2c5b70aa13d0e29585509e830a943ff4f3f8d4239bc1924f3d8312026279dc9b3055a278279cc5170b413cde6e787389e6b01f434e4f33855a0acc4a44f3189ea1672797c4ed1e5b13d42d04f2b8196099a3e1c7c3025538fe0ae84ba846b10c471f42078062049c10382349e533a0c3504f278b621542792cf1707f522964528f219e422712791c6ef0d3d3c8615282ad13d53c7e104869e9e3b365c39c4f1b804e1a7a3f2c7e5054e1f9a78cc6e50dda1a74368807d01c93c5e3af86ec9e2b15d464943438a560d0a789c46919253c460348df49e1f01a40454f0d8e121b640954f0b86022302784c0d70b9a099a783c5750b393c1631d859c9e0727fc15689ba9e0325ec15289589b8b140c6e24eff8d7a1ba277ec16901c93bee1b1852b0693011c1a44ef98a620d5277bc1e90bba3bd63c686ea9de717042ee4ef18e061c722e5ce6f03c9171e2e585c69ddf18943254eed80620782775c1d50222136433c845c9dd315dc2ce4ee7877a301a772c111027111362f2810508993b8e01382070a2608d603082350d4136960da80d51b493b860ac863908e53b7e34a86189dbb1a6430c4edb895635fe34c8d7e8597050c31282ca835b1a4c76d411983761df43c181ad0232057c0554edb83920f6c2664ed98bd604241464ed7892205ca76ac1050bca112a769c7070e213b4637786ba9d9f095c1414c4d8fa219323e7c2eb0f9d2c6658c820f0406313258ccb19040a2bda766c4cd1d961c2c3c446b380de1aca6f3c06f013136066c08de7134d3b2e15681030bce0a325c5c23104562e2a764c23104562dfa763cba10452313a70acc8d04522f726c0cde714ae163c51b47a99c2a1ea46c08d0c9cc71ef40a182eb0c4a398a762c98310ee269c4aa85490f5913ee70e847700e6054c11284fb003d362e6c5822b04522f5222fc11b08bd3b0e3118e449d83040c082895081ab035406881b49d7f35445ea83a51a4d3ae643e858910f122d675c858d11693af620084569d7703bc00f4eb98b1e162c4514eb79b02348a75ac48d091e121c4824eb38022005c04c4eb1829a06d273fc0591cfd15ae31381471cc515a62b484ed0ad53abe1aa83c89d5b100422d4eab80b204ba754c57b04493a9e0d182cc9d4b06fc1e98e729d47188c3254ea1825e1b643844e9b9d3605c2324c489038a39643e886489c8b1a147224e9f829a065274ece1d07893a6e36f87128f9f050c31287cf02e53a6604486c10e653a5e6c9872a9d2b00ec71d4e9386960f0a748ccff17fe10c46734e8f8a6a0d52746c1d70d2e13721bdc34b06f53a2e06e816e9d131db43bf4e8782e63a1636f87229d0739bc19344db8d2e136a132c1f704ca007a704c6971c1136e60478db88e83050c3a04e818292052c00f474185d61d0273fc103025d1e9636087a49cfb17d433e4e7b8c660b742e3c5c70cf91b9e6c986e69cf31c8c39a84cc9cef073409f4e758d3a1b940f44e6585d63992739c4910d0a132a3a0c625059903c63a0878281d303c4074801e9ce300ec19a4e6f8dde1cca736c49f09b139ae31c84769cd303740954e6788ee11d420084ba9ccb18940a1877d1cc71c341664e6183a602ba72fc03701251f3e32586e18dc21f3a72ec1470c4e0b3272dc34d09fd39163e984ca9c63147419944db83a212b426d4e1983a21372706c14f08e9382e29c83549c1312b46bf4dff8de21c826f5c743099504ee087813a9bc701c404c4dd982e6352c2654dbd8c5a11d26dbc1d709b136a61f78d9583ae13726bfc1d109b121960a2862307ea11923efc51906651f566cb872e8fa7192c3e8c78f0efd1f36082812a8f97144472247c980f202ca048c03701211f1e1878de28baf14142eb47c1837e36da264c68b09911eee2858dea8f6b144c6ed47ad855a36a23cfc7df0f3d))) (q (ReplayFast.packedGroup 6 0x1504362474786d21e1a39bc5091bed1c6e2bb82248dab00fc71d46bb8f7e1e2a35bc8630c191ad66e7872e8d6313b479846a98a3a0c1a2eecf6b0e6515b62778e568aa31efc30644c9806a172c194446781c60ffe71e85de87ef1af435a432f819a1052119c5c1017a0c9c39487330e5e1be43698f6082c30134705415f897a12242e984c910c61822097c2fd1c45041674b85508183083c793407d82be0414010832f16ba144c060841d07fe08cc03e8013044a0b445914105865e2d7428980c107fe01f42df800b0026041411b841d161a0894163825d0df21ebc2ef863b0b4a2d6a082c0210a2610740ed85bf0ef61d7437286ed0dd61be43ab86d10f1a0fec6df85dd020a0584586825b055a04bc36a87031db10cbe01f832e80fb00fc03e832f817e2bba03ec0c116ba15f42df832d083a010401f8021002201f45708aed03b6144c03483f70dca0cba1fbc4f50ada0c543ab86c50d3a0fec22383410d510cbe6e3857715e501f60af8b5d0a26030403e81dd0ada16fc20e8021062a08a43bd875d0dca1bb437586f90eae1b14368878d04b60fec6df85df0bba0ab423381610d0214ac6d7407d865e057c289804100fa0fdc2be84f50ada16fc196841d0016008418a87610f721aec1fd85dd0c02119c29583410d621a840ff85670aee2d8a358c4f50dca1a740348b4b1e962d22233c32d002213d4223835516850cbe0af804100fa0fdc377832e87ef076c2bb8b0680fb010403e81db160501f6285856d0b7e0c541fb807d0d890fde02086e516060cfe11b877a80fb00842858f850afa13d42df832d083a010400883151b3e1d5c1fe83fb088e0d54233807d07ee1a7203ec06915fe2c2c58f8b3f0d5e0b4419f807d13ad119e6cf86b10c4e051c389871b07ee1a740348aff08ce05a435743f786820e3459f423384660fda357cdb51b8d1aa61aa8aea818303041ff469f9e3a0fe21ffc03f15dd030606083ff16b9161e0b38dbe87ff057c21485bf0016008428983ff1b7e1b443db85df0c763ba21ffc3ff02d22d5a29fc2fd04490ffe0ed802107fe0cba231c5770b410ffe28984290b7e02fc1ff43f782ce36d40f440c18042004c5ae80c102bf010458140c18a2610a42df80bf0182057c5af83f707ff1b9437686eb0eae1b443c683fd1b7e1abc2ef43f783b60cbe114877a82bf10a42df80bf02d236fc364875707fa11842318b4b018715f41cb40c18a2610a40af400b8076010401f80210026004428e832f06621464029800b08522d7400880130042002c2148bd70022004c010800b0852322400880130042002c06084291af5013e0278086818300440098021001610a46bc82090a0208dc0f286e50dda367435f84290182180c0518f77016616c440640c19aa6028c006c06907560222005cc2f15de13bc28084ed16ee030c005800d17ce3074104823703ca1b943768d9d0ea6180c60a83c10182308a006c4ef0a0213b45f18c17072e082411b81e50dca367430184610eae16fc00683ff088e0d54608400d841208dc0f286e51b3a180c0068c11041208dc0f286ed0d7e37d41e08c1e801730ec5f28c1b0b7e082409083970dca1bb42308d9d0eae1adc3018c1306aa0f042238c2107fe0dac052800b00bd030e0618c308243082478d40c397c6082411b81e501431b946cf838c80a713bc28084ed0042004c008831507e63db4050812100a62dec5b38b7d03b616fc78f86e50dd636743ab878d0f6a2db41fb8b730ae21b142958b7106aa111c0618b6909e200541688dbb04cd0fde1cb846107f2180c223835516e1014e0298c30818708242df80c31e4a3c6a029c4ef0a0213b45f18f75041208dc0f286e51b3a161c6118053183a0f043018c1480a7082411b81e50dd2377c37686bf0dca367c0ed831500d215c41d580530a7e0fdc1c74587841208dc0f286e91bbe1b940ed83150b7e161c60b853f8ae20eac36285950a7e280a2c3c5bf041208dc0f286e50eae36741cb846107fa0fe4005844706aa3dc4608438d80d215c47b9412189de14045798ae115ea2b1c11b85bf1b8e1b9437686eb0eae1afc3c685df0bba1ed431d86430c0e2b9c5788ae504d22b8c2e18461072e12e4576815d00d20eac04540a189de14042768021002600447bc8121160616fc05f831503b60e3456f858707f60ff4223846106aa0e5c5688ad30a5615c423184eb15b61e3436785df1b7e18ec050458783b61d846cb87570dde1ebc34f877b0bbe17742a2858709d50e365ad815f8b7e02fc6e386e50dda1bac3ab86d10f1a0ff46df85df0f7611840ae863b09722d5a090c5bf017e13bc28083151ef6311c09081db04121a8437286ed0dd61d5c36886bf0f1a0ff46df85df08c205740b4863b072e12e46b98d4d046e014a090c5bf017e13bc28084ed062a321c0af81dd02421b443af8dbf1e320d8c0238a0300fa1aa20afcf7509de13b4620815f0eb21d6c39b8747071a0eac61f83c1187a180e2958363008e0d1a1c6cf751882280c1b18c3d078230fc03485710719057e1fd83fd088e11841aa8397187a3e0461f412182421b243ab8f8282431edc2df85dd0c06181c64385df0c7a3e1405f8dbf01c6057c0908c430dfe096c12e828d0e0a1c3c1664f859bb6059c3db86d11b7d3c661fd844706aa31ba623c4ed0a023c642df80bf1f0e1ebc3db87570da2) (q (ReplayFast.packedGroup 6 0x3eee66b8cb5077a2e6a743ce8706193ee607b813c9e0325bc152894a9dcf3ccc78047d98fb213fa761c17f0131394e761898498e30b0430c4861838a037472988608c4f036c12b827e828f189c0a38464961731c41ae8c688ccf15242a7891e8c9b19347d6460f98623b9c5bb460b8c1e199c305420d961608327dbc08117653ed63428fb499bf0af466f4fb5891a1312684c68b1a11121e24384891329352e6a584c69f670efc5d94f9988ba3e6422b4fb1845631ea7d7c1c502063e9a370c6e102e136d61598db49f5b2c0c1028b589f57181c6ae466b85e22322326c2031909192634085d30c99057e0e2815f0ba619ac324417581ba05d2706c4a71c191f0e3e186089f531a2c2664fa79ca6131a225c1090895249649284ca9a97352c5724fa58d0a122472c47ed8fda090c44a4fa3835e11ca4e5c2b3054a272a7d0c227045a2e1a3a1c49105e21d0a7cfc4a9088930ee0e28c3a9f3b38240894d05854e34127cdc4a913b53e6608a84189f2f301c608835b185d3e5628b83849bd7097c09747c183461f02145c10305151c9e3498deb0e4d3b3634581c51d993de6081812a9d9f0c8424a80dd1811386e06d8ece9b0f0bc44ad4c7d9c36361a631c5491ef1317e1b4836318bd2c065808c6306d231f244ec89d048a22327c9c03506513e46332811c9f1f0b5c0da4f8d87da36527c5c5e7055a183261dc68f18761332326c4930c993e264ce848d13153e1e1958522995f2d642d88b5a969732bc5d08b9307462e5a5a3cb4716960e9456f4b4787462d1a69bcd3706ba34527c2c3a30f253e0e15b89489eff2d6c7bf8d769f03009c39b8363008e13ca7bdc3d910153de634487ac9eef00d43504eff849e201a2d1c0351dfd02ae2d180aa9eeb15246ae4f73837a0bc41824f719aee2f4c1de8d249edb075c0574eff8b962cfa0ceceff03c905de5ad8d2706ba35020bac175033a05da0cfc3d3122d04c601881e4825b04c40cf812c9883068c0b84249847e310448f8249101928764f0824514393dae16882809ecb091412388209ec3091412388269eb3146c6c54f49974608c46704cdf83da086a665cd89199a16c46654c8d991a2c1c1b48c6a903b337c58d836919711ff63fe8245048e20723fdc231170108fe11f87ab048a091c3fd4a0d8b1616345064f47960631ec1b38c649bcb379412282411255379649d823d13bd282e50f858f141531366268c7918d60e846454dab9bca019249fc58b0b1a24fa5b3c5e71b562d9a74bc68d03863a5a7a2cdcf1485361e5ac8d8716691ff6417824313bd08fe11f87ab0ff93cc66ae85b11abd3ca61f68dec8aa30c342a8871e970b2e140518b009e4f1a2c792c1c5099938e671c81fc9e3f0fac05b4f1b8312025a78cc3a30f0d3bc64c4858912fd3b5e036817d01313b0e4b7824b12293a965818c6506ba31ba74bcecb1de20c3273fc99b056625ca73cc2a710cd03c607884cc9ce70fbc6f64e3d9c7a32123e2c7bd0f8a1c0c392828d033e0c3271ec5b1190d31ce1b18c729b6b070c6da4e15849621aa684c1bf1a11382e72984cc9bef16244be4dd790d6093c3f14dcf839636d23a1ce350e861c9a6dac6931cf21c9a6d9c6071af536be127880e9a73061404b4d1b849e2042684c6b70999003635f800c9a0b179c3064c4d989a319c1d38c60989b0e8c1dc8c76987f00a461f423f848608fc4994c419882200c12587f8988f25c41258916988309341278912987f017c6f28786987b248c2c489168d77179c35d860c98771e0c3c885b8974f244c49182e512212e965d383a31749308e0e780b698430e945d64c1d80de025260ac1af015d06460e78190928b247c49e858f1289304e2e080bd04b90416082832497cf073c057425b817a096a124c24912f11abe01686ae8f8f14343e34b8b8a0a3d220afc68102bd2df62858f848183140c060447b88f63b0a5b6cb8b1c292da60df8ed68c931a143244b67838239fa5b1c02d1e8d0cfe0ed833e8b0f00ac2c348658a1a3d6223fc47f10c92d3e34587ac967f145459f4737804e1cda5a4c0351ec90b2e17582ca968b06fc7394b4383aa346a5a0c6971c651e9e18787a68f2b0c3c3ca477b83b61dea393c6930e4d2cfe01a83248e8f141c3a34b198076378a106cb19040208345824b3188d20e5a027c31300d2013c34e4b2d8a3236c2145c5e7051528de3478589189a3a92425c01b002a02b40c3809286c3074426b435986b20d9c1b08d0686b32d0c1ac8b34906f20dc1ed83d9079a20e241bca3710960f3c41b4a3787ba0f4451b4b0b84162c6257fcaff0152029c56c4aff969a028c5e34af5839e06d2579c2470fc3093c4b7435f95fe0d7c57a836315e50d7e57f87e116620d7c59c4aff96162bd457f8af296171f845964aff95ea0dac6824af395e6346257ac36706d20d7469c4af386d60d8468447e18fc22d3c1ad8b408fc30d941ac8b44838f06f40e381c30fc12bc63ba875a88df15f403b84a7072d01d603a846f072d2bb6037822495d71a5430a4ae7837e05c2572c1bf02e5096e2e0825a95c700c46da86a08e77180c39d86ec940736cc501478b8312397a373c509040a1e2c37386a0940700c407149d78e5a377c2c845a589f213c42d24887806a3ca23ddc51d1b611e2e28482051e891d7e01685090452375a3aec521110d1d4e175825c8a83) (ReplayFast.packedGroup 6 0x1e4a835c643093541a63ea83f8a0cf0ebc55d50658aea2cc2831c521066d418603883c4871312fc2b88388868713041a1505f80d20e2a3b8cd9f0ee1417625f84c1097a28cc514819b09ae0d2c0d884589c1f17c47074f05897e12f43ad87751e0a126a59fc4bd167e412c1f1505b87ce1d3e3a786e8a09f12f48274de38316378a02fc02300bd3d0e39e8d9d0dde1e5c39b858d1e85416634c8928a0af1a3c26550558c8a142c2c9472783961c9a829c5f30cf9178e2f1828c818701dc0614ef788a206d262fc1d509ad2c2e180866286b72ecc5dd835b17a52bf657e8c5f16152bf65828afb06b62bf2754c2d51d513a6e2898ef69817050c74d87408b9330dc60583a1183517162e485c50cf9414628e8336a09f2cfc82583e0a09b14cc0fe504b8e9e1cb2824c5ef0bda13fa823cccf19b2109465a504585820af42b4504389521352755c34b070507060e08eaaa07f155481f50418cf62baa81bc68f206d40fe2ac809aa07b1a5432e503b87d240e61a583c6a06f07241ef84cc9ecb1144025835480cb17c422e406380ca00040314d438a221a9c2e083fe95e714d433e484d9a52350c5ae414b8a420ce2074c1b5029603a2410c5330ac120264048f65049e090c4cc4809901220823fec7fd100a2bcc4c2483d909a090c4d64809907a091440450358a9218327b2c9731eca27c2819c97b1ec227fa818c03f0669185633b867b0c2940be0ea80e78d321372070c0e7000a0382806c20316c51e6e02385b10a06083c29583630f3538ce3478685140138362188e829bb7142c6ed4b7d80562df26d2c18b2019273e2bf89ce8fe707043f9428b855a0a2a6a6c1d51c652d8e2878b629a2718b4706404f8046013a5e6c3191b492e5e1db839d172d2f165e68bc5075e0edc1ce8bae9963344c65883af076e2e4a658cb99077a32c2689cccd19720ec45d04bd19a462f441d28d4c99e30714678496192e225844624bc5978a0e7c1d88d12978b2ee41cc8bc4a05b38ac2538fee977b0e845de4f3f8a2a00d479f502b93ca0bb447b4e438a2200cc2188e430bc140a666a820f162d409e21a875c98831a4462050258a120d8c02384f2a047037462042419226217c1598920847b08f412089e8a043040c7b8c1bf01ba3dc280fc3b7073a2efa80eccc9162e0dac66a501b9fc6187a7d3c1c51f4d22ee495891505da22ea80ccacb06d22e4a45cc1cb037e22e280bc9131b9e247280acacf15a20d6c56e501391a625e24b1c973118e0b8c4b14137821604da741cf5b0a2a00d47414cd199a20b12647c511191d40467ad8e6f167d4026142900904f933461488282996732cc218842719a132ce65d84291965403e2e085dea01b00dc21b8fee9e9b00547a64cf58b7e177a593ccf5164e2c741b28b2099eb33d41b5836919c933d6674836719e93fa65f18127189513ce01384f30d4136ae60381271969209e3c380291b551f2e01984310f9517362e688269fbf00c457449cf8a1a05024e6c1ed0a45235e46b88e312de0b9c4e646e18dc2273a4fccee710d527664fc8d4b13ce0f644ec4d4b87a60f3c4ee495f92ba06fc6a548d791ae0bb4171895e91af230c17088d69cf307ac00f4cc79dce39e443d485b97420e7c663485390a6216a4e7cfe91fbd258617182ed12c1237617389ce882b035420a48d391a6232c17088dc90a70acc4294c27984e109460445a38a2a168a440c2a705662202144c5e70511402e32d82770889402606580fe93f327a44ef83cd13f13a2e0dc8e8a91a70bb4171896890b333fc3038cfa8dc33fa40e181bd10b1189631281430c9511963118145090a1192325c6e10c95216e46982a510b52d167328b44a00f3ab425b5005880a12ea801c35d17654006251865c9bb30724040848f1bb13ffe5cc80a316293ff60548ea09ff703ec0cc4ff9895219823f9c1c303721fca7d5cfab1ac13fde0e584cc815702ac2654ff5821604fa35bc68b0d6d209e06b8418902f127c32e47ef8bce0a9c2a847e58fde1f9415982ad10251fbe41387ef054a205a6a1c35d1a853f96066843c969b2d347f28cc89fe716dc5a7485390aa0a9c4294d4b8286352a5e1c3a107762f0a1b7c691061903c6078836e9fe31a341864fef819a03fa143c103050d33de67b85b119e93fb61d28c0a88f7162423d45518d1a1542781ccd70b6233522e8c047004e1742442c885054e22524e5c9cb1e053fae01384f303c13cc679885b70b6635da7f4c1cb037e071442a4d3799f6339c1b48b2286b30d6469b8b4c9fcf2d3468a83691ab93f960938c1e9fc706c40574fe1836202da7efc893037223a27eec50d187d3f6e03681b49fb300fc21c8e569d8701b47614fd782f202627eac1af016d3f4e18e831708793f461b48ad89f9f00dc04c8fcd803603fa7d6c33708893ea60d880b49ee3122c7d34ec98a923dc23e1c5d30f853b1e7648ec68d6f3ea42f286b68c9b19341078fac9f97102c2e74c41837231041864fc981ba070c1788497060a310638f87230dae1b7c62047c38206179c3e14f559eaa0bda7e3c56104353ee615e8fb89f8b03741908c0690c70d2c22b460b90c6182a620cc4102551db63b686749f87098c16e4e5191960bc44d746098d02174c3044cf19ca204a2610ccf1184233aa608cc0718220d745774fc1857e3b727dfcc310b6230ba7dec14d025d)))) (q (q (ReplayFast.packedGroup 6 0x2a243a88aa500821ddc12c8ab7086a0cea12cc52d151d06ae55f8061020e2a6c0078fd8820f14141b283af020e1d34395878714c902c625e836b071501863568061157602c40d58e9514e106ae55f800f03560c1c21a841d0a0a2a0c55785bf07f202fc3b0875714ca1b4c38086ef0f5e00940908b8b15122a5413a826b15322a446df875319e906ae18b853b001e2afc1e58ab714e2299401d8db1070606ac21c837b07362a9478a8071080e0d3c00f41ab883a10fc55785bf07f21d843ab86ef0f5e06ac0908a88835709e45c58a9481631ab40308abb0a76003c55f84bd079602c4020875d066e10741c181ab156e29941da8745014a10e41f18aaf04b21d2a0d5c75d083a2afc21a8aaf07f21d643a686e28163018455d800f157e0f2c05883070daa107421c8ab7076a41740d58f0507f22aba0d5c5730aea11c2058c6ad00c22aec0d5853b157e1d14058841d14ca2adc544843502421c2c55740b18a761ab40308abb03561d1403c8abf1c621d3c058866f014a2992337c4c1097a0d2c51e8f6d107502c61e58a65014a2adc03c84c1097a0d2c33788410162073c4838085134119be25f84c11eda208c41f84c10942127c3fa88470cde069c0d086690982174c422902f05e21fa406e864a8e9f01e426084bd069628ac7b680a710651d1618b800f157e13041e58479076a0dec718852d1d562882296c42f15050dee25f84c1087e0dec1a58a29069a10141e2857509fd0dee25f84c106f506ae29d800f157e12fc26083cb07060cdc199819b0026107429681ab08f20ed41bd843e8a5b01f41fc87610a5a2a220d5c079097e130425e81ab140a28245038401093a2ac20d5c1ab14d62a1c545839f20ca2a12385cf1707f10e2e05283e280c31ab454d80611575014601780511b960c92030c00f00c20e6438540618a76003c55f84c1097a0f2c030811307160f8c04e85a10aea1d1404b8a7100fe20ac74988f88e8b12fc25e84db1a2628ca1c5c505097e1d2c3a68d9f0e560c94001838b0e1716842ba8aa48dc712f42db80a707cd01ae25f84c1097a0d2c523400f801e01ac28c86ad15711b1e1c48771151d1ab61b58a648ce716bc25e83e10eaa14b63778120864712f41ce838907c21d343a2406b801e2afc191850109de148429686730b5e00ec5448205045601ac25e83e107ce0ecc1ce809d156e2a940388c931e26024c2528aaf0942062c5218429150519ce28e8aba8b07006407f452d8a5a1484544452d835629c21bdca050802281a191c00f0a322ae20d5c4bd0b6e1d7c053905a80d71d3c0f14061898226341bd897e801f2a6c55f906d0a02003c030806b156e0eb421581ab064509663ab83f883571cac3a68abb020f12f41d785af07c101ae03583ad156d01ae836851f020e2a22030c00f20da140425e806b00c20ec401783250e561d341f085af03562aea030c06b157e41b42808061084a1f541fc80291b2e1cbc19183af14be147c534406180d601840d5c51f1511018655f906d001e29c423c84ef00c20ebc1cc8a7480c312f403081ab1b81018628084bd00c20c8c0d5c72b0e9a06aa030c4bd00c206ae1f085af1575018627884ef0a0212fc3a5874d1b3e1cac192800307160182035c00f0a762afc83681df0a4601ac0d54061955601820d5c113020e0e6401a84bd035602742db820507ce3c8c3aa41ab8a0200d43ea84f1035629b455180971ea6129c25784188357140401a87d509de06ac537820788d2030a0d5cf131926364404b41078b6e413a035d06d0762029c59f4051897e417a007cabf20da13c42778ab90a2e146c53987290e66299c6cf86ef001e29a452f83af071200d48348a6114c611a47898ab514b60cfc52e400f8e561d343948d9f09de140425e80290faa2a341d7838907c60f84052800f14d62a1c7898a84801f003c0288f3e80c329fc7898a80801f00a439986ef020e11e436985010ce2069c0d08669001e1dec1038f3f0b16015c7218f5d1581003e26087291b3a0d1404e8d9f0712140401487d50e661ae4278800f0d5a3b8c03081ff00d6170453c8a7d018b01bc578406b8e2213046ce83450dde041c0ed86f9061e140433986710cde069c0d4806b1eb6160c16686c504b214b4385828c80d713046ce83450dde367c1c485010faa0c3c7ad81db0ce619c40d381a90356160c03586c50d3a0314363400f813a003c356c0571e7d003e2608d9d068a076c6cf83890a0200a43ea86ef0d720c3c27886730ce2069c0d48ee300c207fc3718f5b0b061b142e086ad001e019c53c8af114fb29bc5548a6c94f329f453d8dd514f12bc60c58e5e958310c407042598b820962539c501158200a43c387d51bfa29ca560ca6914be00d46fe4a678e5e1ddc5608a6914ce0ebc2158a8e95832b04562c42b156d2b062808ac1075e02a45784ac18a0200a43ea8a8d951a29cc0548b3e956b10dc7154aab883a10ac55b8aaf1ec62a92554c4371ec52a3e25f84bd20d529ce1d68a728fab10943ea4a8d951e2b1428f8a8c94e70ec41cc8a728fab0c9c3ea83f894e713bc53a851714e62b045548f13156529d65618a7515563c4c55a43f9897e13042df83f8951f145c28d8a8e95e312f41f1904b0645126e25f84c10b7e108424d8af107f1126e25f84bd0c86108424d506d95360d9c5325069897e130421285bf20d2) (q (ReplayFast.packedGroup 6 0xc7203ec07b06e6326a03dc3b71942014c20e83e300f60cdc03e8315075632741e08c9a862b011c18a8caa80f732ac02983bf00f6328c21a8ca480f70c5c029833100f6007c0228521083a0c5662180bf062a00ac0ed833f0d5e3cd4372407b80a6148420e83ab077e01ec64e80b9072e11846218cab067e1b943ab831d194501ee21a8407072e327a029c053002a395c28c8335161a1d7403d87379202329a03dc3b71941014e1db8ca10e6e241c0298b0d0eba0de41b98ca70056310c651807b1935014e3ae80db0afe01e43ef8333066a014c6514907920e0eac1df89a0937f0efc6524737920e0eac1df89a1194610a4655407b83b608dc39b8315017e011c45486e500f61a724d0cc9d11ee3292483cb0d0eba13c419983b711f23284480c50306ae0dcc64d8c4304123d0c30148f999420de465348f788d21062459c5e5206922a61048f808b3b145c2ce489b8d4e057404c471389ee13c42b340b58e82050c5a2871307961b7c05a807916d121262e38266908b147c10d4841888a2cc4220483f839e065241dc9cb116520d62b8839d0b3111ee1e9847a905b320c2178c88905718cc7e1482387aa37623facea705191fa61da83b317711f763ee83b1077a35923eecd31076e34623ebc575072d1f562ab855b09fd1dce7c881b489bb0ebc26e47718b9a09f23afccc713f11d6628685070a2235f23aac507191d1d4e65a8ccf084e2fda3a8cdd3076e0ebc5d9474f8e9e407c6a383ab178d1d3e6af8bd5073e35423a6c4f509de158a3a5cd151ac210946ac474589ea13bc2b046738be60a7a337c0a30111022e01581670115003600686ec8b5f0a9443c44dd863e1e7c1d883ad17b5135e6188d27084e35aa1fec8f7144e124451143e38082418a1e1c0a30f350df674c878686f700dc79e436187a6415a1a6c01d19b2333c2128429196a0c1c5fb4323817e10a418ec5bf07f9069e2f8845682af1a5c24f84d482a7055c0a941078a9e041a035c4bb1dc101860ac863905b9003e1e58abf001e01ac1a6831d0796069c03584d5093a3654030800f06f60d843ee832286f71f5c191c32307c219cc33e4361863a0f2c0d3806b09aa127403083d707a240ec50741a78796018481c83cb001e0184191831d0d32069a191c353078d069e2b085ae80c30c7400784c1034e018434c869714a2293c51783d70b120dec4224061863a01ac1e584d5093a3654260806110760f8c5104061863a0f2c03584d5093a01840078abf06460ccc3a283c2834f01ac0078abf0796069c1a6c3c50e8a1b8a0d3c31d00d6003c26083cb034e12743388fd306c2135c1e281af03ae0e447838b51078e0df44198a2d09fe0f741a68a0486fb13041be83d107ae396c509437d8982211c42187f50b12126456141a780d60c741e5800f098228840d38697147e29041eb858910760dee7008f071575069e26089ed034e068433484d51b2a386426e8479093e20ec48081d51482020445482f105663a1a18ec06b157e0f2c1bd831d06471b8c1e2431d86f60c8c03584c1097a0f2c18e837d06320d2c1a78a3d08820f141c980fd1d750df61e5832306f60df218ec37b06460f2c1be831d064601ac00784c1097a0f2c1a5834d147a1014337437b864601ac26084bd07960c5c3a5837b078e0d2c1a78a3d080e0cb400f839307890dee3a5832306ae018455f84c115720dd45328aaf06f62a821e1cab906ea0f0a3a5cabf001e01ac3a283cb07891d1620e8e57007e14b455b8469150610a4557415382a6007a380c52d156d1b8e54d842508562abc2348ab68d5b0b0409e46318d2a31c2191c06b001e0f2c318831d0646102c1e383530cdd18c619183cb078e0d4c18c806b001e0f840308ab907960f1c35684550cfa01ac1e2839102220d4c18c8dbb001e12f4371889b137e28242b08a191bde184c6a58a1b1e0e0a9431846e3801e044433e83cb0dc636c47d488368dc7003c25e87011bde184c2ce89d90dc6270c4508d81054a2a5a380c00f0ac11b8e8338a9a8d5b0f2c1e38353063201ac007845b0ce717d4337c3c5072213fa269c2ad16cd0966742830c80d7130433784bf00d60f2c12c8673149227dc26984d703ae093c41f44d3898212fc52484d314520f5c78f883e8ce7130425f89f71b2a20fc1278a488ce31a5c821466f84b20f2c81c46318b122a5a12cc06b04b21a6400783cb0b5e158429883c68b5f018455c425980d60f2c25f8d950b5e285c12c8a068b5f16bc42483cf106916be1e883dd146909661eb882c80d712f425f8259079601ac1e3449b82b239aa1f3cf8b1b4e0a2a1f1c3d7147d0f86318863509fd041e02d8106871700fc19c4107856a041a1bdc04707f23c741a2433b8a221f52191c4c1097a28ac50883cf1495096650a8a33079e294a0d5c6ef16c5041e33881a1035219a46d640b180263f32030cabf00c2041c0588a9b03562adc1d9849b155d06ae05886ad00c216bc0078abf097a0c8c5578aa5060e2a0c21483f90eb21d5c3a687af07c20f9c6ed83b7013a2a64538818f007601c404940b1957e0184083800f153602c41d983b7156e0cec53840b183562afc03081071536003c0588a7104b22adc19dc4351b05096655f8061020e2a6c01d85af001e12f412c87730e9a0f841ab8336816306ac5328abf00c2041c54d85af001e0dac33980b10646) (ReplayFast.packedGroup 6 0x1bc1e185771faa02dc0e781131c46168404c8eb309da00dc7be82848f571eac2bb8eed1e0f145c782c5330b3e3bc62b08eef9ab23442776c7ab14220f0c11387bb0ffa2c9c089809707e218bc47886970cc11eae2bb8f39142201bc76883c3044e044c12487ab012e3ef410d826d19ce0d5c769ce91110d3b4601d80949d7f00ec60e4ebb85e6278a082c50702093ab662c836915f13aae28b84629d4f3cb42b04ea39fb6025274fc22f190d3a6e130801e94233e8450840cb8196007a74cc09b0cb93a5e7d88d5e9407280c7764e9390061ffc153880e9d1f054c23949cb819e0472442cf09050120ee4e588851075067611480a7005a0674044c02d011105460a8801e9b5b0d9c1018dac904f049c10588269d13115474749c5854a0acc4e24af595ea3aca67ac3d919e93a1e08781b49d0b0754087813e9cdb073c7584e4d83a606d21c8c391079130e628e831898571a5c7364c278a223932606c4310d4e38145a84c05984e3034615842b1809303620f84211819309e6138c389d0301cc0da4a0d857e186a505ca0b1de22612505ca0d141539e605686b29c5b3fa45814259837a0b8c12c8e2c9ceb12bc222843f08361e146894e6f9ab21862735c03907d6307272dc04709e7080c279447d828a11f272cc5310ac5392627885629c6720ac27f4e2b80360892530c53314c138a6299856481c300cc0704e1b805a3a6a70cc513201d13a62ef84e91bf517766e080330bb929d653a85151cde3e4a47ec8fd048a2392705c4f909e216826f7c51d0b4128ee0088f50889717ac22549eb932627ac1228a3a9bb3157c30d4dd581ee1ab26e9c48d0e4d154e10c8d6e84233bec10885528f27144421583b90c861ad43c94db98be218626d9c10b027120fe02581b48ab315642aa84fe832735f40c942ff829a0bfc41f4daf811e06426d6c22b075e168a006c2290146009c006900c8f0b14743c24da796b6349c1b38d5e9b3700dc0364c9d8c5a197a3e2c68d193a0a9c2f387c480db01b47eb4d958d0616247514a35893a13640d88eac86330c6451a47d586321f521f0c31907c1054e18c81529b230c646dc4d7d86323a026b2c319207d356618c904881d30c640744d4d86323fd26a5c3191cf11ace18c86b284cb0c641324d19863238a2688c3191bdd026e18c809a821b0c64086410b8632042a08bc319022d007e18c801e89ff0c6427f4d05845208ac5dc47d18b823a6a343c6870fa128f63438a3c89bb0f2c26e48b38d1222ca028c3a500a133de316900094bb00d452e425f8576097a67ac6931fed1d5628a8754999f1a4c7194aad80de3aa20a5c0410295003e0078aac8c4b0bac31240ab839202aa663c437205928de2468a36841308248124ca18bda3f0264fc2a51d2d32763468d0482573c9c156812b0f01323e1d38b3698e3106c21f405780ae04b2621c62d0cc10b2e1458ed305952f460eb8b40979707442558192826f0c6409b412b82061b5c383812b1c360a2a5dfc3190cf640fc5754bb7831601c60388e5e93af138c4eb4b8b87be0f4c4034b67837e123c1ea808101552d46288832687eb17ac1fa4b3f8b7e109474d4af18d0a3962561c67b0cc12b066958bb7075234423e8ca3d0fa238d2269c6890a92134a555c68d0566408a1fac3f50895154e6cd8552952f07147054a958d2e3532548c5051e6e0c42546c2fb1d3d29f613d84408937126c2594205840a221a53cc0330062319253ac5151eed29ce0ed802d00d239d2537c1db0a1e15c476881e8899314542644901920232d2533cebf14ce34341d58bb294d32f445348d0d07522eca533c3a314cd29b61d28bd294d731d41d28b8694d30e841dd8bbe94cf0ef45df4a61842a07f252fc50d1e31297628a81e494b719ec33b861894a730946948c33084e35b223fc491037e1a1423f8e891cb102d617580b494a30bec1124a4f852e07f2523c1b303620652521cd671a4610946ba431b8222116218cc31906360f2212fc25f0ce528261208a08927b3dac142492d927a24b4122891694831954327867c947f401c25d49258b8a1062078c68f0a9203c223ec1bf08fa249251ec2e51ddd039e0eb80e68ae715cc33e45cb8a2a172a51ac57709fd21062ba884085330a647c74a2f84be0c0a2e7c6770b9d286e30d869a942f19542224a138d2a1872416c82d17c5284662b82291755282648e8913116e1d0c49144038806045434f45cb806a172c1934a079b6635da502cc4b110e32d241ed033107a3d846d749f99a0633da4fbc403088127b661884311af51f763ee8bdd0fba2f2c3ee83af176d270e4e189d99af210c461749c384f233524dfc4bb096e11a4220408980d2022211ac511046926860198324920f15d4662490199920ebc66b425d8b82097247cc8f907320e945e348f99a8e0ec45df48878a2a221a39bcc7b0b6e3212357c6952082197a005c33500160cca34fc5f108b50f0e2bb8aec86631a647c6431d821e165a070ce4901c10c5e34f8efa862b008c1e1407d89ee13c42b04053877a32641df805300fa2fc4818843b194901f61db8ca100a62fc41df8ca5060e14841bc8737161901ee21d903080a7014c1d580771939014e02983ab0afa3272029c07b00a626fc21a8ca280f72c341db8ca100f60d5c02980bf083a0edc1d5807d008e32ac64e88f9072e14ac23083471e3a))) (q (ReplayFast.packedGroup 6 0x37b40b08e1d05fa1a6c2918e7d13a527762778aec9383087c16984ff036a39f408e456d8db215b46c549b393ba227450e89b3138115b603789df03e600ec00f821b012a09dc4f180ad1e9a035417d818f15da10fc2b649e380761e6a4efc21b057a025415f81f105be23d450e889d138226cc79489dc9383270464f89de9367091449689b282bf277444e8a1d012a0b7c6728a5302be03544f180ad13e30bf474e49e194a627464e889b713e622444f7892d13e123d61f58384838320f43dd872103811b6610d82bf0db120965818c8506d2319236ccc4504360a840f888f513c220f40e082bd0f750706373881318c63b2c08188250e121b640e049e1812a086c13b88f302260bf438d8e1d0036025452780b31be2194423a8657015e075c1e582a1088a24944f04a1993a227924eec9dd048a28624f1ca1f048a278a4ddc01b0239204e409824713752be66328be3085a320a47acc4511e928462bb859e8dcf025416f8243048a1b9a47aca1111ea1ff2527c2d300e61c6a47ac095070a284410d827711ea07fc04a8df1070211141e0880914d220b41148f3f1765291e17e8e1c942323d410d8a11012a37c413b844519ca20b41148bd716ee10c45d94a1191ea27a61f580b293c3294c4e88a6913c9274604a82df127709147a2492d9fe63b32482c6510cae19f247ac09511e701bc38d82fd022523ae107810491cf042c7264893855a224a471c2f31131012e0258e88912b23ac17389d087ff0ffc072488d907609144464837906e2d6a446cf3b1119185e6ac861690b3058463e481f97a63f445d94819a0322e7a379c85919591bc640c82e9105114de5ad883719ad08be1178ba889371ae433d8a12847f207c121824713d108be05380a31641025604a849b047d08b629b8a4e812b1bcc04a822d0de21bcc04a8bab045b08bc1168bd4812b02543f6c1ed08c5167e777859e8f771eec12287ec906f049c61847bb8fce091c44a47219076091c3f246f3812a126c2ebc039183908f611e892c8937126c04a85d704762eac378c23119f9175e01c85d700721a4e6118de689370254117849b0d2608b411d8bd48d731a5432f46938072175e05685d7042607cc0378099003e01b46be81b5019e09fa2ebc0391b9a13b4277806f0132089411380491d6112b66708cdb085e2fea24dc0b31846126a132c21f04c9126e04a82998072379a132c1ed1c6508ee28f8462844f07f46be810d0369072644782451145025604a8be4824b040c0e48ffd1d95025614c8ce914221a4c1e582990f7615fc03c8227022601bc31d8095013a01b41328bdf15f2314462c8ead047600cc1078de518ba1bcc378821b08622d4439a872105421ccc397872b0d721e346c980630bae3c9c0928ff107da277204ac11307e2025404b81d1095a00dc5238eb107850996508806f0d26044c1e582990f76089c2bb80ad00da16841e184ed0c5e099441b8afd078205841f6849b0caa0a0c16b81b51eca1114529902b18ea31941d08c82893718bc33e8661089e110424d48378532379447981f10436091415089b311c60afc66f828313c2223412b828b1d9a040c0dc870913ba1b6434b8e691f361982349c693053233a20fdc1fb003d20be580882f15f60dac634482f86ca0d9c58247378e6e3aec471473785de0bb447a4693853228443dd857f00f2089c39b8af918aa316459380a9041e16dc417893b1bda02dc10d8a1913be06dc150823b0d2637fc1864737853228443dd822702261cdc04b84db0ffa20dc5804737942201bc3cd808f05321eec1138f470e6e23ca413c18702fe06d23cdc0951846026218cc8e705de0bb448242999422089c18c809d053200ec6228c6b15f2316c0378099039e02dc03685a706e6209c62c8c53004a1e6a635c2271d3d31162bb8dee8533311414c406d815a01b2622c2271d3e0c641f589f484cb023c0a68fbd1d6209946c281170216272a4fac57719d9239e4fa82f311cd0c665088ebf06322f961138e9f18ad209e1138be5045e2f7a18cca11104e382c124806f03ea025401b83190a2e382c0898f53012e0e041e08d130696106c73a8b0794a6202240ac06f102a397a413ca111d7e284404b8e91044e209c1178c7f160e31ac03780a9102a2f9440f8399075a31e4645857d19262cc42528c81084e202240fc839048a207a413ca11012e3a441138c5518b6209c1d78c50904f089c57c8a111d22316c40a8bdf18aa02a41ab8c510a1a209c6228385042e08fa748ca110aee01bc7688ced9f2a1682479c8f305da277a674c5170aee3c1214cc22718ad01b601b8e7900da3612113c22b044e0a6467e481580de02440c080490d651eae08e81b48dcf327c40a42998aee3bb47838eed14221eec1e187ab0aee089c3738113015a1684276829903e639e4673822719d22c8c1b48cfa99d3089c7694ce5941e09144ed46e79dda28443dd806f07861eac2bb82271e2a07fc089863b1faa02dc10d8b271c46073c2d0809904da140401086a10dd61e34748888719ca33a467686e709ca177a78ac7bb164e3792778c5331de13bb62bb8f3906ae1eac2bb822714223bb40f98f150b4239e428e8ce71da707fc7694f1583ea382c61c83849ddb28441e187ab0aee3bb408980ad0b4213b414ccf150366165c14c8e229e2b01bc75881b501320b5c01b82829ddb) (q (ReplayFast.packedGroup 6 0x26ea14ecbd30c0e2f5a14dc09900760e12137c83f06a9091e5e68380847b15b4093823116b508a60f7838283f3194c4d941ef815a06d20afc4f71c4104de4958dcf1271046e09b82490236398409b82490236074c04a806f03de026401b8da102bd07be0be808f11cd057e09b8d8d00de026401d8c7d0702379208dc1370492046c5f3806f026e092408d808f039e02540be81b5021a165c27a8a508237046c09b809502be0dfc6c68a470791057e09b815f023607bc04a829b03ee07e411e822905fa09bc13a8e1d1b863aba11ec15f03de362a0afc13702363acc0378099007200ec0af8095155a08f40f782fd1c3a08a46f28c7d02c217f433e8659189a08ac5ad8d2706d235da114c13704920fac08d89f10129057e0378137012a07f427a853e8237046c04a830305aa04dc12481ef016602bc7f181d702be097c34d867d0bfa0fac6f281610452362c6b7835a82bf04dc08d81ef1b1a02546c5827b04ea35bc1c08de5048e3e5c0af8229024e405214dc24901660b141558ec71ade057c1f58de48237025418182d505a6087409b824901323acc01c803b006e11d414d80ad036a046c15d8f6a8237046c09b8249053a19f434d83ef10b2379214dc13704923f8414d8ded04be1a6c33e85fd070a058223ac1371b1a31f47278de486ff17cc15d8a12845308a41188c7d1ade2db46398ac886bf1a54829431d85760a5434d81d703690a6e1af837f1bc907be04a8a4f026e044c124846303de13b418e41ef812a0bf438d801303de006c00b8e1d149e194432d84750602195c2bb867d1c4e07f414d822d0bfa17ec2fb82810a3a106c21e80b0863b0c7472649e19c4e07f24e8c2970cf927162168c04937330142188d2e936b39f42fc84fe91fb06945b3489385a21b6240ec43117ad20664dc889313f51b9e2e2844280c7028c031456d9c2e2b6211fc3e11f95057e40c8231103904de04a815f0ada09d40f881eb04f61b9c09b813d012a0c046d18275047d213e2e2872181aa388211fc61b0e4212b209bc0950ada09d40f5827b047e39840378136847f02542b6815f05fa38740f681eb047e213c47e833703da07d404d827b0792058422784451367196433e48fd83da07ac19b8a7c909f02542b6815f0602213c4f444ad973608c466b41c1938a070211fc15f0ada07b404a827503ea026c0f981f105be08fc32c867d095a052c47e85c509fe08846a580d503ae186c2ff844f18fa26ca47ec56d02be07b404a81f5013608fc0f9830105fa07ac27d884f015e075c25944ad82be15b40f6809504ea07d404d823f0cb219f40f982fd060207c40f584ad0b8a395c30d8381089e17fa446cfed183520be5b78b7b07462dca256ce7303d613ec259423f82be15b40f6809504ea07d404d82fd1c3a0c040f8827b0dce0b7c32e86950d2e20bc0a5884f01661ea41e588fd039212b411f89c513c9213e0f58de6905f057c2b681ed012a07d404d86e70cba1a5c34a82fd1c3a0c040f881eb1cae025413a827b05be0e141e58e6b0f5227ac47e81c9047e274444089e4847f20bc06e8fbf1075070615689b482bf02542b6827503ea07cc0af884f047e07c413d813d0381213e0f6826f04f6213c60a80af1fc62f9c0eb8303043e087427f8d4b01b2102420884b4909f07ac409c06f07c9057e04a856d04ea09ec09e80950ada09d40f8823f02be07060e087fc82bf02542b6827503e607d40f6826f04f6057c60a80af1fc62f9c0eb8303043e087427f8d4b01b2286c2e2415f812a15b413a81f303ea08fc0f881ed03d609ec0378d4b026e057c04a82750c35091e63e889c84870b4c121415f812a09ec7d6809504de09ec0a58f29012a2ab434d867d02be31f40b0804b1cfa113c27f80d9043e090e0be830282bf22340af423f812a15b413a861b012a15b440989e1048609d40f886e7048e3ee4390823e848f02542b6881313c220f4121827503e209ec37388090ba604f43908f488487091c1218245109d278613a81f303ea186c4f044ad895a286211fc23f0b1e335a256c4ad04622e8c5b5842f173927860f6826f04f639cc60a8fe317ce1a6c181821f043a13fc6a585c501b120be41789e1085a10bc65d49e1996e10c466e482f97fa2fd42158bf8902702542b681f300de352c0f5827b183a01bc47a879b01321d7405680d5031e10fa3d5c431085e348a0e0c61b03811b9e11d856c8bf717ec2fb84fe8db3089427c82668c9315e433e456d8db2362c2b686d90c92025c3738ebf0ffa02540c78d7f07e220ba373c56d043607c40f986490586278475f8095012e05f41c08f5306961eaa324c21b0ada01bc41e81f1012a09dc15e87bb0dce204c04b818f06023b441238ecb0e0a1e3c04a82df047e163c32489ed888a2022123c829048e28024f0c56d1a720252417c82f13bf08ac6d3456b8ad61df23fdccf11e4915b636c856d06ae07cc04a87fb1b1600ec037801f1382073c0c4818f066a035421f49c18076379a3fdc56d04361b643fd82bf13811fee5b68ac906d234143fd8c8c938315b41ab86d918fa025410d81f503e207cc4ef83ed02c201bc0568e791b220a8436c82bd0a4627024efc0b3155a277a4e0c3cb012a2ab44f6867d1e9a27045768e1d09f20f242ff844f088227824f6c0950d36196422289d115f208ac4f1c9ed1a4d277e1ab835f078a) (ReplayFast.packedGroup 6 0xaa42bb85548bb71464701436b8be20d521b2cfe706d62d641b28b3486d70dac1b38d248b3b0bbc170888a855315a4154859c8b17162c45144e18bc213842ed40ef81fa03ba450c3eb0789162e2c588a68b2f36342cb80648403080458147e992422454333856919a91e7e29885648b2724fc4a2415185ba08740a844dd91f622821d4c79f09ba1fa469683b717690e6e1cd859313720ea22cfcbbf0cf9155628b85550b3d0c6618c899d12e60bc4463416d82da2ed40b58b6e82db05b40b38c0893730eec5de493385f60a0a469c0331c95034e00f80cf819e034a44ac8d3112a404a446ca410225108e4dc8c05085e108a2a7c54f1265152e48a89870a962612417c82f111a0eac1de8c0291ef2cc427c88f68c9319241cb440d881a1a7a1d4cbb10752342a4f0d05313c118ce3198440948b2f1c6a383a91ab527fe2558ffa8a9f153c52289fe926729144994a0f812a394a2ceca0f0b39227644e896e941f1a5473749e980c2030a440ce1d07910a8e1518880855313d4277856485470a8c4a482a910d5276e2bd8ea913d208924ecc9d91a4924de50789370496276a535c9911716263a52bcc1f178e059c6794a5189ee392220fc41f1ad9293e28b856509ea3ce2523cd15202231ea522c54d0a9224d251cc4450882127420d4a2f905a40444e24a1f812a311c4c847c39322245c2a58992876b10741da46819a9e29b469243a19d0629aa1cfc39f0742319c1d48b8087430e841d28b88873f2e0c63083bb18ed06761cf819c839b1a043e140e9839a03a21cdc3cb073528760198c0c890312046ca4a1b8862350a50cc0951b89094604a825084ab025412a4253812a094a303c6890c0d2806234843509de0e5c00d84f108310df6014837c93df0c4c53947c3855a1f0a078c3d901e10bae1758c0a873332d46628399199127ae4f584931219240e3e989eb1205279e66488e797360e7c662475191ce25ea158c7511a4e2f541d88d5e84830ac412049c59a4634a42178c068bef27f44f3849313dd164e1cd8d4917920e9468b439b873617da25bcf570b25108e21189c51a4111b625d84b708da11024fdcb2d07c6086a493cc4b0b9632d2069c0d303691fbe60a8e228aa306f43f785510bca249a4f5c4950932291247dca3911f63f24511420999f6315c591820919dd27a616c828293bf35c46418d3d11522d5a3ddc48d0f7526e669789b91a3e30123e9c4c31d6a1f4a4eac0d512491f4e1fe8489091623fa3ddc6850fa63ed22fbc7bb1a1e17da4e7c2df193d26d64da867c8e871d0c43b48d991b221aa3a1c86b10fa1d0c428466b8cd625da4ddc28105fa099a4d9c08d011e007a4d8c487132d2296452886a92db235c42d48939126266a101cb170406312a495c995055f0bc46e742a3855e0a8c43348ef85d62572473c8cd05e226c2470c2e312d9236643e82e510d119ae33589aa91ab03b407c801e914b21f41788850913b262417888c2912721ec06e88cc81d703d4075801e911f00ec76142b1856225ec157887a85630ac415a886a9103244c42f82a5121d216e4b78dcf13052166579826e90330c4c5374487890e3e223ddcd171a1e2ed23cdcd7d0ee5105e17082ed11b10ed620b8a5287370ed41cd83ad175d177633280d508810436086810b058914fe29f85dd11aa0ba4477478b8af619f2345cb9710b519ce5d283ab19c5196664e84ba8c6f2d6c6bb8c87041235022fdc0f72061177617082ef11c114fe17682f305ce2752118c5211b6108ae2f8811c838322940e08881111d07060e08f20812b196404a41c982063c347654095812a0724124411b82c20fc41e3409584560af408d822b012a17ec6c5411b8456072408d809500de1e2c10b813c845708ac0e487bb1b16025413a8230845702540e4806f0f16046c10a8217039208ac3dd431d88621772121c44f0cf9072608d8eab039107f628b8e02839307f405983eb03fa072408d85331eb21592113c073044907f611381d303fa046c0e4809505821d345768c0105a606d2113c095023607240fe822704860c745568de8863b1d34037853e84873acc0fe811b0392025412182bb2099090e1628297155a090c18e867c8c67401425b45598c6e18cc2ac41fd8392046c04a81fd044f073c046817d011e089a32cc5771e72046a0fec1c90ce602b4759811b1ba20254556806f0d6614cc0fe865906be15b2339ceb31fc2046c0e48dd1012a2ab40378099006e14cc0fe865906be28bc3394659823602543a68f6b0449089e2998d85044d181e345868114ad17f62888515139e32420e4c1c9057a072480d81c9057a07240e985fd03e61aca2fec13d039117ee13d813c8393046c75581c88a6f2b648018bba848b366c0f7423d8a2e3a9a0e4c1c9023608546c541c9823607242af8b2d012a08f4056806f00da085410b81f103e609140b08d911e9a224c140423d823607242af8b2d042a08f444e82bf184608ac256c0371bcd072679481c8848b08ac2fd889c839307241f581c900da046c10b8215012a1d147b58aec839307c408d8217042a01bc3cd8037007608ac0e489011076091440c83d31d2d08ae716822b0a6d08c611884ac8bf73a9411581768adb3dac18140ef81de007a11ec9df1e8d08c613d856d047a08c461845f787322f0223ac08d1b210e0e2ba8a6886b73f6c04c42ab802e))))) (q (q (q (ReplayFast.packedGroup 6 0x26aa418ca6f10e1208e4c9894d1d9a263a3ebcecd10151d2e48989231ba62472354c4450c67196c08e462592e6373c4cb41c7838e21522fbc0471fd5126647e8822884f126431242059ae2359c6918c2d1906109c10244dd8c6612ea09ac135006e04cc079809287fb0ff43e985f713d61372303ccff19f210a45ff45ef95ea28ea2cec6971ff112962618606881b12942ce4115822a1032270cef71df1136e01485ee82a3098c0a8441b86ee11721a7c78d09c10b864be8d1b135d0ad614180431d3507f61a783c680af0ad402b419585c2236a0a7c7e30ffe07244074149832a05240a7841a823b047412482bd1f7204f436a89f50476136c3cc81fc89b70af410d411d849208ec08986a914da29ac26d811d0ce202c43eb83c48d53311435481ff023a0d5c49f46a989b6025c0ff811d14d6382c1ab86a9012a0f543a58d15148e2aa447c44db83fe0474535811306ae136c07d86d5106224fe04a83d5127e26ea418ca6b01f61b5407c811d0226136c0ff8e0b06ae331c04a874b87aa1d2c4dd42f385e625823f8c971118a25844c9886f1556262a335c9711dfe2642241c8c11196093c3f8434b8906232208ec2491d560fa408e81d99bde15d4486411d83e204740ec809714d63cbc705811307020f041a5834f0bfe1dcc520807301de3894418411d94d6382c0f8838101da03ec1e0834b069e388408e866b120620c2030c9d700c22202535c249188a29cc1098a6a9587085c1c24a6b850629cc15b84630a2e0e047978e0b02260d2c1da85ff08ee285c404447788ee19f21eac3d514d52ab640589a7049e25da53ec5cd160d29ce11d828494df265c4a78ecd133529b634b849f18850f565368b8b07aa2032536c80b07ae269a534c95910f63ebc4d4420d9c0608324fec0a313f9090e21b824294b72ddc5eb8429179d0e5e48683f081b3006c06c8407072d24361b983c88eab24343aa8c6d0a0a31a24ddc9bb18f529665868a4399320d7464d4a25887a106c7f2844493fb2d742128b528f3703e43cd49f38826294a121c5c5048527966168e0d1ae9275e06183c8939700a40198ae0938f0aec6c64831883e20c23e8cb490fa1181e30386850d1e29624ddc5cb1a2926e65a4851303d23bd470c49b7819e21224cec6791585251603a81b49207060c0bd81b488d714bc5204243956a11ac1218902906329a4418493f9ab635842158d14921b1d5428985091a650e7e1cf8b491eb607a42848ac092071714712441f883e290a210cd790856349220fc41f0856108220fc41f1a5123a66958bd9074a35521fec90307f9160e0088582906328944f2824f1061239633b84d891c72e1c63283a518e910862108d1c91bb173414148a7874a0ef46ab466b812e03e40c08ea28b2b229c2ca44778af60b647158848882f0f8423b42f3882e237447242ef8cd60bbc4fe82f311d10bbe17782ed1219163e2c785de8277075409d422f8136197a053c22f014e02a4566485d91c6217442a48e385da238a44ecdc917351cde39b889c9237271c15289f285670ab415989b691d707fc07345ef86d223aa1b5c5ef06d5240642882a5117d23d647a87e291f723ec43b485d85de2172258c061096123ee4bb82a512a923d67a0880291db3c0443648d195de10c45ae481d903a2dda463cb3501462eca095c1c502551e2e3c58aec80ff01fc429c85311a2215415688ec914f378419248a39006203c15987e28a8f151c45183bb077a336a451cba107722e7240dc8c10102200a378c6f105de206a44cc27f019e352a444c9cb1f1d20a673f8870903720a4170881a8b3b101c6c74105864a275c08242e98b3a226417488888fd326ec14245e18952198a049cfdb0125151e65c8cb7077e2e4a1c5ccff19ce109467c425f84fa3cac142424187c632d2101c5190715067e28e819a81cf039c30d809501ce080c6b7820d0a8e067c48989210482381c09e81d51d0e243c153801d0335090607382031ade083404a854704821fa2101c0e70bc2097c0cf82030d323e341244203812a0904101454d8a9a26b22f0c0e7033e17841c247c38aca14bc76e40e7833e151c12483ed033e15a407382488f7730f448f461f8756330a2a3c19f0a8e17861f782488a8f067c6f68248889b274c73d8e1c8553146472b42a39b521a5c089419f833e097e124813d1cc2187c01b810b80de042a048c03700de042c04841fd86ee0f220cfc1fd0c3607f404a8241003a33540cf8d6f1b9a1f0c2318fba833f02540fe82412052248458b87e904be247448f8913049e335462588a9197e23d41b9819f1991097e04a891f10be24740fe87f9206e1e043b482a31ade097a151c095123a247c3fc83df19922c5c0fe8cd50a8e312c0f186e51b3a0a8c1b98603197d0a8e04a891d123e1fe481b87810ed2217c0fe825f87020cf4226834b1235080e58b8cd5196a0da42a541fd84060aa40fe82038406097c28d8e2884bf080c2b4853b012a080448e885f123e228c48985330aca296c00e82a306160d7c49189170b1230ec33687ba8407080c1f582488407080c105c375078d080e04a82031ba202cc453420386ae02542f0820304923f84151825f1d39080e04a835704821782100c2030402082c10148a785622bfc40348a3922a24741ec891e91170ef459a45e1989632d448090108aab384c7ff42a98a2e) (q (ReplayFast.packedGroup 6 0x7a4375871705ee05940a789fd118d099e70486970cc2136431781af05ae099c69b43a18e96245a1cfc5930f75064615f81908697063430a903c85df19e42e742d78a9a0f92128c03f0799064610b83ef01660fbc5f38190832f26642a4899a832302540cb819104da0fbc08582510162044c60a812f0e35099e179889511be15243c54251832e0f2c0c883ef1eda044c31d8f2f1c16107413c826d056e036c0ff82a1021630e460a812f0fae3874128847904ce0d5c47183a11a5226e464c4267856e0a8408582d70aa229a420b868084a33054085809d1b7a1e2c1cf82b50dd20d2c37a825304a216d412c894712d6259c4968868832f064413b83ef182a3f8c13381cf1206065a133c3eb03220fbc13b8095182a0f2c13682b701b60a8408583fd20620bbc331812f08f21fc47b682d712da099c53444178a922252177c0951eda042c17782d687fb305408580af03ae1f5c16b854d05de198c097843b11be099e7648894840b0814133897e87df06441f780370d250fbe0368190879b146419b4191842e0642104c8c307b2232a0c8c01b1846006c059820900363a341e682bf056e3114561836503210f3600d83cd070a2c641e243cd841201cc13482b70426006c74682bf021602547988551134e26b443c8957040a04aa15ac0950216232c46688bf10a224b44644267930a0f4c4c142098426006c15f807304d2044c6f680b31faa308c34d81f504cd0816104820484cf0f1458c8523089908261e683cf134d08164c783d9132101ce039821303e607d400d8c2301660a0c7a682b5007627c46f68c2302260c0c291821f09b901ce1098283003602cc4798072832302542a84073842607cc0fa801b184602cc14182bf1e9a0ad401d852313e237b461182a102160c0c34d821f09fe171437383fd06ca081200fc4351cad006e1f5801f1c16084c20b819105060adc0f980730086346400d82610e3501ce10983ed003e3cbc0c88283056e02b403981ef0412223402583ee841306441098267003e0f0c03789db082e0a0c15f82b707da0f2c3308a1704123b847b283ee8413042c46e8208882f311400f42678226007a0c8c01f0226195c0c88c150aee37bc0f88df107da0f2c08582bf05fa38741128dbd003611144928209812a108a0c8c8f3003d013608588b50216162a00fc213032202b415b82bf0412099c14180cf003e148c1f5804d015a033c4d9853907da05841e0807303de1144025841708821f4c23b401f80760dcc00f833684cf0fac16f83ed07960a8416b401f89e2099c0f9821d003d0ad64d98de68413064410982b5050608241f7c0ad019e025415f82b703e601bc00f803b070231f42a8420987de02b414180cf013a07cc03789b3003e00ec63e85fd0411108e2218422856b0f2c10982b5056e0afc15082df05ae07fc25942b5857e0adc0c8810b012a0b7c1f783e503e601bc15a43e5930e252c4b78c9f10d90ad61f780ad056a035400f803b18f90ad663e8e7100760f9421f41919eda06420e9ce5112f1064610984ad0506095c15f82b7012a30540c88fe307960a8408586e107d60b5c1778663056a0cf40b083c10fae299c18f855103a610d47b3845a83a711e408581d30cfe1d0c4498a688e87042c76284cd0f021cfc383836d051215244ab45518216252c4c3898310da24b44c242b583e6198c04a809d0aa222041e489d7043a0ad4251846900162f3c6b48b53062a34ea177c7430ea20bbc76688bf1b0e252232cc3c114cd12b61e582a105be0adc15f80af03ae0fac16bc10b012a0b5c25644b386ae027404a84b309590b5e16b8dcf12f625244358c6312dd12ce31b8caf1c7a16c47f580471a7d05260a4843e8697123c1a544b191de25f2256c10b10f2269c4d68db512f1074e32c84b282173984085808d011e074c0798db2821f3ef4258410b9c8e043c08584ad027917f646b8737090f18bc1adc6970cbd043e80d810b821e074c0858133007e0d6c0574139890e26c2085c10f03a604e4730803b0215043e45e9045021d04de5798354821f0fb473081d3021e04cc2fe410f857a22f473088e905420f2c0e98ee50272043c35681610c9a04dc63e88ba91d3074c13c803900de36ca45ec2bd117a0ae47308eb3209922f615e8381057236323e9c7d30d3520b65a3882c8f1723a45e18ac08bfb00dc1ad42db8cfa0b6c3c541418bfa050245cc04d003d1f4e25986628eb316345ed46d993621f4c243898e85af25544bb89a90f8a260c4d38549135101ce03980cf05ae1b6235bc16113ad1ad63ac86b51a66142c69846b58a06141469a466786ca3be41ac454d91ae388c39b454b91fa152c333854c8ce719cc61046358a221ad22a8cd7716b6321c4548d408697268c1a5898e88e33b8470e82250c6a11c22a7c51d0b423cbc828857500223aba09bc1370aa222e46e7892f126a153c35b45519272250c45e8931128215242a848fd9242199c48a44dd89ba13fa1d7c3af15bd23e65b283b916c1236e58883b9161d215659d8c8f165d20c61dc83a3183120b659d8b2f07562b3a411c8090cfa113c20f4423884620c2354c82304920afc08e827702260c04354811d0cb60d5c04a8809090628bc4e2882d092a2792354c24902260afc08e82770d51208e12482bf04ea04723ebc82310dd124e3ff880f0fae1f8a243c4870926) (ReplayFast.packedGroup 6 0xd1422385071c4100c60648d4f0b1e10a41c385bf017e00c40ed83130ef6206437285250eae1a741fd8045088e0d0469f837306a9139e6a783a71ae103266a783a7019235c2233c0bd0b82119a064cd4f074603246924347895e129c2e640c99a9e0e746ae8b59019210ec3ae8c848193353c61780c90a423212064c3ab17a632146d883731a7e00ec00f8db106ae395c20e8d69008e009418980bf1af203246ce875706460e1c34e84e7068d032605f80250d921ebc0718ddb024e33ec13a8cd4818f03240638f4e8b1f142c2df842906461d843ab86ef0f5e163c3bd404d809a042c75c42c38abe0b0a048c10b0121147e34b851e838b12240e2450391320a1227bc0f30f3504162818104841b07fc1064475839e11d2270c83f09c1072615681c8830313dc0c042c38586186a2bbc85d114911f642f810b0ff10516248868f028a188c23e85b30c95147e3168816838b07145784421837206ec0de87e6878716442bb8f3908c6147c089810b1faa02cc7f0859306fe0f0c2f7862f08421a544f045af812a19aa29cc539078d167e20e8a531e2611a427c84190a0f212c06a44ed8a3613b21bec3690a0e0df200dce950036044a1becc3f00120df21afc3a306bd165e1bc84dc895b37a4073446b8a2e158423586b0847f206c04082e3100106062fa823e82f305e40c08d850d65114e378881085d30ba446c444f8316198a1afc02909590cb60b5842d065300cc0728e05065109160a5821a84533aac231851d00420e1200dc01b1d5608a413d827706fd08a600d824506023d341af8e0b065a3b5c3c28dbd1d562414638843f089e114c11445938322086a122c01b20163aac2c9401b9d56165c2cf824504f2006c72a42458b3e3cbc2cb835f1d5616bc0c8810b0b36091466845af8c2a1dba2cfceab188a0e122cbceab02a20dfa2cac5110bbd0d7e755835f0b2708ec1bf435f8c9e195471381910b260d7c71c851d1421164e520810b052e0b122c8c02108c5162e0dc81bd10d515ce03b80d28aa31a2c666861f17310aae1558e808a9f100424e8ee08a9b08bc24d434f9b820d3c397454b8862309a289c3bd1fb913b610a8e2889bb085c1da44db8d7e37d2259c37907c512b61b485b10a06025426d84e30b29120e04a85b7130911de69483691af111564818662845f1a542ab855b045d10866f582c487ff3e644f943b58a3238a21bdc5c9106230241d38c0285ff2fb41d18be884c3130425f8a28829f1974030862b0c521f52063c0c703dd0186708865c80430184010814e845b097c13e82611a31053e28b851f06fd043620e8e21083d018628b851f06fe044c0c883eb05fe042c28e851709da043414b822d058a165c6c6801700c231f41e4826d076a210449b410d87d60bfc085810d0a3a147c28b8aeb14820b1414880610782380404a814f033d0bfe28f851707960b7c6f886510cae36dc15082ff057e193404a901685ff042c0c889d10589053e2a58d711a4a321432684210992123c48e410d87fe11540a7851f0a2e044c047808d06fe0bfc6cd837b133a2bac0c8810d03dd0bfe0a7811308aa0bfc1e14455829e147c28b84ed07fe05fc0f7837f0322166a1ffcbe7029f14741ff86a9029d0ffe08985170c3638241f8830102390dfe10d80e6850f198c754903c8457030c1e241518a3e395401c8113078615dc31782fd03e607d40a884fe8413414c115419f833e21440858482833f0824143837f0966047c0f8819e850f0a1c461837f0abe28321bfc37f11950a1e465828706ff0dfc45b4287850e047c46081f112010a1e25988c900e6233c34288cb07b23c943c487250f021c1c0e288c1095a0dbc46682df057e07c445f8103050e189c54b437f8496230215ac5c1017a0ffa039c07309050826259845480e712cc46482b51186082425988c911961a3c79287810e0e230412588b7095a233434a84b31192232c34781f103ea22fc26e81030bc62a5c23b8d1101b6156c0398a12856b12cc46584551182092c45b837f03e20ad21bfc8cb1182092c45b811f0abe144c1bf89008a2712cc46481c511961a3c26688c1049622dc34a87810e0e07c445f81030bc6167a26ec11f12022302259cf29090512b6465854911961a24460824b116e07c43d688be88ab232446283d31195113616f895e8887144c28a8cba884725e408585af12ad105e65a84c918950eee1dd8eb687fb32d462588eb1e7d0fbe28586fb0dfa1be46ef84eb0f5e164429e85d887770eec7d98d2687770eec1dc8bd487bf12742008a3509b219ec7d143a18ba6182c7d2435380420d943fe42d7930a20141ef89828043008416b83790d510b5e0108a4f00420afc11e4267974e0e82113c35308b907a615e8248833f214446488bf1d9a2332010c02102cb3114354402187e200840b281130d2e37bc71885750ae612a421f854f089e0f220b2c1130d2e00847cf81650492044c17e8df1056e0afc0f481130ca23cbc7058905033e17fa0f4c3c11101067e41183c882cb08ec0898a6d00423e7c53e82828043008404b80fb1d2a1aa404b814f9f3a0fc2010c249057e008413b811d07e1008612482bf057a09dc1368279056e0a840898095023a29b435b80610186382c704863b0aee067c06d8267148213442548ab508aa19940da80ff044e008416387fd0eaa34dc40f88251012))) (q (ReplayFast.packedGroup 6 0x1d5c3978c131b820b1c029882d0186081c230832316a903260ae816705322b7a000c23b16b609d45918357003e08ec001827504f203245ae85c10a1619140b5810500022b3c015842f166e061e103882d00d22cba000c6450a1617041ab875d204e10743318b250332177c01582b511fe1ebc56d80010766367456a837906e62b741888ad0820b04140b6c15d053105ae0198431004504165ae80c906ae007c0018a1d096e038401c84e700de0a647618187048d0386322850b003e08ec001827504d62cdc21784e7068221540b640c9803e000c5ae8b5316fa376c56c87af01771be4214806f182613bc351402b8056059c15a405393ba10a200fc26b161a09ac029801f0432146c1ab83e30f3e290a029c01f0aa6014c1358c9880a709ac13a8c97000609ac6558431004a014c28583270e5202ec3968ddf0e5e1e346ce801f0432191401184e501920d240708dd1171d03861de81da8193000c1358cab00a619147218601003e146c10c8e58817709ac001801f043202ec08281671ba22e4205dc003004a014c00f853b04d632ac13a82a1192e142c21888d30176038419387330da636fc38c86451c86008c2f28ed50b7a1d9c3b2870f0f7a183434682cf05e9014e135823b1951007e135823b19520324290804100a6007c1358105194614841358cab046a000a064c26b194e09ac586826b19320da41358cab000610c4012850b064e1cac6c981050c8a032427280c080a709ac13a8053192d04161358275192d014e1358003047632ac653816b020a1484135823b1952014c0fe410584ba3264282836919520414652425d91b62c220b5c26b194a09ac65582750476198c0018279085e191c0b58a2711fe066425b8444820b0ee4082423596fa07f62148b90820b10c44d0872f0f1a1cb46ef80950209050e50e82350df2304c0a1825b059a179c18487110e1e1efc33a8f8b0a4e16ac2b785a883f73d54609408b8df2304a034c2390ae201a46fd87a5011502a6054880c813310c404c416982d205ac0b38bda82d32eb40b48d0083b708e40824153885e054c32182b5192a2e3411c819e82db286c15a85c1004a177c59d8b2f16721ecc2b88ddf1431054e015802500662b3a0a3c50b0a2233aa097c9c50f5610b46ba41058c8a142c27440998a2202f42e08f5e804718d45a840058a0a0012001c279000608ec61840058c8e10ac064400384f230cc285809503b619140018023000a0c7c04c83bd005e1e4c06c810509be1e8c3d087310f1a0c942ec83570c02051c10c851b0ace1c4c097414784f230cc0028099077a076c3228095020a137c3d187310046036418f89d90e8e2bba082c2790afe3efc13c8c33000a076c3228023013203640178793077a0c7c001850b0432146c08283250e5e1e342ec860114a2158c097c52f0a6210746198c25185a11a41ff410586ae15942988c1081b3142c2ef8e410f4d00160118003000a09e461981db0c8a04145b780d907820f8c3ae8b71158e0d5c1bc841d008e2a445bc40d9820a09e400280d916dd041613c8aef04f20414603800301b20f041f1837904f230cc285802303b619143ae841d0bbe1ebc3ab85210082000c03b80c308c2170c0978405080e07ec4e9412f981e0c5461440d9800615f43ae83e3008209ac13c8077018614e40fe83c702a6084c45c859b01b104160118003000a09e461981db012a09ac0298be9020a2fbc05280b3100d041632283c107c61d745f5835706f210740238a9117e5008e13c8c3304d6008a001c279186609ac00180238b822fc2001c2790afe0014011882f1866076c32280950a16000c2ef87b70f661cc46ef85990ae22dcc3d38c02800709e413a8c330afe076c3228005004620bc001847908560664331816d11fd000e13c8c1704f215fc0028023105e30cc0ed8645012a142c2b885990f461afc0018b6f00d2001c574400384f230cc28581db0c8a15fc0028023105e02542b885990f421e342ec86010f3a367c1c4826b0542026401787c706ae04145f880031385041610c851b10fd026613c800516ed008e00282791866076c3228095073a170401185711866142c04c875d083a177c1c387b31bbe16641d58b750b6212cc5e940998a162ddc41a87a30d7e3c44577402384f2305a003c0230cdd001625b84e707f600e413c8c3303b6191404a850b04d6001401882ff03ba170403785d7085202640c884ef02ba2bb41638fbd05ee248c3ed89af0e2a16042a0400586f609e461981db0c8a025401c826b08523b0c4ca84ef025e2bb2001c30f0b820774322850b0ae221941f786ab0f3a1e8429385291b3e1e342ef85d9084a18142a2853d0a8604140018005000e0e3c12e830905921db40a344fd86ce1e1a273c2191ba10dee13a83fb04f2076c04a837b096f1484214c5d7032237321bdc57f0cc630cc322837b13290fee13a826b06810e7613c826b17e10e1e28584b70bbd0d062be89e915d90c4e36285250ac9076e13c827517fd03262ef8e410f29031e0d1877f0db63a2a05fc19b0509011650084351cae004c00a88f68063353c1d58bd31a9e0e8c6928d4f073a3574273803b019235e40188c2f087601ec0c5835706e6031c5ac8d3f01fe011c08f810b1dc604d466a40318192139c04a8d790ef61b946ce80311ad210d473884fd06ae0dcc5ac8d3f008e) (q (ReplayFast.packedGroup 6 0xd6c4cd892d132d050e04a819e820b258c176819481cb1ea401540e3832215a2070c09512e501fe3af807f0fc9037e4bd886b12f2134c4a440bb833e06f40dd88028133253c04c899b0f8a25ca027c42d009d02660cb89808127244c393891c811714fc0cf88e1096101a60dc8f788057022c04a809301be287c0f88095011621bc4a6810301c2287c05d85af132202640cf809d037225c401582a506de1c7c39187070e6a178c76c898d1dba263c67a897f0abe01a46c4892a81c30254045809390de287c4c985af132207c44a6809318c639cc4bf40df857e287a06cc28b04ae0172064c5491f15026616f80950b5e02ec04e82f31322067c4b8802b0d220bc44ca862f0d72024c7398098817716bc04580bb0192073c50f8095132221bc4c78971129a07cc06c8f1f12fd036615281cf012a33d43c080af0e0e11d476c898c81933ca42d740bb83e2287a04cca1f012a2644437899312fe15240f887ad1299024e04a899110de25344c7892d1325022e08585ae810f03ac09e40698d2a17c40c8861880c703dc0a5405f8786025a02ec283000209fa029c161080622e2027c42b186500e61ae85d0805702541e18806804b0b5c7bd880c804700ec049401f803e0acc44182a71121007e48d88ac800f10843f981c6800b16ec70d400380c60fdc0034001800a154c000802b00b9000601580050a360864027802300060004012801f04760c7c01c84310a2208ca01cc3570aca14c40bb402b800a146c10c801f009e170401181dd0006142c322805300561ebc3db873100be00e4187816b1b820d5c2c0831280bf001410c8dd10006007c027850b0046191400080250eba107415a80050966014c13a82790b66295a015c01f0046013c28586450b82177c20e875d009e000c218802b003d016e18486ba80a7000c00f8001009e142c01186450b8200940298039086205ac2ca8a1b08ce016402d87af0f721be437b8c1305c60952029c553000900e6001801f009e00ae011800504f2139c285802b17650016011804f0072001400f800300a6191404a816d03f500e600284b7000a00e4027801f0006017402f806700a6304c37f86d11135014e029800480bf013c00180230002009400f80bd00be02ec0344053858e014a034c431004a1b2439480e300aa152a02fc30f017a077434e86a50d921ebc37e809880bb08ec69340058476017c001801f0002008c027805d0d6a349c0028167017a10c4469832918fa0da43ee83c1114d00162e08025017a2f745dc843106d20014469832700d2058c39486410f9e022a02fc23b00ba1ad400f804f0b82008c00182790c8a00ac40f816b176500ae32281670056017c50d812f14a6081c686406986d205aa02fc3ab00d10176001801f009e0174285875d083a000401280230c8a0ad42e085df0f5e1be460982e70f66377c3d88d9300561484020833706ae2f4c2d880c109c6415202ec52100820cdc1ab804f0046000c00080250476032481380d917aa35ac0b385870d9a1b2c35e805d012a028c10780870012017a06cc23b1aed03263ae841d009e008c0018001004a007c11d827502d235cc32382b50a0a35da052c9e91c39013e109804f1ade34a2027c23b1af60c7c000804f06ae11dc42682190a361e7a027c2a104f2000c00f80010046029410c850d017a013c46981671ba22f5a027c0c9054209e4001801f0002008c052831f004a02f40ee812f14a6037406c87290e661b04273820717ae354c11c804e81b3143418f87871bfa297c1de8d6101b2354a064c2790006007c286831f017a225c0978a530192081c6a940d98b3e2072064c003003e02f42868897054209e40008023014a009452f87330da6037c0b384e71039029618f80a5138604bc064835f1aa5032618f820714a5029628680bd11a605740b3829917ad008e13a8cff01c209d40528003003e0004064823b028e339c2e080bd08620ef43d380d9063a0ca4394872f0c7e1be43c6825b18263bcc01183691cc63e2a070c23b04ea33f2052c23b04ea33f42a9852100820cdc064800104ea02941b98cfb062a33ba052c27519e6154c0648001047609d41db80a51ade06444fc8838819309d411d8cfd0192057413a82991755008e54c85c1004a008c2a587cb0c7e18f439481430e55032600f800300020a8406480030002009400f80bd01c2039436486f918260b1c13a80531755038613a841d0eba339a064c50b0b82009405e81dd061e10c450d86a7143a37e4194863f0c7a1b2436786d106d2161437c84eb0f6e304c2f48ef30c1a1ef4381870d0fe90006001801f017a08ec13a826b054200041f180c901c22cac0a38b1d08620414566834105322c7c0ae83a30651041621885c1017a0ef406c87a7063a0ca4394872f0df21e3412d8c131de6040c3a085e70e221c1c14640e1819200041f18003003e02f411d827504d609e408281870a1619140ed8a1b01c22cdc0cc815283b7057414c8b24830f2cf45b088f90a1a0cb2082cb5d019200041f1801f000617042858645020a1ebc2ef843116690416064800107c6007c11d80030df21d5c60982c700a604145678b7d030e2cca082c6450b8210c42ca80d914361ecc1738ddf10ca2b4c061820708c20c8c56b40c980020f8c00f823b000609d45b28b291676032450d86a70c8e1b243678b5f0df2) (ReplayFast.packedGroup 6 0x68c3c0877f0dae1b6c0968171005a1d4450481d30496083c1d0897c805b00cc150802f056e01447b881a30372122c06e841d023e131c3bf86db02e20b7c14883c302ba198c02e80b10059014604a805f123900b623c802f056e00cc08f82bb000203740dc815d05423dc426381a30efe1b6c0b78079182a37ac44a8225005a1d343264033805e0254019810b012a21e4435824b03e211f2019c2b90fc500be1508095006600bc0288249012a042c70a887880a302541508033005e014402fc9a7049625da028c0951ee2040c4ab824b129100ce0198051012a0a847b8810303221ffa028c0dd037202544aa82bf039226a2023c80b021621da019c2bd012a06443f1402f88fa2474810890e805b05741508095056e0aec4898a0908fa247404982e301ba00b414882df122201e43f7402d8d1e1f047b840299312204402c887c801f0dcc6d8400b801629c4014800f0076169c017841d005900be00780290b4e00ec017802d866a1d741b98ab914ca2a240168aa0805f00a402f8abf008e10d40198abb156e00bc5528a65001e0f04550852b00be2aec30183631b3a1e5c06040478052003c2d38a65157200a40078abf097e130455785bf07f20c5c3b08aa10dde0dcc0908231151100ce00780290b4e2ae2017c3a70d8d00a60148a9b02da2adc1dc802a80532a6c017800f157e29940148a83006603142a587291b3a011c02840c586ba01461e08aa080532994014805f1576003c55f80c506ae0d741b48aa11572041c557842500a206ea083c5311b4a3d94085904507e2134409f40c5957e0cec5578da502160312019c05f157e2aec5418aa5006610c4028c16b1b963e12017c00b14e100b639d81208017003c0b6800b077a00aa005cabf02da00bc0c68a9b00a20f8c005802d0142041c55b802f02da017c55f84c1097a190c1df80c3038e147c0a54107950a2a9c53f8197032a0cfa050c439206100b621a80a080172a6c0c6802f02da014455f800b15460fe43b0875b0dde1dd40cb8aa700f60f8c53f833f1509002e54d818d005e05b40288abf098212f41e081a1005a002c08381a714560efc55b84c1097a128c0f241a787c62abc22c8457034e06cc33d847300f62a0a083c3c10352041a005c4c10fbe002c55981dd14c506a675e867907bd041e02f851f00a200bc0b68abf07c613041f68107035220cc4238589108506a626081a9146228845168643093a09345588a8b0e162d8a0d4c081121616244844107894207444728d8e805b12fc260802d04c229242c6899e805b0f04083802d097e0f0408381a907c601e41f681ab00f6116418d81b31156227c3f58bcb0102215a0d5c4bf15623bac54583f911621fac3b0824d035506a623c83bf1dd6227a016caaf07c616fc1fc87610dde116422b81b10cf217e426c807b034e29dc01681e716c629ec0ff859a834f0fe43b086ef067e2a220d0c3e30e7a1ce43778d970eee0fe40cb81db15620cfc03d8a80820f117c1f184bf097a28544e481a714aa0c6c45781071542068439e87390dde365c5b183f9150d068615681a1035219a426087ad1d963bec75041e5949a162452541c7944e1004518414b8296288a0c6c16d075600aa0a5c4bf098212f45158401146500be0288abf083a071c0178ac50e0240c454e402f883a05b40288abf03ca00bc050ca9b029601ec0228a8915062a94050833e805f10742188a83019a07a41de802f063e142c0fd84cf031a1b0c55284691249063620e863b0c8a2a640c6827b09722a243718dc701422a920fdc41d0a1612fc25e8a330dc62a941c687490d821b0c787863b1c7d07a611b8239151209ec54c41e583ca2a6c0178aaf077a41a20f2c41d00162aba0eecefb153d071e55f80510856107429690311535014602f8051157505b602f8aba80a301441b9837902d9065e1df8a8e82db2a840e38ab880a32a6c028837715420d5c017816d0e5236740238a6480a32ae41ab8a9b005e01440cb41db950a2a2c0228a86838f0c5453241979542065c0b6405186ae2afc288805103770f04552405f988a2a6c02f81bb14e20e9401541bb954a003c2ba80210b41065e6f98342832b1bbc3bc41878d3236e202fc095078612f45568f9d00bd05b62868f68808f1304023835d068905ae1d1838880133b1c0b5855506ae05b41ba802b030e002458d8b15076e2b2a0c3cc4916fe0edc6274009801217dc6604009804e143c27981e50012011c3768cbd09b62e520b6c35719620ff20b5c35706f23eec1fe4169808e144a0b3c4a313ad058e6cc835482a7282c26b414381e604f4070c10b03d1026604c80e1012a26641258918820b11d45f3409981c2050c08581630dc20264082819103e202544cc8871132e054c4a7836f125a0f0c391899b19961cd42af8cf51301058e6f680998216058c0b48105028606440b3810b012a26640cf88710b1607c41b78099129e1c7c08187070bc63b720b4c105079605a404a862482d3042c0b1c1f102c5059e1e5810b1ce606440b481f102cd05a649d862482cf376400f4163812a054e4a782a510e1050e0e78f1f03e6050c5f38475028f05844404143829a07cc17d821d01a5041616f81f103e604140a1808d17cd050e0e788d50322140a069c1cf11aa36bc069805c820b0b7c0858319020a18bc0a182ed1332253c43883c30d72)))) (q (q (ReplayFast.packedGroup 6 0x52c1e6801914c2312c00c8a61209a07fc06b814b012a04c45fb80b90886280c571892702ba034c664814d082d034e0698b16829b14cc0b083c113ee02647a783f114ce061c7a541318296035c00c904d03fe298400a83cd012a2fdc502814d15ee2c4c221813109921ba41e786f507a2094a0a6c3671969052e00c8a61209a035c0a4835703fe28120a4c37506f20f1a06bc41d029605240a680d71b061d4a0a6c01914c20a020a4c01914c205245fb414b803229845fb814b029314640a4414b883a006482681ff0a66298400a814b0ac2002414080d71c761d4a0a5c019083a41345308bf7002a157c19c81499966035c140411d8ada0a1208ccedd0be217b408c4117806a272a071c0e3168206c41a8867109521a5c03685e104f63a644de841b1f0d038e5a081b106a212a434b806d023a3e7a05fc11706f2146419b859701c602fc34c85571cde13e4008861901da274c1e441178b2e0de428c80e30f8602fe00780e306f20fc42ab85970b22146419b801106660f8c0cd85a71fc62f9c05f84350d3e0d5449e8880817f0cdc00983e303360a1c2b680be81c70de402840a9857e003a049c4a50999022e0c8800e80db0a8c0b28eab0c360a8c089869700ca164426a40658c66044a029c5171089014628c88208087169c1058b2c807702542d980a8801f092479482490216039c0078001058a0a5402182a107860254326891f1e620f2c01d82671cda282201dc0950492042c02180e7001e000432682a10786247c79883cb202e0b7c48982c503ee0274024819f005a02641718cd112220874077400f8086092407382a10786025400780af17ce02cc0eb819f079601440718d6f0056123c01d80530d2a2efc32f82df0c9a024a029c249001e02cc071803b06e635bc02183c3013a19341cf86368077039c4e3800f0492283c04a8be7033e02bc0eb80510056123c0718d6f013a02cc1e580e7005a026402183c313ae19344ef8f7f09460e7a007c24901ce045c57684f509de13e42cd8053001e022c1f58a0e801f07bc056803b001e223c03689c11b063b5c032814880a7014c12441178492045c029cc231382014a08bc2490216039c000806f015a038c01d806d138205347588d85052a045c444893281c7039c021808b141e271c1c0408b81ce010c4e38c7c80a7010c04a8365070a394a021c24901ce30040718613095a18442bd804315da0b6c2ac81ef141e0ed44e383588087092407380e30c2212b4309860100020f0c04e8095016602bc5f383cb0b2e075c0cf802d0132052c0a7808b0ab20b6410e8a0f02ce05846c683c100a636ec07282430085059e52c8ea50fa22132045c24917ce0f0c0458e1d0ce600aa0a7c249078612b43088be70166165c0a5809d012a067c05781d7079600b404c8663138e059a0a5cea905aa01dc18181f901c9038e124810b01ce000407182c51ce60a5c0a5869b0cfa053c4ed8cd100de08745f38302829f092408580e7058a0a5c0718e7302961a6c33e81f70e9a176c0a780b3184601bc576803701de18e47f7809902ab12d420f414f8492039c1f580e28297092408580e701c60b143a683eb01663f546f58aec826f0c84015412f86423eda096c08b02aa20ac11184fe817f0f8c05f412190ea0fd4439411d86563a6208cc1d7023202642ee8a38823310743908a52820f07e402741018b4e186a07cc43d0b8a2892076c67b0be204da074c0271fbd034e0938059196a029e01c8cbe8137362c04d8b87160631946438c6f014605a204dc5a3166a349c4638d070a1e396a02dc5471d8e105a005c00b00b50236005811880bf0de410d404f8d2a053a024c04901a62c2c3f6804f01a6012418081f116160234142827d01da03e471b876f03ea07cc11684f1023a3f1a024c08d00be0c0425780d311e201240f5875d03ea07cc0f88d7d04ca026c02e8f09160d026e069808d00be23c402481ed03ea026c0f881f3094e060c139890311aa13dc11089b509fe0bbc22889d680930c0425784a7009e034c14287710092060c0bd80f30cf207c46c288630ee5017e23780d30602013c02f82850092062c07986950caa07c404a802b0ebe1542024c28504fa03e448185c7009207c4116405f88de023406984af0eba175c0f684630181013e180804e804b009416b83db07ba269a027c0a701d2013c0cc802b00be11bc3a7405f9c12029c027808d033212bc404805f08de0e5a074c0a7009e06642578121011a04742358e3106a5029e0468ebf011a029c07484af101103a6053804f011a27b2053c04f011a3afc019805f809e0c0402e834714a5013e08380d3009e017c35780d3020e013c1a5805f8ab6155c3088d10809f017c08383010cc6013c015846f14cd017e08383010cc605ec0c18d8500be04cc074405f820e0c0433180d304f20234704804f012a0f541838501007e017c23c80db054207fc31d815d03e2124c22a846f020224340538b8503c61bac38b82f9049e269c7d38878820f041c04686a901a6085c1a94121857e034a083c0fb0da9034e124808d811a0c041e18662811b2f9c0c7808d104e05fc02480d2818b0afc24d40c1978a00aa02fc4af0669013e0c4844e80672714097804f185900be3f1892d101900b6017802d056e0922016c03301ba06e408f802f02ba0a8404a82b7057601447b8848b098e) (q (ReplayFast.packedGroup 6 0x2540cf806b16890136007802d06620254085800510fa07cc0c8804d011f073c611808f17cd013600781f5043e0644039810b012a013443985eb021221ac43b81cb10f207cc0cf806b0922415c3c0870701de0a3c49e8257042a07b46a586170fb21024177404d812a042c43b800f10d607cc2018105033e01ac5a282af10d20a840778d4b127900b6085800f012a0014435833110ee072c43c887d0c0201cc0f983c301321224015804d06c21dfc3c78a3d10d2087401684470216025443e886b0056013443b848910f2072c1b0877f0f1e28f443487830f220f4c3418105033e15dc25d82af146e11ec7228b5f1a02358c2ea88750c4219b41698e670b720f041088d44805b042c04a887d10d600ac0268877091221e40e583610efe1e3c51e88690f021c1c3b48873024204242f5844b02b218e414783f304ae11c416e82fb09750016007802d000a3b6c15f81d703e602bc35989c1023100160078191005a003c0f98005016e02bc047c61b0d66157c2d385dd088a11044d989bf08da13841e44005816a02b401681cf00d606c400781f503e20f0c30d80bf001e157c2ad8ddd083a18040858095000a05841e085f1147e0392002c3c9011e21344e98537000a3a9205ac02d039e01ac00781f3016601bc0778b4c811f23b439b885a80d7003c04a83cb016601bc102855f053500b600781f303e200b403581cf020a13da035c02d02163f3c00781f1013207cc016810b011e075c0d782bf03ea0f0c05a8015019a01ac10d827b04ca1d747088e1d09f612d4072406b857e37742af820320120c0c0358154816b042c07f803f005612ec1dd408f8d6602ba016c09900e6040c00781f10786042c04a802d011e067c06e80b51ce623b40a640b5812a1b640cf80dd001e12ec61b8a0b1b02157c6678c3510c216c4211408f801e308c5f3808f03220402047c1cf03e62f9c4d980d5184602641e183eb02a500b604c802b064202d404a813906ae003c0f9802d039e04145f38161079239c40478d230ae6204c052402d812a00ac1ab8205013a067c25d802d1d9e1d7408e40b583ae0d5c05a8e71015d02d600782bf01321a640eb8187109e294a039c00f03e607c41e1810b012a219c4ab814b016a23ec0eb80af0d6600ac039895b0b1220da039c00f03e202540a5810b016a23ec0eb80af054239cc4fd802b03e61acc4a58867009201cc5e88130816b003c0f88095025625644a4814b0616042c43382a10786033c0cf80b50d2a031417e804f128e11e4717894f19ee38d42b58952816b0254067819f001e07c409589591292052c185810b10ce0a844ab8691038607cc4ad8491016a036c0a282eb12a6251c0ac821d043e043c077821b0132156c2af87d5038a252c737826305de06043c083d907e6254476087690ec610cc3fd835d089102d604a800f03e2256c067814b054202d40d7811d021f025400781f112b6033c0cf812b12b225240a5830b0542255c0fa81f30786085408789470606340c5a2410f83da087410f82651a9613fc30b82d105de103c208840912a2254c23f8098816b0254067819f001e07c40a582a1015e02d44a382991279033e261800f03e202544a4814b0616042c43382a10386255c0fa81f30092073c0828be712b60aac27b89b30056033c06a847b0b12123414089530d0e07b423883e1081a251c0c7810e8297025400781f112ae04ac4ac89490d22042c43383c30152052c02480730d2a070c06282df05fa013c186894708f21c7412c870d01ba39744a78cf712a5052e04a800f03e2256c09589590216219c4a481c312ae053c2af894b02960c14391873519ea3ca44aa414f812a003c0f8812b12b202a430d412b812a003c0f8810b10ce3ccc09540c5845e03120a6c2bf17ed052e185812a82633f1404c412b801e064400641258d1a1a244bc4123824a04aa069c949049e255a05cc97110060f5c4bc40a7812a0b82041c6830b12109a040c0950409010e04a83d4808300d459f403b8102020c0cf401d80a6118a00dc1a302462b9a006cb17007600ac00d800d189632d466b8dad19920e8c662801d078232fa00ecc4b003632d40068cd70a2a080404a835d0072027400e400d801a1644664400d803632d404a8c4b0402297437687310a2a00341e5836709fa172c1d6839919a615d4789834c8037006c66a80430019007600683a3077233146698bb717ee383466c400d812a00ec6258b9b0036335407381ff113a010466b801d0a1e003405f8cc5196a0f0405340418036335401587990b22279a01dc01b19aa0854073401d999202cc01d401b8036007429d837f00820da412040419e0602544c2401b8a76006c05c80d3198a14ec1bf83c10081034e00e8cd70a76034c1bf804106e60d7c65a4041803a335c29d8cbf07020c540208b9a81a714ec00d80b99992007401d8cd6803b14ec00e8cc90172034c1c2878511ce00aa06bc75d06fd034e00e8cc90a76407424140b98a76007480e8cc90906006c1c290611da100760698cb5017200740a88b9a803b025407381ff003a028c1be83a5120e1682069c0b903b20f8a05cc53b06fd010600e8db10bae006e1f580e704360e143e48b9b0082006c66b40418f922e6c1c2804100922c64450404199b2335466485b7012a26bc3e48b9b070a0104321864519a6204c6564019802a) (ReplayFast.packedGroup 6 0x302032c0d50452003c2ae8095020e2bfc0a64021853a2e6a002c1130092025c002811702060194015809502a6033c01083830b41033e04b803d001a2f1c067803b0f323eaa002c1130092045c08180050f0a076404b802b00ca291208bc00f020600f46ec4103822601240818081023a08f404b802b012a04645e380b71eea00ea081c03d0c3604743cc83c480db31f403640d3823204741ac40c186ae03041bb809a80e701cc06983b7167501ce06983b1152500d608b8035020500ce04b817d031e05e40c28d8500e6051422280330269010e63e8118800b001402140cf800a033a023c005008d01ae002806a82bb001478d403b800a00ea05cc0050171029e00280a680cb00140324029800a00a205dc005017501fe002807e800f00140034023800a008a0acc005102905560028452816700140594153800a0f520a8c005103501c60028070829f0014451414d800a3a4a0a5c00511e905160028ed0827300143784137800a20f209ac005101104c600287f2812f001404b412b800a1f8a092c0051005048e002880082430014402411d800a0fc208dc58d1bed01b61c0811880870f2c089804300da19c471840ab807a0a0204fc2c1027a00fc30d8dd505510236265877f0db61e0436b8059003602ac094809f0119046600287fc815702ac0d28ae4822b234459a4111878231f2086c691024a25ea084cd15001e043401e8217012a0422086c03f021a0f8c00780510435043e28c8560821b0f3430d410b87c23a3a005c63d0015021e10e808682133cc405b410790420026106800881af02fc06b41058abe039a081ca7917c104063af858d107500de01b8de2819b043420f80cd006503fe16080e681fb0afc006408b878205da01ec4630116147428b803c81db01dc1e440e9907e058a072ce0704dd007e00f810b101100c601880e18b62036604a80b681a72b3c1d78a9280d30ab403440b7816e03460f8800e816f003c06982bf016e269c0688e09033e03844bc81bd01a6255c00789ad01b218bc15e88790b3a266406e81c881b302dc4d380d11c1225e444a80d881c325e416f80d981a6255c00782bf057a26b464f887881a3034c4ab800f12f20afc15e89ad10f2273c05b89a701ca074400780d3057a21e415f89ad12f203644ab80e101a2327a070ce1f02f22a3206cc97901a6038443c81c3135e02dc4d380e5095626641508957001e0afc4d685e7039a182464f80db0f7a0b7c38180d881cb255c06980e110f2003c4bc81d3057e327c4d640d392ae02dc4d3800f12f203940cf81bd01a621e400682a7135a416434c847903e6186407489af0d5a036c07582eb043a25a2074d0590be2035424f86b681a725e4069895681cb255c0a1887912f2034e152800c816f003c07480ed12f2034c08580d5101a26140d6877d0ed6039408885f11c1e18c41f981f3135e02dc0cf8e6508ca25a44d2821d043e04542058d4b0faa086a072c4c30235034e4bc80d3001e21e415280e481db0a8406940e992f226b400780d3054e03960f8895681ab0b0c00740d3898600bc00640d1912a25a402482e5135d033e04b839a818f17cc15d8edc818b281c006404d800a013205bc2bd1ced02660688098806b00d407440b583fe003a059c15d047d02be104867c815b10c41a740618d2a0182054c3570ccd02760858134813311440af8f64807700ec40780850fed01e62458f71018e131a01ec6a906a500e603c83c101c9009628a8038802703f40078025007a20f40f8806b012a004c00880db01d6235402680bb039100960548024807b022c012c005015a00f4007821b0a76011c0f8806b004a157c41e8b4f0139009600781f1012a004c008800d015e02b43fe803f0132003c01e821b0ab6202405680470ffa025401285330a760cf40b085f11b72344433f80a7091213143c0873f026e0db2056c00f007e004400281f1016602d43fe80ad030e199a05ac00f007a086c0ff8095006e004c008855f00da02bc00440b3801e00f410d8011000a0fa4056855b0d3218640c38e6f01da0e4435b40af81d61d7a056c00f007a086c0f8806b0a76025441e81250f5a027607a804c81330fc41ac40938cf609c414f408f8d32156c7374079875200aa039c01300de064a017c005001e00bc15f883c805f025400280470542003c15e82b700020134035802f02460b7c64f892d12f101ae04a80d30ffd013604a8dd710f1011e04a8aac800b003c0c8800f03e2013400780050abe064430d4005801e0f0c0f88005008e0cc404a8049021623b4035885b05be0312023c00f03220d5c002800f03e60f0c02380730d2a08bc2ad81071de203b42be83c880e7003c0f8804d821602540164047801e07c408580950c3600b63af800c800b003c0c8800f000a025401681f11dce0032016c005012a042c43e802d00f201cc43d85e710f2003c0f981f1013a1d7c435804708ea308c43983cb1db21c2438187350f7a22cc4368e7310ee072c049404790d621f40cf85770b163dcc38f87230e3a1c1c36f870d1db20a343a08873034621a40b98b69092e121402388710a9e21d2016c00f03e2042c04a80af17ce02cc3af886b03ae067c1e582af10ed00160858095000a21f41988877005a01bc10e886917ce0262016c02d0216003c04a8005066221dc43e81f3009a21a415f808f0133))) (q (ReplayFast.packedGroup 6 0x840264043801e077c0f8821b007a09b40fa852300823c242208a5302690106131821f09fd00e600c81df04be3c242dd8cad208e172c01c403b816e1f84090403999721ed465d403596ba01045a9401984e200cc134801903be00e4100802b001a00d43078127009900e609e8b351b56231c00b403583be00d40a086a10dda1cc408a8a75110e20b401b83c102ee1e9c56c403780e62a4a00dc01b005b0474040810880470524028802302c2137404a8251030e081402680bf1699008e05f83c6804301640a5401f816e01ac09b8c630099006600280750225005e04a812a802b321c2d18d26802301d434b80470022005c00a82770cbe18ac0108e090162089200ac017003201b2008c011008e005c00a806d0eba003c02f807a802b005c036801500330fa400d40158046006400886530d2e01b402384d1093e275400b8665006e008404a8e090162160c015815b07d206d400a80af208e007c08c401980ea005c008849f008e1a5c70480191ece006c0588648804701d4016402180ea0bf42434017805600e401e8e090d2e01b4023801109a2127c01d8015002e017424385cd0046181c52d80950042067a00bc2df012a00ac00180170099008e7a680230526212201dc015000600e4008849f008e382452985cd00ba0b7c04a803b009900e609e806d008e004426880d7093e00e40218a530029010e2e68dc3082900e603680470022035c24f801514a600342e6805d0cb6278c073802b0202061c6508412805b3824015809714cd004600880750cc5007e0238e09033e20a4097814e802b011c09a401180ea003c008869709b206c40238019042e00cc0168333066a26f428f84f1002a106422d801e805b01b4021802a803f147c35b801987d201b2008c0470d2e38240688011125201840068097003e214c41d81c10ebe01fc24a87588023034401c805b002207d403140118d2e1974314862f009e025400c80110059006627686970fd20a0400c80690ebd00e628f80d10071018e34b89cd1d31016e02387df0489010e3d483c10085011e254869700ea19743148cf7008e038c512832b1d3207d40074047801e1a5c254807500b60adc03684d90cc609dc02381b705be2a541508095016e04341f28063061a1c7c3df8137009a0324035405b80da1a5c2548e0900ea13640d8865d0c5e26f467b8663152a3b7c073805b00e203441f180770142116c35b4077910a10fa038c697095201d44de8cf7139a01c474c405b81ce07fc04b841d017e111407c827b012611741e087a90382016a03ac59100d901c626c80f90362089a036c157045501a600d81d5208a04ec4db4067812a07c43af406588c2030a02bc7ad00d5012e0aa813902460b940924049812a000c3af403b802e00aa00dc0110056006c04e85fb007a299a00dc11903aa006c8178c5f00f60d641b285310e8a01d4074401b802204cc0a18071023200ac2fd801b007a0754024803b077501266f48110807704443a289448037075433b8579128a24a2008c5fb01ee2d0c0ea813f1d0a004482c800d003e046400d8c7d0132107a00dc07d0199004607b8143002217ec5a1801b0152046200dc0f703aa03d46a6801b1d0a381c09f85fb1686050c267804900ae30ac197806d10b20f0402581f9148218bc0ac803b0056007c5a5403b94ce0bcc01d405781ee075407a8d4d02862d0c25c816107260f22024c14301ee00445a18ef903aa03d40768d4c80372d0c0ea86990036186c76e85ed07920e543ea80fe80770e2c81886068037039429885350c39005e05b819f01ba1254150801b1882005a00dc19f01ba125400382a1009202e40928151007605d44bb86dd0dae1f344ba801b12f6015c0348f831225006e34b8125003617c4575896f1aca19f2024c19f01ba12541508c40802f025c01e815102362eb413b8b7a8023004400b858303aa353200dc01b0099011e06384a9003a0bf47cf843f017e0f8c7848aeb015626f200dc00f00360d5c00e804705fa0afc0c381468037006c12780d88037007404a8f0b001e130c00283db00b20124098801d05be180431d80fd0542006c027861b08f214ec26387810e7e0dc4032868f01b101961ed8059093202340568abc8037130c002801d05be0a840278479098e1e043bf86d70db6006c09440618d2a19746b28060803b007401e8f67001e08bc575401d801e153401e801c809b000c0264053807a014a031c0df024900ee0df8078807336344eb403185be04b2010c0850165000e00782bd0006046400781f50072025410d813d1c0e03cc13d815900c6067c132881f1a6e02cc0154003801e07cc0fa8065007207fc04a811f06ae08a409e8e07043603cc13d815901d6099403380770076237c0628021016e00c40018cae8077003c0ff809517562c8c379803b0005019630d8039801e08540f9813d007203ac03b80648073003c09e809101e6004c0f981f519d2027c043855b011e02ec0b0836b0072383c6888437097502ee007813d0026021c0fa808f013e034a043c00f03ea04f404f8ce9012a03cc05d819f012207cc10a81f1010e03b4075408780d604dc2f3807d0232025405b853b067a058401c8b4308f2011c1028d0901e20534153808704be028c226408f83aa023c1108d4c813f027c0874065801e04f404881f103fe08a4032805f14ce) (q (ReplayFast.packedGroup 5 0x29c002853b000e00242d6800a800b0034000803d012a001405b400d8026003404a8017020a04640f88021042a005200bc00d141a019a002c0051c7900560028b02801300146444007990e00160078017003a3aac003801d004600140158037078220b2003c01d0012001c082801380520032004c005003a008c015811902ee222c29b40058012001403a801d0a2e3ba2004c01f000e004c0ef827d02ba006400480150cb20ac2004c01f02b2002400c81ff17aa349c04a80a3004a350200ac015002f056400f401583fe025400381df0436008c0048015002e001c0ef821b0046002401381ff012a078437686bf1b4e0f045ea80a30112354200bc1ff000e077c10d8023001205dc04d4009803e056400381df043600ac00483bd001a025405b85890032007c00b802d0231005e190801a801300ac04a80b70b12001c0ef821b003e005c082855d0012001c0ef821b005b0414014c1f10091006e00981df04fa05745c889b917ad005e00d80168043000c010401f800e077c0098280803b077c003821a8033001c0ef80230435001e0158007007a004c00c827702b202945334019812a00ac0ff801d0032001c01e801300ba278c01985cb0562022c533401d803200f40038d268033025405b802b0b1200bc00880a6802f00b40088028800f077c00b803d007e036c04a8023056e0af415f82a1016e013409b801f00d600bc0fa81f31d96179c08c80110e0a1c0c053878f0f7a182409a843901f610ec0778f870216001c0cf802b043a00c4041848112c9005e00b803d16b6005c070802316b1005e00980170066017200bc023007a00746bb80190a1200f400e8095057a07fc0098035007600e405188a9002e32a46a08d51017a06744f78d5f00aa0dcc08c403b812a07fc01381e10dca1d5c01e80451af635ac0328322807300f45ea4019807a007404a81ff004e078437686d1002600d401c8ca91af635cc05e8018807300f400e8bd4806b00f4618801d812a0adc15f80b7021a03840268057026d00662178efc8027003c009801900de051200cc0130046077c10d82bf00320a44150809504ae04dc00f802f009a01ac14485e7023207d40088703014e1c743de8609026a27fc195819f00820b2c7b9895c8033004c01181df1edd004e05a800f008614ec12b8013057e0adc04a80b7021a01ac02683e7026d004e0ef81f103ea0064009800500ea1694029804104bd004e00c81df050a07cc00e821d0026032a00ec00303be07c4784801904be02540a081e30dd61e34021801d06ae04143af8038803b025403e803b0c02007402382e90096016401a8b34808f02545918cad0043) (ReplayFast.packedGroup 0 0x78003012a02dc00682a1007a0afc00082b7021a04dc017806b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23431 : (runProg 6 (evenMask 217) (s23431,get4 s23431 0) p23431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h68 h86 h87 h88 h90 h96 h102 h103 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u103 (R u87 (R u79 Z346 79) 87) 103)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have u119 := (R u127 (R u103 (R u87 Z2852 87) 103) 127)
  have u85 := (R (R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95) u119 119)
  have u83 := (R (R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95) u119 119)
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s23431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4787 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z981 24),(R (R Z5751 u96 96) u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2110,(R Z7127 u122 122),Z2110,Z2110⟩,Z3071⟩,⟨⟨Z262,(R Z4982 u102 102),Z262,Z262⟩,⟨(R (R u90 Z1338 90) u122 122),Z6147,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2356,Z7281,Z2356,Z2356⟩,(R u63 Z3265 63)⟩,⟨⟨Z512,Z5172,Z512,Z512⟩,⟨(R u90 Z1545 90),(R Z6757 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2541,Z7728,Z2541,Z2541⟩,Z3561⟩,⟨⟨Z708,(R Z5375 u86 86),Z708,Z708⟩,⟨(R (R Z1868 u68 68) u108 108),Z6907,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2756,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4852 u96 96),Z35,Z35⟩,⟨(R u87 (R u85 Z1065 85) 87),(R Z5796 u102 102),(R u87 (R u85 Z1065 85) 87),(R u87 (R u85 Z1065 85) 87)⟩,⟨Z2142,Z7156,Z2142,Z2142⟩,Z3124⟩,⟨⟨Z360,(R Z5025 u102 102),Z360,Z360⟩,⟨Z1394,(R (R Z6583 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2378,(R (R Z7613 u44 44) u108 108),Z2378,Z2378⟩,Z3320⟩,⟨⟨Z567,(R Z5206 u86 86),Z567,Z567⟩,⟨Z1723,(R Z6832 u68 68),Z1723,Z1723⟩,⟨(R u113 Z2577 113),(R Z7758 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3617⟩,⟨⟨(R u15 Z730 15),(R Z5404 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1929,Z6980,Z1929,Z1929⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4890,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1195 24),Z5842,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7220,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3190⟩,⟨⟨(R u1 Z424 1),(R (R Z5077 u86 86) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1436 90),Z6691,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7658,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3380⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z5307 u120 120),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1785,(R Z6849 u68 68),Z1785,Z1785⟩,⟨Z2654,(R (R Z7789 u44 44) u108 108),Z2654,Z2654⟩,Z3656⟩,⟨⟨(R u15 Z763 15),(R Z5614 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u103 Z2004 103),Z7012,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u49 Z2921 49),Z3861⟩⟩,⟨⟨⟨Z165,Z4924,Z165,Z165⟩,⟨(R u90 Z1267 90),(R Z5999 u68 68),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z7249,Z2295,Z2295⟩,(R Z3226 u122 122)⟩,⟨⟨(R Z482 u26 26),Z5137,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1502,(R Z6731 u68 68),Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R Z7687 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨Z682,(R (R Z5354 u86 86) u102 102),Z682,Z682⟩,⟨Z1825,(R (R Z6880 u68 68) u122 122),Z1825,Z1825⟩,⟨(R Z2694 u120 120),(R (R (R Z7826 u44 44) u108 108) u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3706⟩,⟨⟨(R Z885 u26 26),(R Z5715 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2051 u39 39),Z7043,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2991 u26 26),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4792 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z986,(R Z5757 u102 102),Z986,Z986⟩,⟨Z2119,Z7133,Z2119,Z2119⟩,(R Z3094 u44 44)⟩,⟨⟨Z270,(R Z4991 u96 96),Z270,Z270⟩,⟨(R Z1363 u19 19),(R (R Z6215 u44 44) u108 108),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2360,(R (R (R Z7286 u44 44) u108 108) u122 122),Z2360,Z2360⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z531 15),(R Z5180 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6808 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z7738,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨Z714,(R Z5381 u86 86),Z714,Z714⟩,⟨(R Z1892 u39 39),Z6913,(R Z1892 u39 39),(R Z1892 u39 39)⟩,Z2767,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4858 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1088 24),(R Z5802 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2146,Z7160,Z2146,Z2146⟩,(R u127 Z3151 127)⟩,⟨⟨(R u24 Z372 24),Z5036,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1402,Z6619,Z1402,Z1402⟩,⟨Z2386,(R (R Z7625 u44 44) u108 108),Z2386,Z2386⟩,Z3325⟩,⟨⟨(R Z587 u44 44),Z5245,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1737,(R Z6837 u68 68),Z1737,Z1737⟩,⟨(R u49 Z2596 49),(R (R (R Z7762 u44 44) u108 108) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3632⟩,⟨⟨(R u15 Z737 15),(R Z5413 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1933,Z6985,Z1933,Z1933⟩,(R (R Z2829 u23 23) u39 39),Z3823⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4895 u120 120),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u24 Z1199 24),(R Z5854 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2211 u44 44),Z7231,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3200⟩,⟨⟨(R u65 Z437 65),(R Z5084 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1454,(R Z6714 u68 68),Z1454,Z1454⟩,⟨(R Z2477 u44 44),(R (R Z7668 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R (R Z5341 u86 86) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R Z6860 u68 68),Z1789,Z1789⟩,⟨Z2664,Z7799,Z2664,Z2664⟩,Z3670⟩,⟨⟨(R u15 Z767 15),Z5643,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),Z7018,(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2029 u71 71) 103) u111 111) u119 119)⟩,(R u113 Z2955 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4940 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1315 90),(R Z6023 u68 68),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2326,Z7254,Z2326,Z2326⟩,(R u63 Z3235 63)⟩,⟨⟨Z486,(R Z5144 u96 96),Z486,Z486⟩,⟨Z1509,(R Z6738 u68 68),Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z7694,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨Z689,(R (R Z5360 u86 86) u120 120),Z689,Z689⟩,⟨Z1834,Z6888,Z1834,Z1834⟩,⟨(R Z2698 u120 120),(R (R Z7834 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3719⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5722 u96 96) u102 102) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u103 Z2061 103),Z7097,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u63 Z3036 63),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4798 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,Z5775,Z990,Z990⟩,⟨Z2128,(R (R Z7140 u44 44) u108 108),Z2128,Z2128⟩,Z3106⟩,⟨⟨(R Z294 u86 86),(R Z5005 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u83 Z1369 83),(R (R Z6431 u44 44) u108 108),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2364,(R Z7292 u122 122),Z2364,Z2364⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z545 79),(R Z5196 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6816 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z7745,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨Z718,(R (R (R Z5387 u86 86) u102 102) u120 120),Z718,Z718⟩,⟨(R u103 Z1911 103),(R (R Z6966 u44 44) u108 108),(R u103 Z1911 103),(R u103 Z1911 103)⟩,Z2774,Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4869 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1092 24),(R Z5806 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2156,(R (R Z7165 u44 44) u108 108),Z2156,Z2156⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R Z5048 u120 120),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1412,Z6659,Z1412,Z1412⟩,⟨(R Z2395 u102 102),Z7645,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3333⟩,⟨⟨(R Z591 u44 44),(R Z5264 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1758,(R Z6841 u68 68),Z1758,Z1758⟩,⟨(R u113 Z2623 113),Z7766,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),(R Z5417 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1937,Z6994,Z1937,Z1937⟩,(R u24 Z2872 24),Z3843⟩⟩,⟨⟨⟨Z147,(R Z4905 u86 86),Z147,Z147⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5862,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2230,Z7238,Z2230,Z2230⟩,Z3212⟩,⟨⟨(R u65 Z447 65),(R Z5116 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1478 85),(R Z6722 u68 68),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2495,(R Z7677 u122 122),Z2495,Z2495⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R Z5346 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,(R Z6867 u68 68),Z1799,Z1799⟩,⟨Z2670,(R (R Z7810 u44 44) u108 108),Z2670,Z2670⟩,Z3692⟩,⟨⟨(R u79 Z788 79),(R (R Z5660 u96 96) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2043,(R (R Z7027 u44 44) u108 108),Z2043,Z2043⟩,Z2966,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4945 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1320 90),(R (R Z6083 u44 44) u108 108),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2342 u111 111),Z7262,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3242 63)⟩,⟨⟨Z496,(R Z5148 u102 102),Z496,Z496⟩,⟨Z1516,(R Z6744 u68 68),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z7710,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3531⟩,⟨⟨Z694,(R (R (R Z5364 u86 86) u96 96) u102 102),Z694,Z694⟩,⟨(R Z1844 u44 44),Z6892,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2706 49),(R (R Z7843 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3742⟩,⟨⟨(R u87 (R u83 Z948 83) 87),(R (R Z5735 u96 96) u120 120),(R u87 (R u83 Z948 83) 87),(R u87 (R u83 Z948 83) 87)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7102 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R u127 Z3050 127),(R Z4752 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4838 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1011,(R Z5783 u120 120),Z1011,Z1011⟩,⟨Z2134,Z7148,Z2134,Z2134⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5011 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u83 Z1381 83),(R (R Z6515 u44 44) u108 108),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2368,(R (R Z7592 u44 44) u108 108),Z2368,Z2368⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z556 79),(R Z5201 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6826 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z7751,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3604⟩,⟨⟨Z722,(R (R Z5400 u86 86) u120 120),Z722,Z722⟩,⟨Z1925,Z6975,Z1925,Z1925⟩,Z2778,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4873 u102 102) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R Z5813 u102 102),Z1096,Z1096⟩,⟨Z2171,(R Z7169 u122 122),Z2171,Z2171⟩,(R u127 Z3166 127)⟩,⟨⟨Z406,(R Z5062 u96 96),Z406,Z406⟩,⟨(R u90 Z1423 90),(R (R Z6679 u44 44) u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2399 u102 102),Z7650,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3359⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5273,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1762,(R Z6845 u68 68),Z1762,Z1762⟩,⟨(R u113 (R u83 Z2636 83) 113),Z7779,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3647⟩,⟨⟨(R u15 Z759 15),(R Z5604 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,Z6999,Z1941,Z1941⟩,Z2880,Z3849⟩⟩,⟨⟨⟨Z159,Z4917,Z159,Z159⟩,⟨(R Z1257 u26 26),(R Z5872 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7245,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3219⟩,⟨⟨Z455,(R Z5129 u102 102),Z455,Z455⟩,⟨(R u85 Z1491 85),(R (R (R Z6726 u44 44) u68 68) u108 108),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R (R Z7681 u44 44) u108 108) u122 122),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3437⟩,⟨⟨(R u79 Z660 79),(R Z5350 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1819,(R (R (R Z6875 u44 44) u68 68) u108 108),Z1819,Z1819⟩,⟨Z2687,(R (R Z7818 u44 44) u108 108),Z2687,Z2687⟩,Z3699⟩,⟨⟨(R Z810 u96 96),(R (R Z5708 u96 96) u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2047,Z7031,Z2047,Z2047⟩,(R Z2987 u26 26),(R Z4060 u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z4949 u86 86) u120 120),Z247,Z247⟩,⟨(R u90 Z1328 90),Z6119,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2348,Z7270,Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u90 Z502 90),(R Z5159 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1526 u26 26),(R Z6753 u68 68),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z7718 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3553⟩,⟨⟨Z702,(R (R (R Z5370 u86 86) u96 96) u120 120),Z702,Z702⟩,⟨Z1856,Z6898,Z1856,Z1856⟩,⟨(R u113 Z2743 113),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3749⟩,⟨⟨(R u87 (R u83 Z961 83) 87),(R (R Z5747 u96 96) u120 120),(R u87 (R u83 Z961 83) 87),(R u87 (R u83 Z961 83) 87)⟩,⟨Z2104,Z7114,Z2104,Z2104⟩,(R u127 Z3061 127),(R Z4768 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4788 u86 86) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),(R Z5754 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2113,Z7129,Z2113,Z2113⟩,Z3073⟩,⟨⟨Z263,Z4984,Z263,Z263⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z6151 u44 44) u108 108),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2357,(R (R Z7283 u44 44) u108 108),Z2357,Z2357⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z518 15),Z5174,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z6759 u44 44) u68 68) u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z7730,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨Z710,(R Z5378 u86 86),Z710,Z710⟩,⟨(R (R Z1869 u68 68) u108 108),Z6909,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2757,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4853 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1069 85),(R Z5798 u102 102),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2143,(R Z7157 u122 122),Z2143,Z2143⟩,(R u63 Z3127 63)⟩,⟨⟨(R u24 Z365 24),(R (R Z5026 u102 102) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1399,Z6607,Z1399,Z1399⟩,⟨Z2380,(R (R Z7618 u44 44) u108 108),Z2380,Z2380⟩,Z3322⟩,⟨⟨Z568,(R Z5207 u86 86),Z568,Z568⟩,⟨Z1733,(R (R (R Z6834 u44 44) u68 68) u108 108),Z1733,Z1733⟩,⟨(R Z2593 u122 122),(R (R Z7759 u44 44) u108 108),(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3618⟩,⟨⟨(R u15 Z731 15),(R Z5408 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R Z6981 u122 122),Z1930,Z1930⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3816⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4891 u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u24 Z1196 24),(R Z5847 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2187 u122 122),(R (R Z7222 u44 44) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3194⟩,⟨⟨(R u1 Z426 1),(R Z5078 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1440,Z6695,Z1440,Z1440⟩,⟨Z2454,Z7660,Z2454,Z2454⟩,Z3395⟩,⟨⟨(R u15 Z621 15),Z5308,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u39 39),(R (R (R Z6851 u44 44) u68 68) u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2655,(R (R (R Z7790 u44 44) u108 108) u122 122),Z2655,Z2655⟩,Z3661⟩,⟨⟨(R u15 Z764 15),(R Z5621 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),Z7013,(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,(R u49 Z2932 49),Z3863⟩⟩,⟨⟨⟨Z166,(R Z4926 u96 96),Z166,Z166⟩,⟨(R u90 Z1268 90),(R Z6007 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z7250,Z2300,Z2300⟩,(R Z3228 u122 122)⟩,⟨⟨(R Z483 u26 26),(R Z5138 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1503,(R Z6735 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z7689,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨Z683,(R Z5356 u86 86),Z683,Z683⟩,⟨Z1828,(R Z6881 u68 68),Z1828,Z1828⟩,⟨(R Z2695 u120 120),Z7828,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3710⟩,⟨⟨(R Z886 u26 26),(R Z5716 u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2052 u39 39),(R (R Z7048 u44 44) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3018,(R Z4735 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4795 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z987 24),(R (R Z5758 u102 102) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2121,Z7135,Z2121,Z2121⟩,(R Z3095 u44 44)⟩,⟨⟨Z272,Z5001,Z272,Z272⟩,⟨Z1364,Z6219,Z1364,Z1364⟩,⟨Z2361,Z7288,Z2361,Z2361⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z539 79),Z5182,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u24 Z1617 24),(R Z6810 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2546 49),Z7741,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3579⟩,⟨⟨Z715,(R (R Z5383 u86 86) u102 102),Z715,Z715⟩,⟨(R Z1893 u39 39),Z6914,(R Z1893 u39 39),(R Z1893 u39 39)⟩,Z2768,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4859 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1089 24),(R Z5803 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2153,(R Z7162 u122 122),Z2153,Z2153⟩,(R u127 Z3152 127)⟩,⟨⟨Z375,Z5037,Z375,Z375⟩,⟨Z1403,Z6623,Z1403,Z1403⟩,⟨Z2387,(R (R (R Z7626 u44 44) u108 108) u122 122),Z2387,Z2387⟩,Z3326⟩,⟨⟨(R Z588 u44 44),(R Z5258 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1752,(R (R Z6838 u68 68) u122 122),Z1752,Z1752⟩,⟨(R u49 Z2597 49),Z7763,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩,⟨⟨(R u15 Z739 15),(R Z5414 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1934,(R (R Z6987 u44 44) u108 108),Z1934,Z1934⟩,Z2860,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4898 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1200 24),(R Z5857 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2212 u44 44),(R (R Z7233 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3201⟩,⟨⟨(R u65 Z440 65),(R (R Z5085 u86 86) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z6719 u68 68),Z1470,Z1470⟩,⟨Z2478,Z7670,Z2478,Z2478⟩,Z3413⟩,⟨⟨(R u79 Z646 79),(R Z5342 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u103 Z1796 103),(R Z6861 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2665,Z7801,Z2665,Z2665⟩,Z3689⟩,⟨⟨(R u15 Z768 15),(R Z5650 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2030,Z7019,Z2030,Z2030⟩,(R u113 Z2956 113),Z3874⟩⟩,⟨⟨⟨(R Z218 u21 21),(R (R Z4941 u86 86) u96 96),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u90 Z1316 90),Z6035,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2327,Z7255,Z2327,Z2327⟩,(R u63 Z3237 63)⟩,⟨⟨(R u90 Z488 90),(R (R Z5145 u96 96) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1510,(R Z6739 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z7695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨Z690,(R Z5361 u86 86),Z690,Z690⟩,⟨Z1837,Z6889,Z1837,Z1837⟩,⟨(R Z2699 u120 120),(R (R Z7835 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3733⟩,⟨⟨(R u90 Z904 90),(R (R Z5723 u96 96) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u103 Z2063 103),Z7098,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u63 Z3037 63),Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4827 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z998 83),(R Z5776 u120 120),(R u83 Z998 83),(R u83 Z998 83)⟩,⟨Z2130,Z7143,Z2130,Z2130⟩,Z3115⟩,⟨⟨(R Z295 u102 102),(R Z5008 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,(R (R Z6473 u44 44) u108 108),Z1370,Z1370⟩,⟨Z2365,(R (R Z7573 u44 44) u108 108),Z2365,Z2365⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5197 u86 86) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6819 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z7746,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨Z719,(R (R Z5388 u86 86) u102 102),Z719,Z719⟩,⟨(R u103 Z1912 103),Z6972,(R u103 Z1912 103),(R u103 Z1912 103)⟩,Z2775,Z3791⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4870 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R Z5807 u102 102),Z1093,Z1093⟩,⟨(R Z2158 u44 44),(R (R (R Z7166 u44 44) u108 108) u122 122),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R (R Z402 u68 68) u71 71) u88 88),(R Z5054 u120 120),(R (R (R Z402 u68 68) u71 71) u88 88),(R (R (R Z402 u68 68) u71 71) u88 88)⟩,⟨Z1413,Z6663,Z1413,Z1413⟩,⟨(R Z2396 u102 102),Z7646,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3352⟩,⟨⟨Z594,(R (R Z5265 u96 96) u120 120),Z594,Z594⟩,⟨(R Z1759 u102 102),(R Z6842 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 (R u83 Z2624 83) 113),(R Z7767 u122 122),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3641⟩,⟨⟨(R u79 Z747 79),(R Z5598 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1938,(R (R Z6996 u44 44) u108 108),Z1938,Z1938⟩,(R u24 Z2875 24),Z3845⟩⟩,⟨⟨⟨Z148,Z4908,Z148,Z148⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5863 u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2231,Z7239,Z2231,Z2231⟩,Z3213⟩,⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1481 85),(R Z6723 u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2496,(R (R Z7678 u44 44) u108 108),Z2496,Z2496⟩,Z3420⟩,⟨⟨(R u79 Z657 79),(R Z5347 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u103 Z1808 103),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2671,(R (R (R Z7811 u44 44) u108 108) u122 122),Z2671,Z2671⟩,Z3694⟩,⟨⟨(R u79 Z789 79),(R Z5661 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2044,(R (R Z7028 u44 44) u108 108),Z2044,Z2044⟩,Z2977,Z3882⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z4946 u86 86),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u90 Z1322 90),Z6091,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2344 u111 111),Z7263,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u90 Z497 90),(R Z5154 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1520,(R Z6746 u68 68),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3533⟩,⟨⟨Z695,(R (R Z5366 u86 86) u96 96),Z695,Z695⟩,⟨Z1845,Z6893,Z1845,Z1845⟩,⟨(R u113 Z2731 113),(R (R Z7844 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3743⟩,⟨⟨(R u87 (R u83 Z949 83) 87),(R Z5736 u96 96),(R u87 (R u83 Z949 83) 87),(R u87 (R u83 Z949 83) 87)⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,(R u127 Z3051 127),(R Z4757 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5785,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2135,Z7150,Z2135,Z2135⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5017,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u83 Z1382 83),(R (R Z6551 u44 44) u108 108),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2369,(R (R Z7600 u44 44) u108 108),Z2369,Z2369⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z557 79),(R Z5202 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6827 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z7752,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3613⟩,⟨⟨Z723,(R Z5401 u86 86),Z723,Z723⟩,⟨Z1926,(R (R Z6977 u44 44) u108 108),Z1926,Z1926⟩,Z2779,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u21 21),(R (R Z5814 u102 102) u120 120),(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2180,(R Z7172 u122 122),Z2180,Z2180⟩,Z3177⟩,⟨⟨(R u1 Z411 1),Z5063,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1424 90),(R (R Z6683 u44 44) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2400 u102 102),(R Z7651 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3365⟩,⟨⟨(R Z614 u108 108),(R Z5274 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1763 u102 102),(R Z6846 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2647,(R (R Z7782 u44 44) u108 108),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u15 Z760 15),(R (R Z5605 u96 96) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R (R Z7004 u44 44) u108 108),Z1942,Z1942⟩,Z2912,Z3854⟩⟩,⟨⟨⟨Z161,Z4919,Z161,Z161⟩,⟨(R Z1259 u26 26),(R Z5955 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7246,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3223⟩,⟨⟨Z459,Z5131,Z459,Z459⟩,⟨(R u85 Z1493 85),(R Z6727 u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2504 u111 111),Z7683,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3452⟩,⟨⟨Z669,(R Z5351 u86 86),Z669,Z669⟩,⟨Z1821,(R (R (R Z6876 u44 44) u68 68) u108 108),Z1821,Z1821⟩,⟨Z2688,(R (R Z7823 u44 44) u108 108),Z2688,Z2688⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5710 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2048,Z7032,Z2048,Z2048⟩,(R Z2988 u26 26),(R Z4311 u86 86)⟩⟩,⟨⟨⟨Z251,(R Z4950 u86 86),Z251,Z251⟩,⟨(R u90 Z1331 90),Z6123,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2351,(R (R Z7273 u44 44) u108 108),Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨(R u90 Z504 90),(R Z5161 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1532 90),(R Z6754 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2535 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3557⟩,⟨⟨Z704,(R (R Z5371 u86 86) u96 96),Z704,Z704⟩,⟨(R Z1865 u108 108),Z6899,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 (R u85 Z2744 85) 113),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3756⟩,⟨⟨(R u87 (R u83 Z962 83) 87),(R Z5748 u96 96),(R u87 (R u83 Z962 83) 87),(R u87 (R u83 Z962 83) 87)⟩,⟨Z2107,Z7116,Z2107,Z2107⟩,(R u127 Z3062 127),(R Z4773 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4789 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z983 24),(R Z5755 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2115,Z7131,Z2115,Z2115⟩,Z3082⟩,⟨⟨Z267,(R Z4988 u120 120),Z267,Z267⟩,⟨(R (R u90 Z1340 90) u122 122),Z6203,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2358,(R (R Z7284 u44 44) u108 108),Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z519 15),Z5177,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6761 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z7734,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3574⟩,⟨⟨Z711,(R (R Z5379 u86 86) u120 120),Z711,Z711⟩,⟨(R (R Z1870 u68 68) u108 108),Z6910,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2761,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4856 u96 96) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u86 86),(R (R Z5799 u102 102) u120 120),(R (R u85 (R Z1074 u81 81) 85) u86 86),(R (R u85 (R Z1074 u81 81) 85) u86 86)⟩,⟨Z2144,(R (R Z7158 u44 44) u108 108),Z2144,Z2144⟩,(R u63 Z3128 63)⟩,⟨⟨Z366,(R Z5027 u102 102),Z366,Z366⟩,⟨Z1400,(R (R Z6611 u44 44) u108 108),Z1400,Z1400⟩,⟨Z2381,(R (R Z7623 u44 44) u108 108),Z2381,Z2381⟩,Z3323⟩,⟨⟨Z576,(R Z5236 u96 96),Z576,Z576⟩,⟨Z1735,(R Z6835 u68 68),Z1735,Z1735⟩,⟨Z2594,(R (R Z7760 u44 44) u108 108),Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u15 Z732 15),(R (R Z5409 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1931,Z6982,Z1931,Z1931⟩,(R (R Z2804 u86 86) u102 102),Z3817⟩⟩,⟨⟨⟨Z88,Z4892,Z88,Z88⟩,⟨(R u24 Z1197 24),Z5849,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7227,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3195⟩,⟨⟨Z429,(R (R Z5079 u86 86) u102 102),Z429,Z429⟩,⟨(R Z1445 u96 96),Z6703,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2475 u44 44),(R (R Z7662 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3405⟩,⟨⟨(R u15 Z622 15),(R Z5311 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1787 u39 39),(R Z6853 u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2656,Z7792,Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u15 Z765 15),(R Z5623 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119),Z7014,(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2027 u71 71) 103) u111 111) u119 119)⟩,(R u113 Z2952 113),Z3864⟩⟩,⟨⟨⟨Z167,Z4935,Z167,Z167⟩,⟨Z1273,(R (R (R Z6011 u44 44) u68 68) u108 108),Z1273,Z1273⟩,⟨Z2318,(R (R Z7252 u44 44) u108 108),Z2318,Z2318⟩,(R Z3229 u122 122)⟩,⟨⟨(R Z484 u26 26),(R (R Z5139 u96 96) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,(R Z6736 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z7690,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨Z685,(R Z5358 u86 86),Z685,Z685⟩,⟨Z1830,(R (R Z6883 u68 68) u122 122),Z1830,Z1830⟩,⟨(R Z2696 u120 120),Z7830,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3716⟩,⟨⟨Z887,(R (R Z5718 u96 96) u102 102),Z887,Z887⟩,⟨(R Z2053 u39 39),Z7051,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u63 Z3024 63),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4796 u86 86) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z988 24),(R Z5760 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2122,(R Z7136 u122 122),Z2122,Z2122⟩,(R Z3096 u44 44)⟩,⟨⟨Z275,(R Z5002 u96 96),Z275,Z275⟩,⟨(R Z1366 u19 19),Z6223,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2362,Z7290,Z2362,Z2362⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z543 79),Z5189,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1629,(R (R (R Z6813 u44 44) u68 68) u108 108),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨Z716,(R (R Z5384 u86 86) u102 102),Z716,Z716⟩,⟨(R Z1894 u39 39),Z6961,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2769,Z3771⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1090 24),(R (R Z5804 u102 102) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2154,(R (R Z7163 u44 44) u108 108),Z2154,Z2154⟩,(R u127 Z3153 127)⟩,⟨⟨Z394,Z5040,Z394,Z394⟩,⟨Z1404,(R (R Z6635 u44 44) u108 108),Z1404,Z1404⟩,⟨Z2390,(R (R Z7638 u44 44) u108 108),Z2390,Z2390⟩,Z3327⟩,⟨⟨(R Z589 u44 44),(R (R Z5259 u96 96) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1753,(R Z6839 u68 68),Z1753,Z1753⟩,⟨(R Z2619 u19 19),Z7764,(R Z2619 u19 19),(R Z2619 u19 19)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),(R (R Z5415 u86 86) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1935,Z6990,Z1935,Z1935⟩,(R u24 Z2863 24),Z3830⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4901 u120 120),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u24 Z1201 24),Z5859,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2214 u44 44),Z7235,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3203⟩,⟨⟨(R u65 Z441 65),(R Z5086 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u21 21),(R Z6720 u68 68),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R Z2479 u44 44),Z7671,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3415⟩,⟨⟨(R u79 Z647 79),(R (R Z5343 u86 86) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u103 Z1797 103),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,(R (R Z7808 u44 44) u108 108),Z2666,Z2666⟩,Z3690⟩,⟨⟨(R u79 Z785 79),(R Z5653 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2041,Z7020,Z2041,Z2041⟩,(R u113 Z2958 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4942 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1317 90),Z6071,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2328,(R Z7256 u122 122),Z2328,Z2328⟩,(R u63 Z3238 63)⟩,⟨⟨(R u90 Z491 90),(R Z5146 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1514,(R Z6740 u68 68),Z1514,Z1514⟩,⟨(R u113 Z2525 113),(R Z7696 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨Z691,(R Z5362 u86 86),Z691,Z691⟩,⟨(R Z1839 u44 44),Z6890,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2700,(R (R (R Z7836 u44 44) u108 108) u122 122),Z2700,Z2700⟩,Z3735⟩,⟨⟨(R u90 Z905 90),(R Z5732 u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u103 Z2065 103),Z7099,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u127 Z3045 127),(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4835 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1000 83),Z5779,(R u83 Z1000 83),(R u83 Z1000 83)⟩,⟨Z2131,(R Z7144 u122 122),Z2131,Z2131⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5009 u96 96) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u83 Z1375 83),(R (R Z6475 u44 44) u108 108),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2366,Z7578,Z2366,Z2366⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z551 79),(R Z5198 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6822 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3598⟩,⟨⟨Z720,(R (R Z5389 u86 86) u102 102),Z720,Z720⟩,⟨(R u103 Z1913 103),Z6973,(R u103 Z1913 103),(R u103 Z1913 103)⟩,Z2776,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4871 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1094,(R (R Z5808 u102 102) u120 120),Z1094,Z1094⟩,⟨Z2167,Z7167,Z2167,Z2167⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z403 u71 71) u88 88),(R Z5055 u120 120),(R (R Z403 u71 71) u88 88),(R (R Z403 u71 71) u88 88)⟩,⟨Z1414,Z6667,Z1414,Z1414⟩,⟨Z2397,(R (R Z7647 u44 44) u108 108),Z2397,Z2397⟩,Z3353⟩,⟨⟨Z603,(R Z5266 u96 96),Z603,Z603⟩,⟨(R Z1760 u102 102),(R (R (R Z6843 u44 44) u68 68) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2634 113),(R Z7768 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111),(R (R Z5599 u96 96) u102 102),(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111),(R (R (R u79 (R Z757 u71 71) 79) u95 95) u111 111)⟩,⟨Z1939,Z6997,Z1939,Z1939⟩,(R u24 Z2877 24),Z3847⟩⟩,⟨⟨⟨Z150,(R Z4910 u96 96),Z150,Z150⟩,⟨(R u24 Z1208 24),Z5864,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2235,Z7241,Z2235,Z2235⟩,Z3217⟩,⟨⟨(R u65 Z450 65),(R Z5127 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1482 85),(R Z6724 u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z7679 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3432⟩,⟨⟨(R u79 Z658 79),(R Z5348 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,(R Z6872 u68 68),Z1815,Z1815⟩,⟨Z2681,Z7812,Z2681,Z2681⟩,Z3696⟩,⟨⟨(R u79 Z791 79),(R Z5662 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2045,(R (R Z7029 u44 44) u108 108),Z2045,Z2045⟩,Z2982,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4947 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1325 90),Z6095,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2345 u111 111),(R (R Z7267 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u90 Z499 90),Z5156,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1523 u26 26),(R (R Z6747 u68 68) u122 122),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2530 113),Z7715,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3547⟩,⟨⟨Z696,(R (R Z5367 u86 86) u96 96),Z696,Z696⟩,⟨Z1847,Z6894,Z1847,Z1847⟩,⟨(R u113 Z2732 113),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3745⟩,⟨⟨(R u87 (R u83 Z950 83) 87),(R Z5737 u96 96),(R u87 (R u83 Z950 83) 87),(R u87 (R u83 Z950 83) 87)⟩,⟨Z2084,Z7108,Z2084,Z2084⟩,(R u127 Z3056 127),Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4849 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 (R u85 Z1063 85) 87),(R Z5786 u120 120),(R u87 (R u85 Z1063 85) 87),(R u87 (R u85 Z1063 85) 87)⟩,⟨Z2136,(R Z7151 u122 122),Z2136,Z2136⟩,(R Z3122 u108 108)⟩,⟨⟨Z353,(R Z5018 u120 120),Z353,Z353⟩,⟨(R u83 Z1387 83),Z6555,(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2375,(R (R Z7607 u44 44) u108 108),Z2375,Z2375⟩,Z3317⟩,⟨⟨Z562,(R Z5204 u86 86),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6829 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3614⟩,⟨⟨(R u15 Z726 15),(R Z5402 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,Z6978,Z1927,Z1927⟩,(R (R Z2800 u102 102) u120 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4886 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1193 24),Z5839,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7218,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3182⟩,⟨⟨(R u1 Z414 1),Z5069,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1434 90),(R (R (R Z6685 u44 44) u108 108) u122 122),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7653,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5282 u102 102) u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1765,(R (R Z6847 u68 68) u122 122),Z1765,Z1765⟩,⟨Z2652,(R (R Z7787 u44 44) u108 108),Z2652,Z2652⟩,Z3651⟩,⟨⟨(R u15 Z761 15),(R Z5606 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1943,Z7009,Z1943,Z1943⟩,(R u49 Z2917 49),Z3858⟩⟩,⟨⟨⟨Z163,Z4920,Z163,Z163⟩,⟨(R Z1260 u26 26),(R Z5959 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7247 u122 122),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3224 u122 122)⟩,⟨⟨Z472,(R Z5135 u120 120),Z472,Z472⟩,⟨(R Z1496 u95 95),(R Z6728 u68 68),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2505 u108 108) u111 111),(R Z7684 u122 122),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3454⟩,⟨⟨Z671,(R (R Z5352 u86 86) u96 96),Z671,Z671⟩,⟨Z1822,(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),Z1822,Z1822⟩,⟨Z2689,(R (R Z7824 u44 44) u108 108),Z2689,Z2689⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5713 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2049,Z7034,Z2049,Z2049⟩,(R Z2989 u26 26),(R Z4596 u102 102)⟩⟩,⟨⟨⟨Z256,(R Z4951 u86 86),Z256,Z256⟩,⟨(R (R u90 Z1336 90) u122 122),Z6135,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2352,Z7275,Z2352,Z2352⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127)⟩,⟨⟨(R u90 Z505 90),(R (R Z5162 u102 102) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1533 90),(R Z6755 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),(R (R Z7725 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3559⟩,⟨⟨Z705,(R (R Z5372 u86 86) u96 96),Z705,Z705⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6900 u122 122),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 (R u85 Z2745 85) 113),(R Z7852 u122 122),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3758⟩,⟨⟨(R u83 (R Z967 u81 81) 83),(R Z5749 u96 96),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2108,(R Z7117 u122 122),Z2108,Z2108⟩,(R u127 Z3063 127),(R Z4781 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4790 u86 86) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,(R Z5756 u102 102),Z984,Z984⟩,⟨Z2116,(R (R Z7132 u44 44) u108 108),Z2116,Z2116⟩,Z3086⟩,⟨⟨Z268,Z4989,Z268,Z268⟩,⟨(R Z1362 u19 19),Z6211,(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨Z2359,(R (R Z7285 u44 44) u108 108),Z2359,Z2359⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z525 15),Z5179,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6762 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z712,(R Z5380 u86 86),Z712,Z712⟩,⟨Z1880,(R (R Z6912 u44 44) u108 108),Z1880,Z1880⟩,Z2762,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4857 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1087 24),(R Z5801 u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2145,Z7159,Z2145,Z2145⟩,(R u63 Z3140 63)⟩,⟨⟨(R u24 Z369 24),(R Z5028 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1401,Z6615,Z1401,Z1401⟩,⟨Z2384,(R (R Z7624 u44 44) u108 108),Z2384,Z2384⟩,Z3324⟩,⟨⟨Z579,Z5241,Z579,Z579⟩,⟨Z1736,(R Z6836 u68 68),Z1736,Z1736⟩,⟨(R u49 Z2595 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩,⟨⟨(R u15 Z734 15),(R (R Z5412 u86 86) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1932,Z6984,Z1932,Z1932⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4893,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1198 24),Z5853,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2189,Z7229,Z2189,Z2189⟩,Z3196⟩,⟨⟨(R u65 Z434 65),(R Z5081 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z6713 u68 68),Z1447,Z1447⟩,⟨(R Z2476 u44 44),Z7665,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3408⟩,⟨⟨(R u15 Z634 15),(R Z5340 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u39 39),(R (R (R Z6858 u44 44) u68 68) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2658,(R (R Z7798 u44 44) u108 108),Z2658,Z2658⟩,Z3665⟩,⟨⟨(R u15 Z766 15),Z5636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119),(R (R Z7017 u44 44) u108 108),(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2028 u71 71) 103) u111 111) u119 119)⟩,(R u113 Z2953 113),Z3866⟩⟩,⟨⟨⟨Z194,(R Z4939 u86 86),Z194,Z194⟩,⟨(R Z1287 u81 81),(R Z6015 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,Z7253,Z2319,Z2319⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z485 u26 26),(R Z5141 u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1508,(R Z6737 u68 68),Z1508,Z1508⟩,⟨(R u49 Z2517 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3489⟩,⟨⟨Z688,(R Z5359 u86 86),Z688,Z688⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,⟨Z2697,(R (R Z7833 u44 44) u108 108),Z2697,Z2697⟩,Z3718⟩,⟨⟨(R Z888 u26 26),(R (R Z5721 u96 96) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2055 u39 39),(R Z7052 u122 122),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u63 Z3025 63),(R Z4740 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4797 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z989 24),(R Z5771 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2125,Z7139,Z2125,Z2125⟩,(R Z3097 u44 44)⟩,⟨⟨Z284,(R (R Z5003 u96 96) u102 102),Z284,Z284⟩,⟨(R Z1367 u19 19),Z6227,(R Z1367 u19 19),(R Z1367 u19 19)⟩,⟨Z2363,(R Z7291 u122 122),Z2363,Z2363⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z544 79),(R Z5195 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6814 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z7744,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3591⟩,⟨⟨Z717,(R (R Z5386 u86 86) u102 102),Z717,Z717⟩,⟨Z1896,Z6962,Z1896,Z1896⟩,Z2773,Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4865 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1091 24),(R Z5805 u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2155,(R (R Z7164 u44 44) u108 108),Z2155,Z2155⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R (R Z400 u68 68) u71 71) u88 88),Z5047,(R (R (R Z400 u68 68) u71 71) u88 88),(R (R (R Z400 u68 68) u71 71) u88 88)⟩,⟨Z1411,(R (R Z6655 u44 44) u108 108),Z1411,Z1411⟩,⟨Z2393,Z7644,Z2393,Z2393⟩,Z3328⟩,⟨⟨(R Z590 u44 44),(R Z5262 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1754,(R Z6840 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2622 113),(R Z7765 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),(R (R Z5416 u86 86) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1936,Z6993,Z1936,Z1936⟩,Z2871,Z3842⟩⟩,⟨⟨⟨Z146,(R Z4902 u120 120),Z146,Z146⟩,⟨(R u24 Z1202 24),(R Z5860 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2229,Z7236,Z2229,Z2229⟩,Z3211⟩,⟨⟨(R u65 Z446 65),(R Z5087 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1473 u21 21),(R Z6721 u68 68),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2494,(R (R Z7673 u44 44) u108 108),Z2494,Z2494⟩,Z3417⟩,⟨⟨(R u79 Z648 79),(R Z5345 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u103 Z1798 103),(R Z6866 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2667,(R (R Z7809 u44 44) u108 108),Z2667,Z2667⟩,Z3691⟩,⟨⟨(R u79 Z786 79),(R (R Z5654 u96 96) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2042,(R (R Z7022 u44 44) u108 108),Z2042,Z2042⟩,(R Z2961 u122 122),Z3879⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R (R Z4943 u86 86) u102 102),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u90 Z1319 90),Z6079,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2330,(R (R Z7260 u44 44) u108 108),Z2330,Z2330⟩,(R u63 Z3239 63)⟩,⟨⟨(R u90 Z495 90),(R Z5147 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1515,(R (R (R Z6743 u44 44) u68 68) u108 108),Z1515,Z1515⟩,⟨(R u113 Z2526 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨Z693,(R (R Z5363 u86 86) u96 96),Z693,Z693⟩,⟨(R Z1843 u44 44),Z6891,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2701 49),(R Z7839 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3739⟩,⟨⟨(R (R Z913 u81 81) u86 86),(R Z5734 u96 96),(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨Z2074,Z7100,Z2074,Z2074⟩,(R u127 Z3049 127),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4836,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 Z1005 83),(R Z5780 u120 120),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2133,(R (R Z7147 u44 44) u108 108),Z2133,Z2133⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5010 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u83 Z1376 83),Z6487,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2367,(R (R Z7583 u44 44) u108 108),Z2367,Z2367⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5199 u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z7750,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3602⟩,⟨⟨Z721,(R Z5399 u86 86),Z721,Z721⟩,⟨(R Z1922 u102 102),Z6974,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2777,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4872 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5811 u102 102) u120 120),Z1095,Z1095⟩,⟨Z2169,Z7168,Z2169,Z2169⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R (R Z404 u68 68) u71 71) u88 88),(R Z5057 u86 86),(R (R (R Z404 u68 68) u71 71) u88 88),(R (R (R Z404 u68 68) u71 71) u88 88)⟩,⟨(R u90 Z1422 90),(R (R Z6675 u44 44) u108 108),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2398 u102 102),Z7648,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3357⟩,⟨⟨(R Z612 u68 68),Z5270,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1761 u102 102),(R Z6844 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R (R Z7777 u44 44) u108 108),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3644⟩,⟨⟨Z758,(R Z5601 u96 96),Z758,Z758⟩,⟨Z1940,Z6998,Z1940,Z1940⟩,(R u24 Z2878 24),Z3848⟩⟩,⟨⟨⟨Z158,Z4916,Z158,Z158⟩,⟨Z1235,(R Z5870 u120 120),Z1235,Z1235⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7243 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3218⟩,⟨⟨(R u65 Z452 65),Z5128,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u85 Z1490 85),(R Z6725 u68 68),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2502 u108 108) u111 111),(R (R Z7680 u44 44) u108 108),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3434⟩,⟨⟨(R u79 Z659 79),(R (R Z5349 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,(R (R (R Z6874 u44 44) u68 68) u108 108),Z1818,Z1818⟩,⟨Z2682,Z7815,Z2682,Z2682⟩,Z3697⟩,⟨⟨(R u79 Z793 79),(R Z5663 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2046,(R (R (R Z7030 u44 44) u108 108) u122 122),Z2046,Z2046⟩,Z2986,Z4024⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z4948 u86 86),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u90 Z1326 90),Z6103,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2347 u111 111),Z7268,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z501 90),(R Z5158 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1525 u26 26),(R Z6752 u68 68),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2531 113),Z7716,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3551⟩,⟨⟨Z697,(R (R Z5369 u86 86) u96 96),Z697,Z697⟩,⟨Z1850,(R (R Z6896 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u113 (R u85 Z2733 85) 113),(R (R Z7846 u44 44) u108 108),(R u113 (R u85 Z2733 85) 113),(R u113 (R u85 Z2733 85) 113)⟩,Z3746⟩,⟨⟨(R u87 (R u83 Z960 83) 87),(R Z5738 u96 96),(R u87 (R u83 Z960 83) 87),(R u87 (R u83 Z960 83) 87)⟩,⟨Z2102,(R (R Z7113 u44 44) u108 108),Z2102,Z2102⟩,(R u127 Z3057 127),Z4766⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4850 u96 96) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u87 (R u85 Z1064 85) 87),(R Z5787 u120 120),(R u87 (R u85 Z1064 85) 87),(R u87 (R u85 Z1064 85) 87)⟩,⟨Z2141,(R (R Z7153 u44 44) u108 108),Z2141,Z2141⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u24 Z356 24),(R Z5024 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1390 u95 95),Z6579,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,Z7608,Z2377,Z2377⟩,Z3318⟩,⟨⟨Z565,(R (R Z5205 u86 86) u120 120),Z565,Z565⟩,⟨Z1712,(R Z6831 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2574 113),Z7755,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3616⟩,⟨⟨(R u15 Z727 15),(R Z5403 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,Z6979,Z1928,Z1928⟩,(R (R Z2801 u86 86) u120 120),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4889,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1194 24),(R Z5840 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7219,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3188⟩,⟨⟨(R u1 Z415 1),(R Z5075 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1435 90),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7655 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5284 u102 102),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1773,(R Z6848 u68 68),Z1773,Z1773⟩,⟨Z2653,(R (R Z7788 u44 44) u108 108),Z2653,Z2653⟩,Z3654⟩,⟨⟨(R u15 Z762 15),Z5613,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1944,(R (R Z7011 u44 44) u108 108),Z1944,Z1944⟩,(R u49 Z2920 49),Z3860⟩⟩,⟨⟨⟨Z164,(R Z4921 u86 86),Z164,Z164⟩,⟨(R u90 Z1262 90),(R Z5963 u68 68),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2241 u111 111),Z7248,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3225 u122 122)⟩,⟨⟨(R Z480 u26 26),Z5136,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1500,(R Z6729 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z7685,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3456⟩,⟨⟨Z676,(R Z5353 u86 86),Z676,Z676⟩,⟨Z1824,(R Z6879 u68 68),Z1824,Z1824⟩,⟨Z2693,(R (R Z7825 u44 44) u108 108),Z2693,Z2693⟩,Z3704⟩,⟨⟨Z864,(R (R Z5714 u96 96) u120 120),Z864,Z864⟩,⟨Z2050,Z7042,Z2050,Z2050⟩,(R Z2990 u26 26),(R (R Z4611 u102 102) u120 120)⟩⟩,⟨⟨⟨Z261,(R Z4980 u96 96),Z261,Z261⟩,⟨(R (R u90 Z1337 90) u122 122),Z6139,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2355,Z7276,Z2355,Z2355⟩,Z3264⟩,⟨⟨Z507,(R Z5164 u102 102),Z507,Z507⟩,⟨Z1536,(R Z6756 u68 68),Z1536,Z1536⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7726 u44 44) u108 108) u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3560⟩,⟨⟨Z706,(R (R Z5373 u86 86) u102 102),Z706,Z706⟩,⟨(R Z1867 u68 68),Z6905,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2753,Z3759⟩,⟨⟨Z970,(R (R Z5750 u96 96) u120 120),Z970,Z970⟩,⟨Z2109,(R (R Z7123 u44 44) u108 108),Z2109,Z2109⟩,Z3068,(R Z4786 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23431 ok23431)
