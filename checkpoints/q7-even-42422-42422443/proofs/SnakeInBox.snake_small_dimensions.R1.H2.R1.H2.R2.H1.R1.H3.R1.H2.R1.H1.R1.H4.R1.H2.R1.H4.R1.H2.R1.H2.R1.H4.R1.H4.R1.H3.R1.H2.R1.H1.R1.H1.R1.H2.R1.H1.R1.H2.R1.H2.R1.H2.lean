import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s15071 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 860285396503117862) (lf 90119) (lf 90119)) (node (lf 1531963) (lf 97863514603568) (lf 1531963) (lf 1531963)) (lf 13724918087124272185396) (lf 1134992876326191132)) (node (node (lf 14026940553) (lf 936852082962071612) (lf 14026940553) (lf 14026940553)) (node (lf 117661570228358) (lf 101162318069816) (lf 117661570228358) (lf 117661570228358)) (lf 3293449) (lf 14630469676)) (node (node (lf 121508719730837) (lf 6936642379230459625480) (lf 121508719730837) (lf 121508719730837)) (lf 46734814781461) (lf 3211625) (lf 16107044916)) (node (node (lf 131403384971431) (lf 846758098370002964) (lf 131403384971431) (lf 131403384971431)) (lf 139103053766813) (lf 136347495268376) (lf 138552693194836))) (node (node (node (lf 4764917767) (lf 860285396771553322) (lf 4764917767) (lf 4764917767)) (node (lf 35738222026781) (lf 103361072824368) (lf 35738222026781) (lf 35738222026781)) (lf 2039992) (lf 1134992876326354972)) (node (node (lf 1220629) (lf 122610311200836) (lf 1220629) (lf 1220629)) (node (lf 7315628101) (lf 103361072889916) (lf 7315628101) (lf 7315628101)) (lf 3162411) (lf 1117015860944044076)) (node (node (lf 1826967) (lf 74774038839304) (lf 1826967) (lf 1826967)) (lf 14765695124) (lf 3391869) (lf 131953610063926)) (node (node (lf 62125695672337) (lf 936830094138802196) (lf 62125695672337) (lf 62125695672337)) (lf 1827031) (lf 136347495333912) (lf 8855446078252865290324))) (node (node (node (lf 1400971) (lf 7248273456) (lf 1400971) (lf 1400971)) (node (lf 68723570745373) (lf 990906273405468720) (lf 68723570745373) (lf 68723570745373)) (lf 139105067049149) (lf 954858784151683116)) (node (node (lf 12282159239) (lf 990902975072010314) (lf 12282159239) (lf 12282159239)) (node (lf 7584096337) (lf 114356457701444) (lf 7584096337) (lf 7584096337)) (lf 3440961) (lf 116559910174766)) (node (node (lf 319523) (lf 74774039298056) (lf 319523) (lf 319523)) (lf 1549304248956272724) (lf 1080943082922672144) (lf 14362001472)) (node (node (lf 33538661834773) (lf 8117414160427787976742) (lf 33538661834773) (lf 33538661834773)) (lf 197920146980969) (lf 136347495432216) (lf 666607518017028104))) (node (node (node (lf 5301985295) (lf 860290895269298232) (lf 5301985295) (lf 5301985295)) (node (lf 96718788228421268288241712) (lf 97864320057394) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1126035162746568894) (lf 12482723884)) (node (node (lf 14698373275) (lf 115456506323026) (lf 14698373275) (lf 14698373275)) (lf 102157552558725185994768402) (lf 3162451) (lf 1135007169977434164)) (node (node (lf 32438747504683) (lf 909808493555744788) (lf 32438747504683) (lf 32438747504683)) (lf 8389369947) (lf 85765396856856) (lf 1117012562409111616)) (node (node (lf 9076653869361651925142) (lf 801734199945347114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129722695761) (lf 1008923970718318616) (lf 122604674252808)))) (node (node (node (node (lf 1138823) (lf 122606687125542) (lf 1138823) (lf 1138823)) (node (lf 103916399648923) (lf 891813885987192880) (lf 103916399648923) (lf 103916399648923)) (lf 16712130743) (lf 954848888547082268)) (node (node (lf 3422724115) (lf 122608163848252) (lf 3422724115) (lf 3422724115)) (node (lf 13826089098) (lf 909828286778523704) (lf 13826089098) (lf 13826089098)) (lf 3522833) (lf 16912449580)) (node (node (lf 221199) (lf 666607519426314248) (lf 221199) (lf 221199)) (lf 6241820693) (lf 3408241) (lf 1135023662652096564)) (node (node (lf 1071961176664260774) (lf 846758100785922068) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 139103053717661) (lf 11677319192) (lf 136353804124246))) (node (node (node (lf 13355786375) (lf 990896932791222314) (lf 13355786375) (lf 13355786375)) (node (lf 68723570860085) (lf 111055641018416) (lf 68723570860085) (lf 68723570860085)) (lf 8255135803) (lf 123155772080156)) (node (node (lf 46732801187861) (lf 7248535620) (lf 46732801187861) (lf 46732801187861)) (node (lf 131405666967755) (lf 7674755365147364638780) (lf 131405666967755) (lf 131405666967755)) (lf 3408175) (lf 1135043453861691436)) (node (node (lf 2214830105) (lf 846751501300236296) (lf 2214830105) (lf 2214830105)) (lf 1108007568553951382) (lf 14362001443) (lf 12482773050)) (node (node (lf 32439284441139) (lf 990873289667346452) (lf 32439284441139) (lf 32439284441139)) (lf 123709890896033) (lf 954863182198259736) (lf 8855446079352376918102))) (node (node (node (lf 13624369291) (lf 7785406512) (lf 13624369291) (lf 13624369291)) (node (lf 138551150198940) (lf 115456506216496) (lf 138551150198940) (lf 138551150198940)) (lf 16980345020) (lf 1135002771930857516)) (node (node (lf 31337759285257) (lf 122609103372362) (lf 31337759285257) (lf 31337759285257)) (node (lf 12396716473473078771728) (lf 120954064437316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3547567) (lf 138550143057966)) (node (node (lf 10847144907794593103878) (lf 747678906567671828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 104576584825608357357895706) (lf 95667175669776) (lf 16912449600)) (node (node (lf 64325524332597) (lf 91267250290726) (lf 64325524332597) (lf 64325524332597)) (lf 68727060930605) (lf 15033171992) (lf 860288693024784392))) (node (node (node (lf 13892722831) (lf 891817741928415288) (lf 13892722831) (lf 13892722831)) (node (lf 565315) (lf 936846586813218866) (lf 565315) (lf 565315)) (lf 8658034785) (lf 1135009369000722476)) (node (node (lf 85837127663781805736280084) (lf 120953527591004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 981902380739747986) (lf 3490139) (lf 1080966172666970164)) (node (node (lf 102266259726474) (lf 81371108605972) (lf 102266259726474) (lf 102266259726474)) (lf 8389402717) (lf 1008892084880637976) (lf 1135030259721961536)) (node (node (lf 35737953558581) (lf 8117414162626811232298) (lf 35737953558581) (lf 35737953558581)) (lf 62129454063665) (lf 1080987063388209176) (lf 81370236354580)))) (node (node (node (node (lf 1409359877) (lf 1004423674323501094) (lf 1409359877) (lf 1409359877)) (node (lf 7010609527555859234970) (lf 101162049536048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 66528306077753) (lf 102265050841116)) (node (node (lf 12013707411) (lf 111057050353732) (lf 12013707411) (lf 12013707411)) (node (lf 6241787979) (lf 945857084602859576) (lf 6241787979) (lf 6241787979)) (lf 3440925) (lf 1135023662652096556)) (node (node (lf 1319055) (lf 765686710691774472) (lf 1319055) (lf 1319055)) (lf 64327672045637) (lf 3539313) (lf 1135030259721961524)) (node (node (lf 35737416622125) (lf 990873288056537108) (lf 35737416622125) (lf 35737416622125)) (lf 1135030266232471708) (lf 1135002771930857496) (lf 136354475212896))) (node (node (node (lf 1122313) (lf 105015708942384) (lf 1122313) (lf 1122313)) (node (lf 35738221977629) (lf 7248314416) (lf 35738221977629) (lf 35738221977629)) (lf 2072701) (lf 9298113862040845713436)) (node (node (lf 117108525670547) (lf 1004417079401119814) (lf 117108525670547) (lf 117108525670547)) (node (lf 8191291231262545068174) (lf 936852083566051388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3309875) (lf 1008901980485484590)) (node (node (lf 4362346521) (lf 936823494653018120) (lf 4362346521) (lf 4362346521)) (lf 5839167513) (lf 1008885487810838544) (lf 116560715481146)) (node (node (lf 102266796662930) (lf 765703203366191142) (lf 102266796662930) (lf 102266796662930)) (lf 123709957996704) (lf 1135009369000722456) (lf 9298239996915272777818))) (node (node (node (lf 10470162570) (lf 105015306387506) (lf 10470162570) (lf 10470162570)) (node (lf 516155) (lf 7785480240) (lf 516155) (lf 516155)) (lf 2056431) (lf 426028)) (node (node (lf 6107144219) (lf 1004418179583852624) (lf 6107144219) (lf 6107144219)) (node (lf 132506252353681) (lf 111058459918410) (lf 132506252353681) (lf 132506252353681)) (lf 3342661) (lf 9150593962542034059310)) (node (node (lf 12282290311) (lf 747678909788897300) (lf 12282290311) (lf 12282290311)) (lf 9224371956933029675162) (lf 9297996761853464100880) (lf 1117009263874179136)) (node (node (lf 11363716799950966136852) (lf 990883184735125542) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 7584211023) (lf 981897974504865816) (lf 1004411577682149384))) (node (node (node (lf 7600842263877932630150) (lf 1004423675531460664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12027736550504854511682) (lf 97864320385074) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8657838145) (lf 117653516058668)) (node (node (lf 10537361557) (lf 7248609375) (lf 10537361557) (lf 10537361557)) (lf 1744981) (lf 3408225) (lf 123151745286196)) (node (node (lf 33538393350187) (lf 6936804515414115024916) (lf 33538393350187) (lf 33538393350187)) (lf 68725718556701) (lf 3490021400) (lf 116562057658446)) (node (node (lf 66524816023607) (lf 93466273546282) (lf 66524816023607) (lf 66524816023607)) (lf 1974480) (lf 1135039055815114776) (lf 990873288258060308)))) (node (node (node (node (lf 1006706695) (lf 105014501474342) (lf 1006706695) (lf 1006706695)) (node (lf 9224227823600260169882) (lf 891816085010481200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2040054) (lf 954848888547180572)) (node (node (lf 12013756563) (lf 115461539381316) (lf 12013756563) (lf 12013756563)) (node (lf 7315628107) (lf 101162855268408) (lf 7315628107) (lf 7315628107)) (lf 3490079) (lf 1008926169741606956)) (node (node (lf 1564827) (lf 74771354484744) (lf 1564827) (lf 1564827)) (lf 121510330785941) (lf 3252619) (lf 1008906378532094006)) (node (node (lf 62126769446959) (lf 909808495569223700) (lf 62126769446959) (lf 62126769446959)) (lf 778327) (lf 116553870114840) (lf 8043735292514105196622))) (node (node (node (lf 9664798854) (lf 6375899184) (lf 9664798854) (lf 9664798854)) (node (lf 68723839311901) (lf 108858899480624) (lf 68723839311901) (lf 68723839311901)) (lf 68726792364093) (lf 819750793317302316)) (node (node (lf 14228357269) (lf 108859436556358) (lf 14228357269) (lf 14228357269)) (node (lf 6510223439) (lf 990895279363031100) (lf 6510223439) (lf 6510223439)) (lf 3391803) (lf 1008901980485582894)) (node (node (lf 6510092321) (lf 909801898767892488) (lf 6510092321) (lf 6510092321)) (lf 8120967253) (lf 79169132527632) (lf 9298167921729048674362)) (node (node (lf 102266796662930) (lf 801732000385220646) (lf 102266796662930) (lf 102266796662930)) (lf 6912794663) (lf 117653516058648) (lf 9298276029010826690656))) (node (node (node (lf 3154255887) (lf 105015306682418) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 828760195756130354) (lf 1564855) (lf 1564855)) (lf 2023647) (lf 138546787024940)) (node (node (lf 12550643867) (lf 114356994695248) (lf 12550643867) (lf 12550643867)) (node (lf 1080987069898670224) (lf 115456506396754) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3408207) (lf 12214255668)) (node (node (lf 1368201) (lf 828743699055116308) (lf 1368201) (lf 1368201)) (lf 6510321755) (lf 113259361976336) (lf 1117010363385823296)) (node (node (lf 135802102669491) (lf 936842186350526506) (lf 135802102669491) (lf 135802102669491)) (lf 16175194287) (lf 1008922871206674456) (lf 1004423672310235144))) (node (node (node (lf 10035389090458612408334) (lf 122607895478328) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 14362984647) (lf 909828284765208632) (lf 14362984647) (lf 14362984647)) (lf 3285391) (lf 138546787123244)) (node (node (lf 12684894365) (lf 7785513055) (lf 12684894365) (lf 12684894365)) (lf 51132995625029) (lf 3539297) (lf 13825065012)) (node (node (lf 1351112876781576234) (lf 8117396136133673811988) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 139103322218715) (lf 116553870049304) (lf 117661971955796)) (node (node (lf 66524279119897) (lf 828760191729549360) (lf 66524279119897) (lf 66524279119897)) (lf 68727597867093) (lf 85766202294300) (lf 122605479493652))))) (node (node (node (node (node (lf 155655) (lf 1004400584578973734) (lf 155655) (lf 155655)) (node (lf 33539064487979) (lf 97864319909936) (lf 33539064487979) (lf 33539064487979)) (lf 13724936101522781667380) (lf 6862972507520915324956)) (node (node (lf 14027071633) (lf 1004418178241675324) (lf 14027071633) (lf 14027071633)) (node (lf 6107553867) (lf 101162854940728) (lf 6107553867) (lf 6107553867)) (lf 3326217) (lf 15033172012)) (node (node (lf 14832607389) (lf 666607516205088776) (lf 14832607389) (lf 14832607389)) (lf 64327135158293) (lf 3309929) (lf 16643981364)) (node (node (lf 131403384971407) (lf 7453331363877431509012) (lf 131403384971407) (lf 131403384971407)) (lf 139103322218709) (lf 138546786959384) (lf 119861129461846))) (node (node (node (lf 4765048839) (lf 860290894329774122) (lf 4765048839) (lf 4765048839)) (node (lf 68723839311931) (lf 103361341259824) (lf 68723839311931) (lf 68723839311931)) (lf 2056315) (lf 113260167282716)) (node (node (lf 29139004497941) (lf 6980100164) (lf 29139004497941) (lf 29139004497941)) (node (lf 61028331806791) (lf 103361341325372) (lf 61028331806791) (lf 61028331806791)) (lf 3195179) (lf 1135030259721961516)) (node (node (lf 1826959) (lf 74774575710216) (lf 1826959) (lf 1826959)) (lf 1761367) (lf 3416479) (lf 7822347328837284118582)) (node (node (lf 62126769446929) (lf 8117513229723985657876) (lf 62126769446929) (lf 62126769446929)) (lf 1827023) (lf 138546787024920) (lf 9150593983432754987092))) (node (node (node (lf 1663115) (lf 12818677808) (lf 1663115) (lf 1663115)) (node (lf 139100906021021) (lf 114356189265968) (lf 139100906021021) (lf 139100906021021)) (lf 16980590812) (lf 1008901980485435436)) (node (node (lf 14429642887) (lf 1004423676739420234) (lf 14429642887) (lf 14429642887)) (node (lf 6510223377) (lf 990907372917112900) (lf 6510223377) (lf 6510223377)) (lf 3473729) (lf 123156980039726)) (node (node (lf 352291) (lf 74774576168968) (lf 352291) (lf 352291)) (lf 1549291054145634328) (lf 1116971880478507024) (lf 15033172032)) (node (node (lf 64325524299827) (lf 846767996659007526) (lf 64325524299827) (lf 64325524299827)) (lf 7315742763) (lf 138546787123224) (lf 1004393985495842824))) (node (node (node (lf 9731956875) (lf 105015709040696) (lf 9731956875) (lf 9731956875)) (node (lf 96718788228421268288241696) (lf 909824988512075826) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8658067569) (lf 954865381221548076)) (node (node (lf 1286173) (lf 122609640308818) (lf 1286173) (lf 1286173)) (lf 102158438002440724053245970) (lf 3195219) (lf 102258876825652)) (node (node (lf 90068884478223274941366282) (lf 936830091722620948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6241869853) (lf 85766202163224) (lf 1135026961187029056)) (node (node (lf 9076653869361651826838) (lf 846770192997908522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129722695729) (lf 1080981565829988376) (lf 860278798225293332)))) (node (node (node (node (lf 1204359) (lf 1004411579695415334) (lf 1204359) (lf 1204359)) (node (lf 138001394393267) (lf 909828284765110320) (lf 138001394393267) (lf 138001394393267)) (lf 16577650871) (lf 1080949679992504348)) (node (node (lf 5570207763) (lf 122608163913788) (lf 5570207763) (lf 5570207763)) (node (lf 14631395466) (lf 909828287046959160) (lf 14631395466) (lf 14631395466)) (lf 3293461) (lf 1008919572671741996)) (node (node (lf 86441664369572614215221262) (lf 6936723444023752441864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7852433477) (lf 3457393) (lf 1008923970718318644)) (node (node (lf 1071961176664260750) (lf 846758101054357524) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1135030266232520916) (lf 963865983540641816) (lf 123159932829786))) (node (node (node (lf 11208351879) (lf 105014769909802) (lf 11208351879) (lf 11208351879)) (node (lf 33539064438813) (lf 114354578554928) (lf 33539064438813) (lf 33539064438813)) (lf 16980599003) (lf 131951865233436)) (node (node (lf 83418980732527781374738436) (lf 12818743364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 114912858300559) (lf 8117477222917199183932) (lf 114912858300559) (lf 114912858300559)) (lf 3244337) (lf 95661807009838)) (node (node (lf 2214830097) (lf 8117414143935113560072) (lf 2214830097) (lf 2214830097)) (lf 1108007568553853078) (lf 702640708586242064) (lf 954865381221597242)) (node (node (lf 92487031301390908245950482) (lf 81371109064724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 123709958095056) (lf 1008906378532012056) (lf 9150593984532266614870))) (node (node (node (lf 13624500363) (lf 14966226992) (lf 13624500363) (lf 13624500363)) (node (lf 138551150198940) (lf 120953527566384) (lf 138551150198940) (lf 138551150198940)) (lf 1007727) (lf 100059182432300)) (node (node (lf 1677893641) (lf 111058459811914) (lf 1677893641) (lf 1677893641)) (node (lf 132506252353743) (lf 7248609348) (lf 132506252353743) (lf 132506252353743)) (lf 3178821) (lf 8265105211006091182126)) (node (node (lf 10847144912192639614982) (lf 7674593213570546450452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121510733439179) (lf 8855220860888101011472) (lf 1008919572671742016)) (node (node (lf 64325255864341) (lf 909818391442309158) (lf 64325255864341) (lf 64325255864341)) (lf 7584194605) (lf 16107044888) (lf 860290892048072712))) (node (node (node (lf 11745222795) (lf 1004411580903374904) (lf 11745222795) (lf 11745222795)) (node (lf 581699) (lf 990889782341763122) (lf 581699) (lf 581699)) (lf 8658034753) (lf 524332)) (node (node (lf 10478164998020239958042) (lf 122610311331932) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 117661972979858) (lf 3178845) (lf 1135009369000722484)) (node (node (lf 12483674283) (lf 81371645476884) (lf 12483674283) (lf 12483674283)) (lf 6510321693) (lf 1080949679992307736) (lf 1117024657037197376)) (node (node (lf 31339772813337) (lf 846770195413827626) (lf 31339772813337) (lf 31339772813337)) (lf 111225898279995991998988336) (lf 1117015860944044056) (lf 122605479165972)))) (node (node (node (node (lf 4630585349) (lf 105014501376038) (lf 4630585349) (lf 4630585349)) (node (lf 9224227824150620029098) (lf 101162317971504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8121131065) (lf 8264979100320919928860)) (node (node (lf 14161191059) (lf 122609103093828) (lf 14161191059) (lf 14161191059)) (node (lf 7315529803) (lf 990893080339775544) (lf 7315529803) (lf 7315529803)) (lf 3490077) (lf 1008923970718318636)) (node (node (lf 1564833) (lf 801715503818473480) (lf 1564833) (lf 1564833)) (lf 51132995510293) (lf 3178869) (lf 1135039055815114804)) (node (node (lf 26941189365777) (lf 81370840334356) (lf 26941189365777) (lf 26941189365777)) (lf 1826911) (lf 100059182432280) (lf 136355548954736))) (node (node (node (lf 1188959098322862084) (lf 122607894986800) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 68723839311925) (lf 7785185328) (lf 68723839311925) (lf 68723839311925)) (lf 68727329366109) (lf 8855446047466539712540)) (node (node (lf 10470203538) (lf 990900776048754758) (lf 10470203538) (lf 10470203538)) (node (lf 8781650092566125297806) (lf 936852083834486844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3424565) (lf 1135002771930906670)) (node (node (lf 6509830169) (lf 945830694041976840) (lf 6509830169) (lf 6509830169)) (lf 8120967255) (lf 1080943082922508304) (lf 131953878499386)) (node (node (lf 12483739827) (lf 846767993437683750) (lf 12483739827) (lf 12483739827)) (lf 13060808272824844697634) (lf 524312) (lf 9298276025712291807322))) (node (node (node (lf 1179786) (lf 122607492431922) (lf 1179786) (lf 1179786)) (node (lf 516151) (lf 7785513008) (lf 516151) (lf 516151)) (lf 2056415) (lf 116553870114860)) (node (node (lf 6107389979) (lf 990906280049344592) (lf 6107389979) (lf 6107389979)) (node (lf 131956429430990) (lf 114356994768976) (lf 131956429430990) (lf 131956429430990)) (lf 3162439) (lf 9150666020136072118318)) (node (node (lf 100617059360903) (lf 6936741465019331723284) (lf 100617059360903) (lf 100617059360903)) (lf 9224371956933029609626) (lf 9664200720) (lf 1135023662652096576)) (node (node (lf 1499191) (lf 91266713714726) (lf 1499191) (lf 1499191)) (lf 7584210991) (lf 1008919572671741976) (lf 936823495659749384))) (node (node (node (lf 1187857) (lf 105015709335608) (lf 1187857) (lf 1187857)) (node (lf 12027664488512300269574) (lf 846777891995222072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 3162371) (lf 123151745286188)) (node (node (lf 12684861595) (lf 14966161512) (lf 12684861595) (lf 12684861595)) (lf 5704933445) (lf 3473761) (lf 131948912050228)) (node (node (lf 59926672416811) (lf 828743699860488212) (lf 59926672416811) (lf 59926672416811)) (lf 8389369885) (lf 102258474057752) (lf 117661569302606)) (node (node (lf 66524279136281) (lf 936842188229836842) (lf 66524279136281) (lf 66524279136281)) (lf 7852679251) (lf 1135043453861691416) (lf 1004423673115541524)))) (node (node (node (node (lf 1543577607) (lf 91267250511910) (lf 1543577607) (lf 1543577607)) (node (lf 1548349) (lf 909830483788398640) (lf 1548349) (lf 1548349)) (lf 16712122552) (lf 1008892084880932892)) (node (node (lf 14161240211) (lf 115455096930372) (lf 14161240211) (lf 14161240211)) (node (lf 6241787973) (lf 909830483788464188) (lf 6241787973) (lf 6241787973)) (lf 3162407) (lf 1080983764853276716)) (node (node (lf 1826971) (lf 891787497708060680) (lf 1826971) (lf 1826971)) (lf 14765695186) (lf 3449251) (lf 1116992771199598646)) (node (node (lf 62125695688721) (lf 909808495837659156) (lf 62125695688721) (lf 62125695688721)) (lf 778319) (lf 117653515960344) (lf 8265096221399022469198))) (node (node (node (lf 5033517067) (lf 122609103093808) (lf 5033517067) (lf 5033517067)) (node (lf 33538661785629) (lf 108859436351536) (lf 33538661785629) (lf 33538661785629)) (lf 114852675792889672658288700) (lf 837765192095219756)) (node (node (lf 3691192343) (lf 122608835002438) (lf 3691192343) (lf 3691192343)) (node (lf 7583965263) (lf 103361341620284) (lf 7583965263) (lf 7583965263)) (lf 3350935) (lf 1080959575597252654)) (node (node (lf 10805813393) (lf 936823496263729160) (lf 10805813393) (lf 10805813393)) (lf 6510256153) (lf 9664036880) (lf 9298239979323086733370)) (node (node (lf 33538930286643) (lf 801732000922091558) (lf 33538930286643) (lf 33538930286643)) (lf 1621361844068098150) (lf 119852807749656) (lf 9298276037806919712880))) (node (node (node (lf 5301739535) (lf 122607492759602) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 7674692309255023198258) (lf 1564847) (lf 1564847)) (lf 2023615) (lf 12214255660)) (node (node (lf 14698127515) (lf 1004423677276291154) (lf 14698127515) (lf 14698127515)) (node (lf 131956429430928) (lf 120954064568412) (lf 131956429430928) (lf 131956429430928)) (lf 3457359) (lf 954863182198259764)) (node (node (lf 12416508041) (lf 846758097833033748) (lf 12416508041) (lf 12416508041)) (lf 68725987057755) (lf 116557896908816) (lf 1135024762163740736)) (node (node (lf 135802102669463) (lf 990885382684278826) (lf 135802102669463) (lf 135802102669463)) (lf 16040714415) (lf 1080980466318344216) (lf 74773770788872))) (node (node (node (lf 9731956873) (lf 105015977476156) (lf 9731956873) (lf 9731956873)) (node (lf 117661570228358) (lf 945857082321043512) (lf 117661570228358) (lf 117661570228358)) (lf 3326211) (lf 13825065004)) (node (node (lf 14832378013) (lf 14966227052) (lf 14832378013) (lf 14832378013)) (lf 64327672045651) (lf 3195235) (lf 14227767348)) (node (node (lf 1433647) (lf 828743702276407316) (lf 1433647) (lf 1433647)) (lf 123709890977949) (lf 117653515894808) (lf 123159530176596)) (node (node (lf 66524816023577) (lf 846774590507466800) (lf 66524816023577) (lf 66524816023577)) (lf 68727597867061) (lf 10469343260) (lf 122605479559188))))) (node (node (node (node (node (lf 155659) (lf 1004403883113906214) (lf 155659) (lf 155659)) (node (lf 94905178124558541550600218) (lf 846777889042399280) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8121147447) (lf 85766202359836)) (node (node (lf 936836693155233928) (lf 1004423675799896124) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 14631420107) (lf 891813888537444408) (lf 14631420107) (lf 14631420107)) (lf 3457297) (lf 16107044908)) (node (node (lf 8117414157133615939732) (lf 7748299118475156291592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6241820741) (lf 3342697) (lf 16912449588)) (node (node (lf 131403384938639) (lf 7674692292762348781588) (lf 131403384938639) (lf 131403384938639)) (lf 123709890928797) (lf 95661001654296) (lf 123159664394326))) (node (node (node (lf 9597689991) (lf 1004406082405629994) (lf 9597689991) (lf 9597689991)) (node (lf 33539064504365) (lf 103361878130736) (lf 33539064504365) (lf 33539064504365)) (lf 8389615707) (lf 116558702215196)) (node (node (lf 46731190542357) (lf 14966128708) (lf 46731190542357) (lf 46731190542357)) (node (lf 100949364644900102929465358) (lf 103361878196284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3244331) (lf 1117024657037197356)) (node (node (lf 8191210140627507527822) (lf 801715507710803976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5839151175) (lf 3383707) (lf 8855392018564662329398)) (node (node (lf 11216124826914795126800) (lf 945837292588253204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6510321745) (lf 100059853537304) (lf 9298167936022699835476))) (node (node (node (lf 11476787339) (lf 14966161456) (lf 11476787339) (lf 11476787339)) (node (lf 12685099164) (lf 114356457701424) (lf 12685099164) (lf 12685099164)) (lf 16980590780) (lf 1080959575597105196)) (node (node (lf 14429905047) (lf 122609103339594) (lf 14429905047) (lf 14429905047)) (node (lf 7583965201) (lf 115455700910148) (lf 7583965201) (lf 7583965201)) (lf 3506497) (lf 131953073193006)) (node (node (lf 417827) (lf 74774576201736) (lf 417827) (lf 417827)) (lf 1549304248285167640) (lf 1134986279256424464) (lf 16107044928)) (node (node (lf 64324987412501) (lf 945847186716393510) (lf 64324987412501) (lf 64324987412501)) (lf 7181262891) (lf 14227767320) (lf 860285394489851912))) (node (node (node (lf 9731956871) (lf 101161445654584) (lf 9731956871) (lf 9731956871)) (node (lf 96718788228421268288176160) (lf 909824989048946738) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8658067553) (lf 1008908577555300396)) (node (node (lf 33537051025429) (lf 120959097700444) (lf 33537051025429) (lf 33537051025429)) (lf 120410953392339) (lf 3277139) (lf 12482723892)) (node (node (lf 90068884532266470469812234) (lf 990873288056373268) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725718605853) (lf 10469212184) (lf 1080987063388209216)) (node (node (lf 9076653868811560468630) (lf 7453331375972059414570) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 70926084186161) (lf 1117010363385823256) (lf 1004400583371014164)))) (node (node (node (node (lf 1204363) (lf 1004417077253636134) (lf 1204363) (lf 1204363)) (node (lf 103916399583387) (lf 936849882931986480) (lf 103916399583387) (lf 103916399583387)) (lf 2039929) (lf 1134992876326256668)) (node (node (lf 10134659219) (lf 108858027065412) (lf 10134659219) (lf 10134659219)) (node (lf 119860593516682) (lf 936849884542795832) (lf 119860593516682) (lf 119860593516682)) (lf 3326229) (lf 1080977167783411756)) (node (node (lf 1319067) (lf 765686706665242632) (lf 1319067) (lf 1319067)) (lf 5704818709) (lf 3482023) (lf 1135024762163740724)) (node (node (lf 1071961176664227982) (lf 846758101591228436) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1008927827197329564) (lf 1008901980485435416) (lf 131956025983066))) (node (node (node (lf 11208417415) (lf 122606955954218) (lf 11208417415) (lf 11208417415)) (node (lf 68723570860077) (lf 120952453627952) (lf 68723570860077) (lf 68723570860077)) (lf 16980598971) (lf 8265096193911231774748)) (node (node (lf 83418980840614172431630340) (lf 7785406532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131405666967751) (lf 909830486070214716) (lf 131405666967751) (lf 131405666967751)) (lf 3162419) (lf 11677368366)) (node (node (lf 4362346525) (lf 846751503716155400) (lf 4362346525) (lf 4362346525)) (lf 6510272597) (lf 79167790186512) (lf 1008908577555349562)) (node (node (lf 92487031319405306755432466) (lf 81371645935636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 123709958095008) (lf 1116992771199516696) (lf 9150666042126304673878))) (node (node (node (lf 10537279627) (lf 860288695843356722) (lf 10537279627) (lf 10537279627)) (node (lf 16912982172) (lf 120954064437296) (lf 16912982172) (lf 16912982172)) (lf 115457138689183988937637950) (lf 102258474123308)) (node (node (lf 3825410069) (lf 122609103437898) (lf 3825410069) (lf 3825410069)) (node (lf 123709085573265) (lf 7785480260) (lf 123709085573265) (lf 123709085573265)) (lf 3195205) (lf 9150548926545760272430)) (node (node (lf 12282355879) (lf 7748380189865518874644) (lf 12282355879) (lf 12282355879)) (lf 121510733373595) (lf 79169132593168) (lf 1008922871206674496)) (node (node (lf 64325524299797) (lf 936839989206581286) (lf 64325524299797) (lf 64325524299797)) (lf 8389500973) (lf 16643981336) (lf 1004406080123928584))) (node (node (node (lf 11745222791) (lf 1004413779926663224) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 97863783481394) (lf 680003) (lf 680003)) (lf 8657969249) (lf 113254932676652)) (node (node (lf 10478164998020038606868) (lf 120954064461916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 119860996235410) (lf 3318163) (lf 524340)) (node (node (lf 11678343306) (lf 6936777493816350752788) (lf 11678343306) (lf 11678343306)) (lf 8389369941) (lf 1116978477548142616) (lf 1135039055815114816)) (node (node (lf 66524279136309) (lf 846770195682263082) (lf 66524279136309) (lf 66524279136309)) (lf 16175186128) (lf 1135030259721961496) (lf 1004413777510744084)))) (node (node (node (node (lf 4630683653) (lf 122606687420454) (lf 4630683653) (lf 4630683653)) (node (lf 9224227824150620029082) (lf 101162854842416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8658034793) (lf 8855274910680699322396)) (node (node (lf 12013723795) (lf 114355585286212) (lf 12013723795) (lf 12013723795)) (node (lf 6241738821) (lf 101162318364728) (lf 6241738821) (lf 6241738821)) (lf 3359007) (lf 1117010363385823276)) (node (node (lf 1269911) (lf 828737101985349640) (lf 1269911) (lf 1269911)) (lf 64327672045589) (lf 3277173) (lf 12214337590)) (node (node (lf 62125695688749) (lf 81371108769812) (lf 62125695688749) (lf 62125695688749)) (lf 794719) (lf 4295393304) (lf 138554572243056))) (node (node (node (lf 1188963496369373188) (lf 105015977410608) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35738221912093) (lf 936857579513495600) (lf 35738221912093) (lf 35738221912093)) (lf 68727329366077) (lf 9298239962830412316700)) (node (node (lf 14228299922) (lf 108858899685446) (lf 14228299922) (lf 14228299922)) (node (lf 8781650092016033906830) (lf 936852084371357756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3359031) (lf 9297996778346138517550)) (node (node (lf 4362346513) (lf 74774575874056) (lf 4362346513) (lf 4362346513)) (lf 6510272537) (lf 783705503087034384) (lf 138550948364346)) (node (node (lf 12215279762) (lf 936839987327270950) (lf 12215279762) (lf 12215279762)) (lf 7047274567) (lf 113254932676632) (lf 9150666047623862812768))) (node (node (node (lf 1278090) (lf 1004411580500721714) (lf 1278090) (lf 1278090)) (node (lf 516143) (lf 6936804531906789441586) (lf 516143) (lf 516143)) (lf 2056383) (lf 123151745187884)) (node (node (lf 10537361555) (lf 990906273606893648) (lf 10537361555) (lf 10537361555)) (node (lf 123159329751184) (lf 114356994801744) (lf 123159329751184) (lf 123159329751184)) (lf 3211591) (lf 9298239972726016966702)) (node (node (lf 100067236438150) (lf 765693305077186580) (lf 100067236438150) (lf 100067236438150)) (lf 9224371956382669815962) (lf 1080943082922835984) (lf 1008923970718318656)) (node (node (lf 93696104730989123407757334) (lf 91267250618406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449731119) (lf 1080977167783411736) (lf 990896930509520904))) (node (node (node (lf 44533509398537) (lf 105015709368376) (lf 44533509398537) (lf 44533509398537)) (node (lf 12027736546106338197510) (lf 846777892263657528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3187075) (lf 131948912050220)) (node (node (lf 14832345243) (lf 7785480287) (lf 14832345243) (lf 14832345243)) (lf 7852433491) (lf 3490145) (lf 136347495432244)) (node (node (lf 59927477723179) (lf 7674674278363839266836) (lf 59927477723179) (lf 59927477723179)) (lf 105181121531399715726983196) (lf 4295327768) (lf 123159127523406)) (node (node (lf 35737953542169) (lf 93465736970282) (lf 35737953542169) (lf 35737953542169)) (lf 7852679219) (lf 783712100156801052) (lf 81370840555540)))) (node (node (node (node (lf 2617319431) (lf 122606687518758) (lf 2617319431) (lf 2617319431)) (node (lf 35738222026805) (lf 936852081955274800) (lf 35738222026805) (lf 35738222026805)) (lf 16712122552) (lf 1080949679992602652)) (node (node (lf 14161436819) (lf 122609640030276) (lf 14161436819) (lf 14161436819)) (node (lf 7315529797) (lf 936852081955340348) (lf 7315529797) (lf 7315529797)) (lf 3211559) (lf 1135026961187029036)) (node (node (lf 1237135) (lf 936823494652854280) (lf 1237135) (lf 1237135)) (lf 14295908500) (lf 3187075) (lf 1135007169977516086)) (node (node (lf 35737416605713) (lf 936830093333495828) (lf 35737416605713) (lf 35737416605713)) (lf 1843423) (lf 123151745187864) (lf 9298113889528636407886))) (node (node (node (lf 1171595) (lf 120959097602096) (lf 1171595) (lf 1171595)) (node (lf 68723570810925) (lf 936859778536783920) (lf 68723570810925) (lf 68723570810925)) (lf 114852675792889672121417788) (lf 95661806960684)) (node (node (lf 12282159251) (lf 936859779543466058) (lf 12282159251) (lf 12282159251)) (node (lf 5436465169) (lf 103361878491196) (lf 5436465169) (lf 5436465169)) (lf 3375425) (lf 1116988373153087534)) (node (node (lf 15100813469) (lf 936823496532164616) (lf 15100813469) (lf 15100813469)) (lf 8120868889) (lf 954842291477250064) (lf 9298276008120105762874)) (node (node (lf 31339638579221) (lf 828753598149492774) (lf 31339638579221) (lf 31339638579221)) (lf 197919610052710) (lf 123151745286168) (lf 122606687084582))) (node (node (node (lf 5301723147) (lf 105015306780722) (lf 5301723147) (lf 5301723147)) (node (lf 35738222010417) (lf 846774593728774194) (lf 35738222010417) (lf 35738222010417)) (lf 1958111) (lf 954863182198259756)) (node (node (lf 12550627475) (lf 115455969452114) (lf 12550627475) (lf 12550627475)) (node (lf 1728595) (lf 7785513064) (lf 1728595) (lf 1728595)) (lf 3490127) (lf 1008906378532012084)) (node (node (lf 1515657) (lf 81368424251412) (lf 1515657) (lf 1515657)) (lf 53332555816989) (lf 123154966773776) (lf 1008926169741606976)) (node (node (lf 100617327796375) (lf 7674647268860702900266) (lf 100617327796375) (lf 100617327796375)) (lf 131957436039342) (lf 1117009263874179096) (lf 74774039224328))) (node (node (node (lf 14026940559) (lf 103360468910140) (lf 14026940559) (lf 14026940559)) (node (lf 13826056326) (lf 990893079265837112) (lf 13826056326) (lf 13826056326)) (lf 3178761) (lf 14227767340)) (node (node (lf 12684861589) (lf 666607514862911496) (lf 12684861589) (lf 12684861589)) (lf 51132995624981) (lf 3342691) (lf 14362001460)) (node (node (lf 26941189349415) (lf 828743702544842772) (lf 26941189349415) (lf 26941189349415)) (lf 139103053766869) (lf 123151745122328) (lf 131955623329876)) (node (node (lf 16711622839) (lf 936846584397054000) (lf 16711622839) (lf 16711622839)) (lf 66528305913909) (lf 1008892084880769052) (lf 860280998456541222))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 860290894061338662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916399648939) (lf 101159633616944) (lf 103916399648939) (lf 103916399648939)) (lf 16712130775) (lf 10469408796)) (node (node (lf 1204243) (lf 105015977771068) (lf 1204243) (lf 1204243)) (node (lf 119860593516682) (lf 8117477220718175928376) (lf 119860593516682) (lf 119860593516682)) (lf 3490065) (lf 16643981356)) (node (node (lf 270363) (lf 666607518889443336) (lf 270363) (lf 270363)) (lf 7852499029) (lf 3285391) (lf 1080980466318344244)) (node (node (lf 855780147877691534) (lf 8117414150532183326740) (lf 855780147877691534) (lf 855780147877691534)) (lf 139103322218653) (lf 95661806960664) (lf 131955757547606))) (node (node (node (lf 10134560903) (lf 105014769516586) (lf 10134560903) (lf 10134560903)) (node (lf 33539064504349) (lf 108856349327408) (lf 33539064504349) (lf 33539064504349)) (lf 8255332443) (lf 117658213859356)) (node (node (lf 46732801155093) (lf 12818677828) (lf 46732801155093) (lf 46732801155093)) (node (lf 114912858300615) (lf 891816087560699964) (lf 114912858300615) (lf 114912858300615)) (lf 3391789) (lf 1135039055815114796)) (node (node (lf 1318945) (lf 801715508247674888) (lf 1318945) (lf 1318945)) (lf 118211661586583) (lf 3506559) (lf 9150539923744552026166)) (node (node (lf 1466419) (lf 945837293393559572) (lf 1466419) (lf 1466419)) (lf 106390194929471084095471648) (lf 12214255640) (lf 9298239993616737894484))) (node (node (node (lf 11476885643) (lf 12818743344) (lf 11476885643) (lf 11476885643)) (node (lf 16912982202) (lf 114356994572336) (lf 16912982202) (lf 16912982202)) (lf 139104999932092) (lf 1116988373152940076)) (node (node (lf 963870385950048390) (lf 111057922941002) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62128917192721) (lf 115456506216516) (lf 62128917192721) (lf 62128917192721)) (lf 3522881) (lf 136351119769646)) (node (node (lf 1368103) (lf 6936723450620822208532) (lf 1368103) (lf 1368103)) (lf 51133398278219) (lf 783705504295010320) (lf 16643981376)) (node (node (lf 33538930286613) (lf 91266713419814) (lf 33538930286613) (lf 33538930286613)) (lf 8389533805) (lf 14362001432) (lf 1004400582565707784))) (node (node (node (lf 11745239183) (lf 122607895085112) (lf 11745239183) (lf 11745239183)) (node (lf 96718788228421268019740704) (lf 936846586276347954) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8658067521) (lf 1116994970222805036)) (node (node (lf 10478164982626875818004) (lf 120953259155548) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 119861130461395) (lf 3277145) (lf 954865381221548084)) (node (node (lf 102816082649227) (lf 81370840170516) (lf 102816082649227) (lf 102816082649227)) (lf 6510321749) (lf 954848888546885656) (lf 1117015860944044096)) (node (node (lf 1515577) (lf 7674692304856976687146) (lf 1515577) (lf 1515577)) (lf 62129722499121) (lf 1008926169741606936) (lf 105013293121556)))) (node (node (node (node (lf 9799024774) (lf 1004418176765280294) (lf 9799024774) (lf 9799024774)) (node (lf 138001394393259) (lf 990893079265738800) (lf 138001394393259) (lf 138001394393259)) (lf 8121131113) (lf 837755296893321244)) (node (node (lf 10403094675) (lf 122608834625604) (lf 10403094675) (lf 10403094675)) (node (lf 5436432453) (lf 936849884811231288) (lf 5436432453) (lf 5436432453)) (lf 3391773) (lf 1080980466318344236)) (node (node (lf 1319063) (lf 6936741458422261956616) (lf 1319063) (lf 1319063)) (lf 7852433429) (lf 3506545) (lf 1080987063388209204)) (node (node (lf 8781505959233624260750) (lf 945837291111743508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1135028616763703452) (lf 1116988373152940056) (lf 131956428636256))) (node (node (node (lf 13356032135) (lf 105015306240048) (lf 13356032135) (lf 13356032135)) (node (lf 35738221977645) (lf 6979878960) (lf 35738221977645) (lf 35738221977645)) (lf 16846119099) (lf 8855392004271011168284)) (node (node (lf 83418980840616371454885892) (lf 14966227012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 113813078204559) (lf 8117504244514963456060) (lf 113813078204559) (lf 113813078204559)) (lf 3195187) (lf 954858784151732270)) (node (node (lf 6509830173) (lf 846751503984590856) (lf 6509830173) (lf 6509830173)) (lf 8120885333) (lf 9663873040) (lf 1080966172667019322)) (node (node (lf 102816619585683) (lf 81371645968404) (lf 102816619585683) (lf 102816619585683)) (lf 1013431976714698912) (lf 1135007169977434136) (lf 9298239994716249522262))) (node (node (node (lf 10470162570) (lf 1004406082942500914) (lf 10470162570) (lf 10470162570)) (node (lf 532543) (lf 7248609328) (lf 532543) (lf 532543)) (lf 2056439) (lf 4295393324)) (node (node (lf 3825410057) (lf 945870277333106768) (lf 3825410057) (lf 3825410057)) (node (lf 132505178595473) (lf 7785513028) (lf 132505178595473) (lf 132505178595473)) (lf 3260741) (lf 9298140893534214635566)) (node (node (lf 11745419399) (lf 747678909252026388) (lf 11745419399) (lf 11745419399)) (lf 8191345281055680184474) (lf 1008885487811067920) (lf 1080980466318344256)) (node (node (lf 11363464596172608782356) (lf 945847188998209574) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1957999) (lf 954876376337989656) (lf 74773166587912))) (node (node (node (lf 13892968591) (lf 990896933730746424) (lf 13892968591) (lf 13892968591)) (node (lf 1459212463387459588) (lf 97864320352306) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8657969217) (lf 116553870213164)) (node (node (lf 10478164998020239958036) (lf 122610311397468) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 119861130453138) (lf 3375457) (lf 116553870213172)) (node (node (lf 12483649674) (lf 7674647256766074994708) (lf 12483649674) (lf 12483649674)) (lf 6241820701) (lf 95660598984728) (lf 1135043453861691456)) (node (node (lf 35737953558553) (lf 93465736675370) (lf 35737953558553) (lf 35737953558553)) (lf 1974510) (lf 1117024657037197336) (lf 936830092729516052)))) (node (node (node (node (lf 1105927) (lf 105014501408806) (lf 1105927) (lf 1105927)) (node (lf 9224227824150619963546) (lf 103358656905264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8121032761) (lf 10469507100)) (node (node (lf 14161207443) (lf 122609505796164) (lf 14161207443) (lf 14161207443)) (node (lf 7315480645) (lf 101162855235640) (lf 7315480645) (lf 7315480645)) (lf 3473695) (lf 1135024762163740716)) (node (node (lf 1269903) (lf 846751500763267080) (lf 1269903) (lf 1269903)) (lf 64327135043605) (lf 3309941) (lf 954863182198341686)) (node (node (lf 35737416622097) (lf 81371645640724) (lf 35737416622097) (lf 35737416622097)) (lf 778331) (lf 426008) (lf 138555109113976))) (node (node (node (lf 9731907719) (lf 12818350128) (lf 9731907719) (lf 9731907719)) (node (lf 68723839311917) (lf 108858631045168) (lf 68723839311917) (lf 68723839311917)) (lf 68727329235005) (lf 95661001654316)) (node (node (lf 116558702747794) (lf 122608834936902) (lf 116558702747794) (lf 116558702747794)) (node (lf 1712209) (lf 990895279094595644) (lf 1712209) (lf 1712209)) (lf 3506487) (lf 11677466670)) (node (node (lf 6509830161) (lf 7674755336560062316552) (lf 6509830161) (lf 6509830161)) (lf 8120885273) (lf 79168327221264) (lf 9298122885732774887482)) (node (node (lf 12483715218) (lf 91266713255974) (lf 12483715218) (lf 12483715218)) (lf 7047274535) (lf 116553870213144) (lf 9298240000213807661152))) (node (node (node (lf 1278096) (lf 936846585403932722) (lf 1278096) (lf 1278096)) (node (lf 1564859) (lf 828760194950823986) (lf 1564859) (lf 1564859)) (lf 2023663) (lf 131948911951916)) (node (node (lf 10537361547) (lf 114356457824336) (lf 10537361547) (lf 10537361547)) (node (lf 1080987069898670224) (lf 990907374527807570) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3342663) (lf 100059853537332)) (node (node (lf 1515687) (lf 765693307761541140) (lf 1515687) (lf 1515687)) (lf 1810525) (lf 1134986279256588304) (lf 1080981565829988416)) (node (node (lf 101717107957911) (lf 828755793683021866) (lf 101717107957911) (lf 101717107957911)) (lf 16175194319) (lf 981901273039798296) (lf 990866691188293640))) (node (node (node (lf 10035389081661512728584) (lf 122607895412792) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12027736550504384708614) (lf 846777892800528440) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3219847) (lf 136347495432236)) (node (node (lf 10805813397) (lf 12818743404) (lf 10805813397) (lf 10805813397)) (lf 5704933397) (lf 3514795) (lf 138546787123252)) (node (node (lf 59927477755949) (lf 7748461254658811691028) (lf 59927477755949) (lf 59927477755949)) (lf 123709890978005) (lf 360472) (lf 131955220676686)) (node (node (lf 66524816023605) (lf 93466273873962) (lf 66524816023605) (lf 66524816023605)) (lf 7986896979) (lf 85765396987932) (lf 81371108990996)))) (node (node (node (node (lf 4764803079) (lf 105014769352746) (lf 4764803079) (lf 4764803079)) (node (lf 35738222026797) (lf 990895278289027120) (lf 35738222026797) (lf 35738222026797)) (lf 16712122552) (lf 1116978477548437532)) (node (node (lf 7748434236364146507923) (lf 120952655151172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315628113) (lf 990895278289092668) (lf 7315628113) (lf 7315628113)) (lf 3227943) (lf 1080987063388209196)) (node (node (lf 1564823) (lf 74773770403848) (lf 1564823) (lf 1564823)) (lf 120960574963860) (lf 3219847) (lf 116560447045686)) (node (node (lf 62126769446957) (lf 936830093601931284) (lf 62126769446957) (lf 62126769446957)) (lf 1827035) (lf 131948911951896) (lf 9150666037728258162766))) (node (node (node (lf 1269899) (lf 122610311200816) (lf 1269899) (lf 1269899)) (node (lf 68723570810909) (lf 111057922768944) (lf 68723570810909) (lf 68723570810909)) (lf 114852675792886373586534460) (lf 11677319212)) (node (node (lf 14429642899) (lf 1004417079669555274) (lf 14429642899) (lf 14429642899)) (node (lf 62128917192783) (lf 103361878523964) (lf 62128917192783) (lf 62128917192783)) (lf 3408193) (lf 1135002771931004974)) (node (node (lf 15100813457) (lf 945830696323792904) (lf 15100813457) (lf 15100813457)) (lf 8120967193) (lf 963849490866208784) (lf 14227767360)) (node (node (lf 64325255864371) (lf 846767993974652966) (lf 64325255864371) (lf 64325255864371)) (lf 197920146923622) (lf 131948912050200) (lf 12818677855))) (node (node (node (lf 5301723143) (lf 122607492825138) (lf 5301723143) (lf 5301723143)) (node (lf 96716463925156082222497824) (lf 846774594265645106) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1958079) (lf 102258876825644)) (node (node (lf 12550627467) (lf 122609640243282) (lf 12550627467) (lf 12550627467)) (lf 102158438020456222141603906) (lf 3211601) (lf 1116992771199516724)) (node (node (lf 12349390984) (lf 891794094777827348) (lf 12349390984) (lf 12349390984)) (lf 51133398294557) (lf 131951059927056) (lf 1080983764853276736)) (node (node (lf 135801968418983) (lf 801734199408476202) (lf 135801968418983) (lf 135801968418983)) (lf 1974385) (lf 1135023662652096536) (lf 74774576095240))) (node (node (node (lf 10805715081) (lf 1004413780195098684) (lf 10805715081) (lf 10805715081)) (node (lf 14362927238) (lf 101162049634360) (lf 14362927238) (lf 14362927238)) (lf 3211529) (lf 14362001452)) (node (node (lf 14832345237) (lf 6789068426640514777096) (lf 14832345237) (lf 14832345237)) (lf 64327135158341) (lf 3178857) (lf 15033172020)) (node (node (lf 91277957943850287122137102) (lf 828743703081713684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 121510733455517) (lf 131948911886360) (lf 136353669906516)) (node (node (lf 16644513974) (lf 990889780730806320) (lf 16644513974) (lf 16644513974)) (lf 68727329169461) (lf 1080949679992438812) (lf 105014500917286))))))
set_option maxRecDepth 524288 in
private def p15071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x740a044e9878e0b14274876716e61c0c50f838516d21d425b8cb710f252c9e1ed8b2696e7040c5254b71834219da21ec42508792dbe0c3816715e113ce0d78b3889b7136c2794b6d812206c25a1c46516852c9e037818c8a170acc48a851889d31194593850b09e6112c2744b6987fe28921d9c477076506260a68189030e115c5b44b6b829a06345b4c11d03c52d9e1728af88a3301bc28c4b6588ee13325b1c13d075d2d8608b808496bf123c07545278272149a5aec091016924de49b8a2a96b709940758b59892613125abc153035e003a242c4f504a9035e06a80d70b5907760ee81b488f7121423d4b1181aa02c4082448988ce08dc58843d585060f54152405980b20f4c2444b5588a2085a5a9c4e7097d2c4609a819d1621142e236850b164d2c962378b2496a305bc0c34b4f86f20eb25a6caf103c52d2e217835496930d541a982e507212c461328b1100f12c965928b478a220faa5a2c46506d20f345a1c50b04a92c5658a80ea870f04f41c383ae9653036c1a94349884a0d22592c12d164711bc1324b11890e1312587c06703152b7e1c3851c949311c4132452788e20994292cb0f04a9148e02180548a23131c2884521827e0eb228fc13f0761147609e83ac8a37095427a850e8a330f6c0c5417f87aa05fa28ac9c5149111e623c84ce8a1b2cac21e450b887a139c2784507804a009c092448980f20fac244851089fb0f5c1f644f780d6061a274c4fb07d50f1604e81b6830b096c0c240e7825e039a17bc9c505ed0e9e0088b24849f093c588426f802609ba13bc24f165109c61e28b22815f00540574267849e099a0b2c14302c9058e0a1816284ab0e541d3425384d609c20eac26b04ed052e12981d4828305040a54149828205220bfc25502fd06b60a281ac8993093c56f4263849e098a130c24f04c1097e127825e85c709b4171427384d609ca13ac26b04e90b7e13682de85c309b41704349872e0d22152c39b0549131e26484c689131324244410b89ee042a249c4f70925137627b84dc897713dc274448789ee121a003c4bb000d120e25d848289f7143428544db8a1a136a259c51b0965139e29185208973148c25c44a78a46129a239c52508e512d629284b489c3141c28a44df8a0e139a255c5190955126628f84de84a3147412844978a3a1382226c52708990ece27d83b2892b13f41d9410b8932042a23dc497021511ce24a810a800f11ec003425188e6001a102c25104092bde1cf8af68a07095c2814b27826e2c9a586c47116192c2609e8b08968300a413e4aef87022bba0c4c25b0311063e12d818e856b0e8c15a42b187460ac20f1c25903c5079612c81e48433095c10c421384ae084a108c25704210cae1d0832a86530e8419441e184b207821d6c39d07590d561cf835486a30e7c1a8434f873e0d3a1a9c39f06a50eae1ce83aa875f0e741d74af987422be257dc25915f52cfe04980b6967b005459b4b3b965e2cda4a8c3d907dd253604480ac8a2f25344a8448b8916145a0c2c461030a0492140c02f05012ce6036806b001d2cde134826e938b0bd4187830b131d253659b894d062e271259bc30305fe2522561c30315852b1618b830315892cd619e8339065e178217bc99705ee2b1a56bc9a915920c0456b49cf889e110a056c269002a02b4597826e92a325444e7830113912cce3fd88e3060222ba524ca3312d60c04524421584ae08520d5c1450355140e216821489db140c240c4ed0901085e12b82169663095c2168216922b012c0b7418d84b6063237ac32506891b7e19b83350f211b5e0ab81e102a916864ac80cb1229164e2d285930b421b5c0fd86de8b4307bc0f986f48b2716942d0859303e21652245c4ed09152cbe268848d89761232074c0a901d12cb62318425078e0d8421e83eb1657148429185089653119c1314b27872a11b416383a6963304fc58c4b2581960c3c0564b238076058a256c51d09592c861e583c70d452c7e04e82ee88ff11fc2664b0d849e2c324eec143028a277258ec043050d2c6e1d080bf001e035409240e7872a0e9c07384f1091f148c2474b1980ce021258bc043051124de5228297147924c6498893d052e24da58ac10900f10ace1d1806f05652c4e021828a96230e5409c8b0d074e2c3e26284f589ee13d2586c13904cd2c2e26a800e96130e741c283ac960f02740da40af838a0c5c04480ae88ff147c23f4b0581222c0e07e80b29603040c02a4aff88ea132a027c07f009d2bf621a840295f7102c06281e095f3102c062832895ef10ac1a843b1873a0ec24e1c4d50165140653a815713851356047808d0249126e26a849a85670f6c159418b84b6062a272c3a307b60ad2269c3a3056511d623a84d289ab147427f44a18a3a128223cc47909c911de23b8500895f11dc26a449d893a147c257418784b6061a251c49d0a3e128a57ac51d0935129628c84a495e70edc1df44858a1a121205fc0bf0186003a578c0c1017a003a577c42b01b60d42132c24f04c91c6e04881b48b5b00dc00745a58b5a1c6c0fc81ed0b491c6e2d6871b03d617022d6c1f703d207d42d645e586760ce419685e48e5708943954aed87d20f9c54a4aeb81ae036c1454ae995d20f9c1f08a2095d3288c1f48aba95cf2b8c572c78f0586157a571c2c105761dd2570c02b005a049256fc13904c5) (ReplayFast.packedGroup 6 0x1b7e1ce845908321b7a36ac39d07420e7c36a878306b21e1236ac7750b361b3c59b84cf09c20c9436a880e8eeb005407346d587420e7c58f88030daa039a3b7c8030dab204c40e46cf861a0c3c457462780222e522cdc76f04d21b54178859b0c4e09bc26784e101ce02845dc831d01ce0e841cf8b1f10261b3a36ac6d501ce166c31380cb0b891dbe1d083a3111d166e22c876f0b36039c5dc841b03962e5a2eac3b7076a1dd431385d50f651dbe2ea876e8f670edc1da87750c4e05644054775876a0edc22c80e701962ee420c87748d9f0e841d186ce8edf056c405470b8142039a36acbb9061e039a367c8550502200a313c3a107461f4414087c28b370e841d1886b0502201223ecaf508f9135e0a1817102fa09c21f6c04102d90d1e24184d685d30ba4385859c85d30ccc19f859a81cf039c3fc80e70fd6039c1d1839f163a0a5c3f640e7868e0ba4128845d073a11641d184190c4e0fb407388e311a2103c28140e781ce116420c825108ba0e841d1862707da09e445888b711760f84207879281cf11641a3841901fe0d5c19280e68c4f11741ce83a307de0b4a073c45d073a0e841cf83a30f12189c3b987830f0a11a406880e7056e0fb4462434788a6110c3f983470d9e1b5447d88ef0872222a36ac6d5086610dc36788888dab23ac21a88850d9f03f4126469d836a08621a3c7f308ba0fbc128839d08b20e7c1a3841b0d3a1b3c425883308221ecc3dc46cf8d9e0f8c47d887708221aa40cf876e8d9f1a741ce839f0f620d643db469d91d620fc477887107c610443dd434788ba048c0ab818d02ba2ebc1a388eb107e23bc40888a10fb2236c1f1801d05fe1a9c36a819308fd0d1e091845d031a0e741cf83a3050a20ec34e834706b210121a3c8c9068e237a34ec69d0f620654367483b90760a6442247f3873e0e8c3fc87f3163a0a643f647b386b21eca1dfcb65077d06960be81a4912f0b4c44b48bf85a622fa5ddc3b7003a0522174c31905d1223e4048281111d2ee61d083a3103a0a0445d4baf87420e7c5d848f3812206da462c39d07421e1415f8786914b1de419a877a84a3229412888f28bab0e841d18bae851b0e7c1d1804b051909465d982971189017e16085d480bb017402f8250976f0e841cf8b1e976b07940ff448b8916100a597cb2f01552ece1cf83a3163910ee5a9843a96f310341ce83a1067e2de25d8c09305dd1c2e19b870a85d30e841cf809305d12ebe014827a975b10bc07082168c4700bc13f414b8296188a5d5c417077d2ea60118148974f0cd437f4275876a007c13a44ab885a1112024c0490096085a0d2c149034a12ac24f4ba5801a01525adc12d16b5001600281ac9747088c3274ba184ae09640d94b9f871217d25cec00900a52e6e0068050973300340294afd86060fcc57e4873876a0f841de4869806613b41de40d38322034a431c4ff07791aee0c9819d0d75201e1da83bc8c1b03f402a41f38e2a07cc3a3447f80262cdc23f80328a0b141430647c980261344266848308ee00d40f983be8a0b21cc3f181570a0a209c41b886308be116c455841b0822229c1f783e302e61a92282c157100e096412d85050f92004c5cc8869003e00cc0398053001205525ccc15717310ece1fa83b28f9305643e48b9984b221d622d841b0b251416241850510e92e3e12c859290eb201c12c845b02ae106c2c9887510d20ed45c7487388b6055c20d82590b2607fc439494d862e25325c4cb890dd92e5e20887028017002c05a4b95803e032401a4b8f906220661f183bc902707144094817819600d2409c3f508011dd620785cc8ab315643ba82bd0ab9201e12c825b005e05523ffc0390ffb00240284253876a094a1a5c34b16251006207830f080106e604e81b88fc7095c12d8b8e8dd703f4122460d88be18343f188170ffa201c37587ff02ee204c1f783e30cad1ff63fe845504ae2006122810308851ff612b82468dd7073440c460d902e1ff440c825904ae2db44008455172a201c22281c3086a1bdc30682210dd52e563fe825704891ff612c825716da200422a825b02d6205c3fe8b950202110c1234b959032115412b8807088a070c21a8b9384061baa5c8c00d01692e3e0208168971b0ed400f81d497170ed41df4b898d5a066438046d98db2165c0f786ec970f116c20e4b8588b6106225ec4bd0dda088c37244bd845208cc39444b5896a12f25c1c13f05a20ec25c0c45707dd2dfe070842f06a12df60318065001d0cae05f832a961701045854b2180820152202cb7d16421a7a0a5c2bf0c5502ee0f980bb080a052a5becb21079a1eda54cca99152a104c56e4a99881e105c54c4b7b8b922de636f8784962b2c542e64b77879210fa5a1c4251685026e04d8789067e171a04dc333066a173204bc09b012e04925bac583078e15fa5b8c3cd079617c25b4c33b0efd2c5619c85c48c630da41b583670c6129260048054897304c425c479f827a0e141d744b98466119c0fa82628853095c06c8124840b036410b40d382c2087c21480d31492081425c84be8ab30ae416185588a07140c57187b48a070b0415c879e86bf036428140e981a20d7c074447b8256121c2498b1480f311ec03c476185ca0ca2274c0570f262dc4274835706c21d8406d8b69085e0d4c5b9c04300a52da63c98b71078e10c41238a228283)) (q (ReplayFast.packedGroup 6 0x8620cdc5350336066429c45358c7a068c29a44f788a205dc251c4430307040c02b41778cf2068c2a2404988ae1062011c0230092060c251817302ee114422b844508362af453989eb008205b40c084f70f7a1bd227bc17707ce067c0d083c91562155c040815e8947008c024818308a2115c222841b09ee19d435386a50946097421a8a9689ef115c20d845109ee0f1c33c825d0332068c32c849f152e19242a28231039a070c300897b14ae0814048818102ce16b40af44f794e60f1c33c86a903ee1962116c685078e1a220c1c22d02ee05cc55089eb03060a74558422d88a211140ae822d0daa160c21a86590cf213dc0cc81a304621b4c2a285010c01160e1f3822d09ee2b4a2a6c6a90b060cfc35144f789ee127a116cabd08ae08b4353865707f6090620c86a4845b055c1f38ab102e206640d183c70a8a19243c1818389ee06aa0b8c3c70cf101260118abb00921144222845f08ba2b7454a81c904ba193c3b786f702e206840ca822d048227d42a686190dc6181402081810276060c06c815f024a085404a85ac8093008c0248aba8f07019c0c345f787f6193a024c451088a057456e804902e21dbc4fa819f034201040d5816d030617dc37b855704761f0c31045f7848208f430287c30a9901260ae815708be114422e86d5093e01240cc81a30da61e0c0c185f70cb2151411881cd038618044d58a6d01b204ec38d81d7024917de11982390a6e17dc3e1c13b09ee02123c1c217022e061a369c63704661922024c6790c9e07340e183fb135629b433b81fd0e35008e01180490da6114422287828f731ee43dec7bd03ee07d42f747bd8e0607ec2cf47b98ed61bcc0fc85be8f070f8c3b9c3cd0f291bd63b6876b07f61bca36fc1970c891b4e1f1867508a2115c222841b0d4e1a9436a83e30947195c1fd81f714ed008e011804908a21114251876f033e1bb4334c23d0e911866355823d0d7d128e22b841b08a22afc53a84110e0606fc0e58a5d1316024447981b504de003c06f821702ce128c3b581910da5128e0cf81950d79008e02484570836128c36a83e90c3219a40af82ad0dea066412e89bd150a008c0a48af509fe2a645c5466988a2111424f86df03321dcc11986688ee7114432c86370472060410285f68dbf1144222864f0cf208fc2fc86df04091bd654c86768cd308c432486010302081230cca8f15aa09740e4864e893f127c30c8233043a19a230cc65f045219e2251cabf14ea104433b870303ea1602024c04902f611440ab815d094613dc3b9804100a601540b6850180ce135e09d8084894705cc0bb8501053a128c26b829703562792280c1ab13c505ee1f1868480930124228844503ce055c0ae861909ee11440bd876f07d206840ca8ac1127a11f44e6417b954614040bd892e8c3305740ab81e70c32128c37a81710ede06840ca81ab136227bc23e89108deb2a8c280892f03560edc4f6817d0f061bd230cc15d03ce0fa43b78aa30a0224bc0d5807513da12960be847c894706ac30c42718082014a024c45102ae057413886d507d2012425184a509ef114422e8773008205b402a80530306036404187b8894b24f4560817b82f61dca251c451088a127c25284a3128a070c0e6892511e6241a26bc2a9122a0f7427b8288894706ac3ba87bd094627dc0e181cd13be23cc4ab44a382fa135c2518bba8f7b2b440e181cd14c623cc4cd44a595aa070c0e68a6711e6267a024c451088a11744e689d5138e129402489cb052a27443b9804102da01540c180d901f61ee610a84290f67075c3d5c09503691dce10b820501be0152252c49f038607344dc88f3129d127e32c8ba30c9909c6228844502ba079c5518501157e24bc00e827115660fa403a86a70ee611fa138c27113da05ee020816d00a605ec039847c84e305f437a847d093e01cc252827100a6010c556478388fa2bd40d0886288fb004c00e8bbb08fa00ca024c45105520124144477585522c5a3b9c3ff0cad1dbe3b7823d046e1bca3b7c713045e1db236ac451088a1b5435346f5977605244978023154e0ab61568b4080bb022402e46df83020fb236ac657046619d230cc61902ee05c44f94619956605cc4f34059833601622f2c1cd15f916de1ad8b428a57118c5bb452986162cda146cb350519105619f8b6887ab01841ea426f81821052134c26904dd09c60a18270899311c426444ef873e2bba010c0211029138612680d9043102de26a80b6884f0dfc213447386f62d8a226c041007a062a213c2e506a3036c1a8441582a2078a1fbc13b00ca04921ddc1a1034619aa0a4c3b702910c961d18069024904d60968135026214aa171c40d16f50b8617082a1052e2aaa170ca9f05322a6a151c2a305c21bbc05185b685c302a405285948547158c30280a70c310a362f285eb0bca0cc43d5424f88e2093a0eac3c908c60faa0d5c04102dd042e228844281572334146882c80bb0fd40d540219012039c3ba859b0f7a09ac2ea839d07420e4c1d186cf166e132c26884cf099a11d424b848d09c2137c23b86d50dbe1dbc407832505c60b8429487730f0a07541fb842700ba00841dd80ab0dea1054068812f021611cc22684ef054609523b7c3a1073e2c7c3b746df87420e7c0458089101e2c7c40143bb8baa0e741d083a316f20eec1ef86df0ee61e1415f82d31019) (ReplayFast.packedGroup 6 0x3e607c868481db040c0854077813206da03ac0ed020e03ba023c3350f59008e0c0807700ea011c01141a18e8a1c840f785ca808f05640d08037010201ec03f804707ba0744079803f048a03742d641d188be117409281d1018a2bc413f8043056107461f684510a72074425a404780f601fc29e808108ae106c22f845d008e1e0c24380410b2616b426080970f260ec418e82088947040c1264487890e06220d0c159032a13a41388186830301dc03a818100450656251819f034206542a3418182be060425944c195da2a3c1f18a8c80ef057403b4487898206aa1dec3bd090d13a60358052896712cc0cf81950d6d126e3dd833f0be1103619a878687cb0cfc3c743bd8342067c2a941cf80d6073a19cc3b71776126c1de40eb88d604c407542418eca16fc19a8756841308242f483390bb5082619f833d0f41011e08b8047030d06de10481b680ef0904206802300ea115c243807707ba10641f244c1898204745b744c188be117422b812509e6079220ac4151629081e0818206896b0864400424180ea10340ab8487048212ce3a281910d8909063c182411641128e35d85550322152a248c7930f1e0cfc2e544878abe06743a243bb867e1c0a154c3bb0551121619f86c685c70b8c3d1440d8092008c03a81950342067c2a983e50d6d01de166807687cb055c2c143bb87d20f9c4d542a9933e0f8c4ce424180ce0f6c106c13b05a60212103c2190489068e328866b03ea15da0bbc177034615f4199857a83470cfc19b869282ef160435083350d2905c622b841903fd049e01f80f300a903e61dd853a81d702ec25a826280ef04fc58c80f8808f08340238b5080eb049c2a280eb0046086c22884570cea195c03a841b0d4a07dc2358a9714fe0fec0b886a70d3e110c09c84c906ae131414e848480eb049c01180eb0a8a01240ab815d0afe1a940f386750a6e195c2a0807700ea128c4a140778a82065c32283db043611ac0988263098a121c03b417188a21a6a03bc5410d1a016c35481a300ed049e09380eb07ce15140118177048205c42b8820703ee15d2103ca7f151a081c1ee82a9052e2a220b8c40d03f22a5c1fd83fd07ce2a341f284510106081c03e81710a7a06644bd86410c92028c5cf8442881b115c20d83e709ea193c5468199040e18da120c45708360f9c33b81990c8e160422b841b0e0619dc0fa8a8d040f02040c0815e82ef115c20d854309d205dc0fc852c82ef115c20d854302ee2a5a0e8c45f08ba06d40d98209012a04920d1c0cb13260a5c58b8998824f008c075854502ba055c1f283e7034624ec09381d1081a1bd410381990b060f74120856e840f079c0b8857483a3115c3714127824e250a0d1c02302ae1b5420681a303a215d40cc85830add07460d1802301d6055c36a840d0dea079c1f283e7043607440cc813104c61314249820684830b3419f8642840f086c228845d0b060f74034855708860d5c08182410be907460f38171843611440b8824d0bf2110c09480a306ae03bc248848f096613c40e8825507fa19cc1c1866e8347008c075854502ae1b5420686f507ca068c29641cf8082061a0d1c40d03ce086c22b81ff040e068c0988263098212cc06581cf034e079406283370a7d081e354876f014e028c10385f902060c823b7c17713591bd6274864f0332160c31b46d582ae115c36a86e3883219dc0cc85830c8d05c6081810b02e11b5622b84190a8514b62ba81a30a591a761db83bc8d370ff41fd868f0d3a1a9a2a2c17b01d514de0f3821b0cea1a94235813104c61314249865708a211742c183dd00d2155c2218357020617fc120c0a301dd03ae01180eb04822a5422b841b15ba13d40df81cb14da2c144d544f58e06193c0fd85708483115c0ab815d13a6250400e84f50cae1514039824115ba14dc56545458cae2b7425180490d49128e22883fb09461a9a27ac4f502ba25040ab89d3003a2b74565807308fe0bc418b89ab01fa02e229ec45f08ba03f44e1453787fa11fa27acadd024f11440248543024e13a629b81a30c9d05de228812787fa0fec103812702ed081e29e81a30cdd03ae27480eb08ae106c54c86a4824f110c1c4805681f3021403483dc81d7008c274854502ba055c32b81e70436114422e84570cea0124352846b01d60adc10383dd00d2155c0428443024e03e41ab82630bfe15fc26280a3092603ba103c0670f0602140d58207021e2ed2075c6750d4a11ac0f380230436114422e858307ba01a42ab844306ae040c2ff812d04c6131427a849304aa03ac34f80d106f21a6a369c4ed0065151633a8541032e19141ed868d057a151234ec3830885151602486a50cae060c085854507f61a9a274c02308ae0fa4274841b0da61b5434380810d391b560af81810bed06160cc863e830311440a68181030a110c08182450a6a0152369c45708362a642a1c6770346150a34eca8f08222b5229ac00d007e1a720c2c18108a2117422b8247049a036407c853503091aa607e8619973602ca274c02302ae012427485830bef18fc0cc866a8aaf091c126804d0aad160e22e878300ce06ac02080550aaf03e421484f795e207fa274c3e9043613dc218824d02061514274853707f6150a274c1a30bee13a22a2cacf15aa2b6c14a877515a114e622f8451048e093406c80f9064a01340b685358f56))) (q (q (ReplayFast.packedGroup 6 0x231c07f802900862c5c007808d009d0b7e1ab829d051e0b7a139c29d11e100a61cd8399002e00a413988b4869b0bfc59b8479055d0b7e47488c706962372157c39707320fcc16f404f96260abc021834d009e049234ac0ff02061fa42f2887c8cff0fcc1cb83990cfd1a4e021800e8cff0bd416f466987ce20e2331c8ad053a23e201ec03d0086134a1a1c0cb0685094e1cd839904a519861db801d09961f2457a8140887b04e421e465184b21024230443f80960a2a1fec02f04f9083e570815482df083c0b743f987fa0fe437d83fb0efd0fe61fc843e82ff10b410c406180c205fa285c2db0a15192e203841889af01a426b448b815e0fd42454647949a0c14519426187a2098210ec4bd043909e6311818d07b609e210ec749043a1cd2322c6450c8e194c10e86628c8f08bc10f86e68c8b19bc39586ee8c2b185456646438b02194433582330d1116062c086ed046e1c122c0c22f0cd112e62c08a2d149a0c5c4b2443b8466119c21d84b88c7f0e24224462f88a20fba243c44f083109862378b4704c10a9600f83e3090d042608482a483bb02540ee40d38272034a18cc0ff063114a600985288a8310ac2a0435f84860d7a1aec78f0f1a0d7431543af827e0eba30ec413082e29422fbc08107e10bde2fb830b061a25aa179c2f7138a0c3417989a68c2b2b6418089ac8b0316044b5831112b9160618a83131465146e236851b07d515a62b485808a232c8c288858a8c2725cc4bf82ff12ed1846498828f053a24e2305c60b062e0c04548460b95060c0c53d46038c06240c48282ff1211180e3018317060224fa301c935060624ca2fbca33061e257218cc319167d17d64b08965052a2572198c785066217222c4cb130b11178e15c87768b830e0c1d745818b02186a2a2c293053a28a2115c12f0c2e19ac11587288253151409445818e5a08ac339412f825e08d41108660825f17ec10f8610825304bc094433d8b020cf43bf83310f1116e6571878e890b268c17f8990882b105424285c884cf11bc133458b88de0faa2b4c5690c26087c2fe4569846a088433245478a8e0a6c1488a9a8a8f2aac1478a9e8a8b04bc098812d0ad114ee04e831c89b7020428f44b186f61472077c0a301dd0826104800e832311c40c8432b865616ca1bcc09d05d90cce1bc84428127024c18d432b83f21bb2104c45f08ba025410440478666011c29d84db0655011e1998547008e12c2199c5450a760cac19985b90332162a29dc33f066e14ea2a2c54709620cd42a242a385460aa22c7cab307c62ac22c4c069056115262a486f30e5e089c30e412f827204bc09985628b071c141b486fe867b0cf419b87788b0317142e3832f0b9915ee18e838c896312c42f7456f94ee25c40e28a54896317040cc858e865717a42de81990b19026e195809a85c7043c25841298b7a04a430d409b81362dea146c28d082a0b8a2abc1fb03ee165a2a2c6cd03321d62235c46b0e8514ee29d86ca88d715143c7426388d611bc3c940ef8462098c5ac80ee8aab1d142a9c2c10e85152e118821d0c0515262a4860b04421ba22a4c231043a18522a3c7b50ece0664368454583321b0a29dc7a903321d52292c03f007a04920cec03f033913e6078805489e304345b044db8666178a074c23101d1136619d857684c704b41188262832f065c33544b1823a0212240c11515ed11a60198481096111960cc85f487ab19040cc866e84ef193c0cc8636847f08fc2fc42558d0615dc19a867e833b03d402a41978c7e065c29d419380e204920c8c139046209da011c193032211a401183d9032216220c9c5770323064c01183d708a206741f882b705a20954232819109b61114221821b06ae0df41c484f10e961d7430d83d5025203445af84d889e3115c20c83b089b7095423281910046064c1f882d10e7e0cec3a144c783ea1c0a12ac023032606741f882d1056e0f5c1ec863f0cd604c422886830cf611c419d867d08860d5c1be8255098e1a02022c04502d9131e26d83d4833b0674263802307b21b240c88748898f067434443fd8f2e1e041fe8704890b10543bd833d0f21119601183f10046064c1ec845705a2106424286c2833b064c0118b83033910fe1ff8702833b008c1f8843f033a1194234c1910b65119621f802307b2162221fc04908c90db61b683ff087d1196232819d08d206443a1446988ca008c1ec86c288cb067426381910e8e06742638191056e1194099836904aa13c427384690dd9131e15b846502660da412a84f9098e008c1ec833f0d7a12e4381419d8046064c5c1802307e215dc15b86830cd614943284193833a008c1ec81930a8a06442a445458326154a0cec53b0327008c2a2819d03260f6435b45458cd6008c1ec81970c7d1496238813106d2149425c4543814a01d22a0c381165111a6234823d079a0fec1b4843e8a7f03140f2453d839e2d4229cc53d0a72182a29ec0a3014a1c1a29cc0a70c5d0d1e00f8b8d068e00ca264c13b064909de1b58276887b11c413bc5250991066e13b8b53087906560ca819b0a821b7c33a45378bee1a1227ac0a300e913ce2ba856f033215fa260c5cb033e16ca25ac01f090f1b4c40343bd8e421d140f8879287630cfc3a34209813204920e8c1f503de192a0dbc0e101ba0bb20c0c6830aee0cfc34340f9877a03e2083c3b91751) (ReplayFast.packedGroup 6 0x67e011844d00a6008c29f814702ae05341e083ef0842067c53a8a7307c61d14390879301d6172a1e0c023161e06ac255858087430e8420b841315790e8e22f83ee83e7004c25a419f877a067c0f985b2874329dc2078a7282d301042718168873f102420d438d83f6155209bc13707190cc62a3833115390e760a3850502362bc4107439381920aa2077c47101dd0dee227841a86bf03ec07a811a818f019c12d80d906be050c5ab825f017e031a198c54706610a4e294840f052613321a0c77d033e1cfa198caaf052a2aa2196c1d703690cae00e83b710d10c0e195874685f7085c029427784ee195a063c095018d0be626f834085bb1c0437c82bf0dfd037606e800e852711dc1e04291834e2922147c937050b151451f828f1461027e05e809e84db138410942618276050a06fc16701be2d540c5425f805a00ac08d425185760dea02ec1c500b902be18b8b3b015d08b61168251134e0c444c7425185f20bec4cb422d890a26a20c9c22d07961dca0a0c0830281001e0038192842f001c292420f800e083a0f1c0070ca102de00380b6834f001c1fb4143800e10a20a0c0071615025e0038096825b001c2834125800e270a091c00709a9048600384608237001c09240e9825a08c412f80e881cf001c07889c28157032c2cd402186620cb419d85c6800f001c010859680771d0419a85b28043001c1ce83a1174e1bf2003c121000e055c01040078076001a045c3e302e500ee385801d01ce02ac1ce83a108b200ec20c828d0d6e0c7424182dd09a209a413040078242001c0ae870b01560a441c9839d07420e7c3e38b1f0af5001e003829102060e4a01dc70b01560e841cf803b10be2c7c599403b81ce02ac181831704c1001e055800700762edc42f403b800e02ac42f812102ba114c08d803b042e001c12885d502421c2c3f088af166609a40ab84cb103a2bd40a081d30365001e07381cd007620940a180068077048422e812302ae06341f64007873e0e8438581a7163e039c0e6888301160fcc13682510baa078c24a82850f9a0044149800700762ecc43f428582ba04820f1c3c31111069e055884f039a1f92090c12110ee219c1cf83a3050a0a5c43640ab81ce0714090887902ba039c12881c5034e1f840ab881d1096100c45783e3067205f414b80aa8243094438580e70396048401086cf115e2cf4268848302b2079c2a5842f0fc104860f384590242051c0f1841f0b49166e0e2894c885f004401a8627085d152e43c87fb01921f82288c1eb0e31122e0e2848a895b0664288442f803a166a201c85b038a23ea1fac1390d850a6e0cc854a85232ecc1fa839d07460a6c1488295112d0a6e1fa839d0746224c14d88be87eb11741f74293803a007c2cd4261913a2edc42940e185760982002c3f5086a0f0c2018513094212b4002404b81c210bc5d6821500962c1c14946c786d2149a361c19f0a21012e025816c8d7b0f440cf83cb0a21064616081908337119c1e6823703351206172876106fa120227cc03f09f104261b083d102111aee22b841a8b3f0da42cf46b78022205a174c2e90e050d9611c83648433037410c4223873a088a0b7c04102dd00a601487ee8d5300a444a46a780521f4a352c02911a91a8601488568d3700a446b4695805222f2345c029119d134e01488d881df04c407740e9825a03a2075c1ef01d511b603484d280b311b402c44bf80522202247c17f0489097e24784bf04bd19fe16084f586d6149a10cc1af0431138e1f68210834b010c028417382e606921a7c015069d0d5600a808b069f2cbc59b42c78dfe093c376413786aa0d3c2158390826b04d412f4059826e0b1c02c436786ce093a068c0d106c608d45ad42e185c22ab4551829515710f5e1eb83ee89bb008c1f744bb87120c7a1a4c23b09e90a0e03384e28213137425d82bb050604241a4466987a6146a331c0d904211926227844489cb01bc272459f85820f1c28d456b964e09f20c9c525032514e629c856b0152167a31ec0ff16c518ee04e8af88c7318e44c0830b131918e6186830f1549163e3d787b7066a17c20b1cae90b1d05264cb8307132100060b9817d078605240008162851301a40318288835b0fd40d64165889a0152002c203000a0592309c407083d182e24384448ba7291c1858a2a8a7f019c0c6440b881614fa2c5c3b71755138e0a6818c895f095c375449993ae27e41018a0488f30f2c2c541058276041202fc05f0bd20aec2e9405f8572017a1b2c46701a20d945ad43d98c16184a111c25b07b211820dcc40903c106a63f188a7106e095c12c825b104e11e40b9863b0c7206e431b8b6d035221420dcc22310f6096412d863904ae18ec3f381b910a206a431b41b988aa095c12c825b037222644558247048a0c0c22183890c81088e12d82570c7618f422a821b0446111432444798a0a05f4413439391d62ecc461829711410dee160868a827b036c09e837b02090b7e070842f042903be0fa80ee85930ddc1d5429f861e1fd2149c0e1169509ce183889e8053198c1cd8395005209cc454829311220d2c44d867f09c6125c24c8513053e19a4164429f80e60d2c44d869500ad09ce014889f053e22a2014c02905360a74474404f81c6015a014c2730cc60e4c16f82ff069a0abc009801509c612bc129829d051e1fdc45a87bf0fba)) (q (ReplayFast.packedGroup 6 0x114422240e18efa1cfc25a80e088cb11942ff44d9943e285c14a8a1a899708c43294185830a1a121eac3d50d1d0386070877087f305fc1fc8193157d00be017800e898f0f4459244b58cfa0f2c3be41cd8c560b04314408b839a12d423f890b125a243c49783b7011512d625a8aa28983245c4d9801d0399043608684c11329073650b847f122d043626381cd13262554481810d1291131e4e48acd126a04344f844c1839a2b3a25acaa1125226fc08689e287d304bc32f82270bf1082e105822087bf1acc38981990ded0ae6314874301a21e2a128c25105721a7a1deca1f149a292c4ff800513b509ee1b4827a87432e6405a435b81960d6a07bc0f700ad02be0578a4c85671c3419a871085230fa41de427b86b21d8a11dc27b0e0504661488b9c81cf0464073400582ea00120b9c13b07bd031e02680c6821b0f8c0b940e7821a039a057ca2d12ca02bc4ff420b847604bc112860e816302c4007418f8566063a0e3c1c704150ac61d08703037b06f42b7427f940a28540e189f8838f09fc4b581c7144909fe0e481cb12b509ee30281fb0ac1082e5028a15039a25620d8c0950361076613f82b082430764105812084f30c2c0d4406f8636024c177406d84f201b4037827a8127024c19041c18382261455a81c514b509b657282c505821572059c26d0a21023e2dc82c10bc502360598619011a023c20942218dca1bb4110860685370a6c0cc86af06761612205c9531302262448084a5128d07060e0896f039a29a20e0c1c1038626821ebc4c114390de647e8919122602bc49142fb943e27044958a9f13d2129455b42398e8a1e5411c862a836b102c0da8af8836f2eb41bc81b7042106d61bc8bad0789026604c81b481ef03dc17d400781f603d400342d585aa0fc217fc615158a269417f899283e304044e741ed83da07c40fb81e90e4d016e33e873f0ab61e0402d877083db07c438b81ed0ea10b561eb82d483e31c0c37781f10db506f60de81cb037e25b20dec98d037a297a0cbc165032d0f0636c84cb07810c0e181855709b21c0a244c17d067105fe0bf84b4887f1224263843f0b79131e0fc81f50ecd12f6216824489131c0c37881fb0b3910fe0fb85ea87b710fc1ed82a1098d10fe5408a93052a2a2a1edca7d053229e2010c02109c9033606685a080b7016c244430581360b520c7c3db00de063a17cc4cf081e0be2133c13104cd084e1e58a12808b019c02240dd842608540b380dc84932dfc1244149860a052210ec4bd043a1c12159c43f056514e618087028983258c0e68a4685730ae43464095812a13021a0c95b142e289405789fa862b048c05a42fd82ca19f2116c341045a0c5417e452988121062292c165091d0eee32a83bb0ae10b3e0b281808133026404a82cf03650d464ac8a15038a27e2124c351049114662e286fb01461892272c8a50b89122e048853a88b30a9c5a043558a322454272414b829618a2183c64706160c1c51643018c3a28442078a14828301f40a042bb85761af2002c1c30009066e1b0819a847f0c041aa417f82fe08fa057c015015d03460b280d083ab0c5c245417982ca075206fc16502f101ae03580de841b026c106436f85e214e2184c63106de18b2182c30508b10526184814888b30c2c22c4511863a0c841bf82ee8a0f2ad454e8317130913a657881e0862716cc051861685fb0bf41898ac689ab135450644e383f21d42270c1f703ea177226cc1f50b991356509829d140d067e0cf84d50b3a07a42d544d583de07d436e44cb8db207a40fa85a6898f0a5c54344c18132046a0b9c01d076e05ca1b7c36f06e61e921a0cad706822b0c11644b58c0e1bb411c8704890b025c176446183f6131a11fc485047e19e2168c40704a9026e1f882d10136118432582548967097c0ce8127089112ae026800e892b0b8c130c24d04c2091a061c0c30851123e33e84d90d05121611982310c01118604d8b8303010ff6247824c87bf01340f2c25915e2003c08d809903c90d6e2eb85d906b6177a167c257023509b60918097063907ce081852280ef01dc0f2409b83e6026c31784450b0107ce1f8809b07be05941678a21142e01cc0f98a1907fa26cc1db8081122e004c00e886883e7285c03981f30102245a0eeca23142e0a5c50d417f845e08ec11e86208137026c5c0841881370fc423081270746104c0bf862f013607fc05e826c813705fc5c085f705a20b3c0af83fd049a013404d417f88c217dc09383a308260fbc085810303ba07fc12281d702fd07760af824503ba05fa238c297141511864a883ec88bb01fc22e40cd819a033c47e432d865a1c3a22fcadf048d117603d81230b59116618489a888a71aec29f444d8c762bea217c15d084110a60268b1a865b17a40518632842f085c02a426d848e0cb4136416589ba0594259441788820482209c08300fa046a1fbcba5016505964a8816486270c4c1164341845a0c5c56b419f8de214442de416582ca067c01184e90315067e0118b0e82cb03e40cf834102ca090c0d54165804605921a0c067068205641fb434180ce067c126813b048e059c12d8023020603f429f8157029e003c04b831f09820d04116860301920f62175c09705d5100e3a785db03de1c92184c30d061e0c24564403b80761d0a1fbc02303190f0638a81eb0b65067e0cf84dd0965) (ReplayFast.packedGroup 6 0x124243820516522ec41f78327056a0b5c10e833080970bc42248059018a1c6c0da804b0225047e4fd8a25037e2812025c04b05c1044e22483bb0b0605941de404b822608f402541138a9a089439c85b1067e1cf202cc44902ee0ba403782e1047a2eb411285b10e7a0cdc39b404784fe06ec0e48198800b001408983ad01fe0fda002c4af00b20e8c08f845b04b6001418c8329170a011a002c84704f22e843f18847105e20d440f8005108501665d081a90746096c3f184af02fa065422a844704ae096c423882f107a207c41a8311086e080c00287390aa21cec02c86b482fb12bc3f18ba10746096403981c102fa079c43a417d88aa111c12b817d108e20bc40f8835038610dc5c9417d835214140be8859109a2084252815d0f8905f60d48455088e075c0be8437087223da0ebc5051046221c43084a502ba1f2a0bec25b02fa20ac0e183de82fb141412b825b02fa080c35a41c183520e8c282883d0fc620a40be807304b2239423e87d501020574469886f170e0a420dbc70f0136153a0dac0d90e3608420d3c2f3063a1dfa02dc55b0ee20af402d419d862e2cf20ccc19914c229c4150829714d607cc53241999406297c0cc8a5902ca09745378a7107c6137433a419994de057442e801714e2057449381571376280c1f1833904e205f44f0418582ba005a0b9c5c502e6138427141738e0607ec377416f896a0fba0b4c37b0885058e12c8b8503fd046618282d2821b0b2c27e408d81fe0232073c07d01ce104a078c09b011d022e335809b030901061e6810c802f01040458163002e02c607f8448802f058c045813b002e010404d804d01e20b8c08c83250c7a02c404785250c8628720b1c08b01fa0102045c3f7008100ce01984ed1715005e0b7813b02c607f4020809b00e601f4073804d01fa03fc0918449016a003c1788b09002e097c169871b164e05a4321808a82df023402040eb81d6167409886f082db04fc2e0416b870611220b1c04102c60fdc27c804d01fe0ebc1718119016210520b1c04100fa020c04680e70236013427b4143827e01a41668084826f026c2e582c10b9104be3a182350c51049e34282c10d0504563a2862b0f1a0d943ca410d87961db2075c13302721652060c09b16e102ce343865b0cd603ac2bb407788a205bc587404b845215cc332833f0ccd010602582f100ee055c039804109e202cc26080c1020a0e2432140c18a460a3a059c2e309e2026c0b280230a7e0fb413b80b3018204ec0268105034e0c94007838504a2122c0e040c182ca09dc0bf80af1662089c118865e8167059404d81630d09026604d82408083012c178807702ae01cc03e8083013202cc1f681ab008214fc2288023098205fc06c8143042a2bc43d540b385e201cc3c180c1098205fc02680b3064103060b280c102fe127c33187b30285030604d816504ee13cc039840b014602bc02680c101670d7c05f80b28183041457582e0815f059423285f881330adc02582f100ee055c0f38073096a11241c1853f06ae0e240ce805500822cc404c822b0981026604d807302ca13cc13b83e902ca102c05185f9087a17f2025c07702ae012c278809908920414093409980960b8c03b81570132049c026835f0a0205b414480af051e026c039816507aa04542798277021a18440db80a70026145c17f82a9065502be03980af0a0e2ba40608a2112b626cc48b80110655030604d807302ca13cc0608276824f026c0bf80af024e141c1f68ae90a7e0dbc011895a8133012c171807702ae12d429f83ed01320e1c09f8216813313c459884b50a7e0b8c04c80fb06be0c94144812f0c8a0bdc04d807302ca13cc13b810d04a2184405380130552252c195899c825f18e405740998a7e026c291846d024e15a4097820b0a9208843368099057e0f5a093c09b00e602bc2838ae906de102c4ad409985360a8a025c07702ae01f4025844901320b3458b8127020a04f406a80d905da08b432280ae824f11240bf82e0815f01cc09084c0813302640828aeb01aa036c06c82ed0a7a05ac08a822d0c8a136204cc07300aa05fc02082fb0c720c22025c08300fa01dc0ab81e7013602bc0ce8413026e0b34025804d027a02fc57882e703fe026417984870242085410f404b83ce0e3c02a817f07f2073c31c81fd0096049a09bc19d0826020c03e83910716038c02680bf15e20bac04c82df0a7a05ac08a85150c8a0d0208ac09b00e605941ea84f304ee127c060c0a7081502be041807d00ee055c0f3809b096a14fc0ce83ed166202bc1668b4f090a0bcc09340af82ae01dc25a853f07da0674209808300fa182c0ff81db036a2bc4060817305d6010c09b4077822a0c84057811500ee0b8c04d826100d20ebc047852503262912057c1150642045403b8157010601f41268261048e038c02680bf15e20bac04c822d16fe2c4c09085f5015e0de428e835a8243026c0cc4115894601de09083210242273c03b83af0832105203bc1570242042c29f83ed139e10640ff81d7022a01da0ebc41303ae2bc402683fc824f0f5410f41218206148c2208055024e0104288824507fa14d40908023051d1446041821700aa049c020824507fa075c29a44f382ca026c27943d582ca0f520ccc165004619bc347853f0332190210fc67d0e7e1cc410f80e089cb1c141e38700896b)))) (q (q (q (ReplayFast.packedGroup 6 0xa402e80c700a20bd418c868a80bb1aa4063869b00a20174353801300fe0d34345407f852e0d2c34a405d818e014434d805d00520374345807f01c603ec07a8103011612fc21a81d50d42027434982970d2901fe14b86950086069403d807f011e16b206ec2af092e0a5c28986950bca010c58084be80bb031c07f804900ba01fc03840c78d361a9415086a8816f059441c40ab87320e543fa829f068502561858050810f0c2c035c399072a01aa03bc2f5113501b659b8aff04a501ae17c8b3680cf0b343b8405191f2212403384d300d6232c153839b00a21f7c15688f507c60fbc3bb406b852e22b2033c8b900ce11d427f806b10360ee447a8819109101ae02881590fbd019e12988f480a322b414b88cb09a6212415088ed0086019c028807300d6050445c406b80260a9447a406781c603fc013834b01ee238201cc73f0d8201b417e806b0072019c0a6801701561352033c0671642061a036c73f0d8201b401c806b00ce00dc03f80b702b22c9c29f81210ad614f40e780f1041208042d689b5148e27f451a8963010e07140d6849d020d01b628f803980d6031c04d82b700720b3404a8077080601b40b283cb01ba04c40f782bb0e4503762b384c70b9d02ae08d85a903d2166203bc1e700ed025601c80c7059a0bf404d80e08073025400b815b00710256210841480ef0534229817280db19740f7857880d701ac033853d029e01dc035806702b2025c036835508be083203bc06b00ce14f409d806701be01ac063814d01560254040801700ed025609d8067029a02ac06f850102b601de0de86fa80d704ec0638067023e053c03b806b01be003c04a80dd089e048c0ac85008247020400b841d056101de08f814f0276019c1218123009a040c03b84ab011e09241458017029a0f041ed412382b2047e09d80670a7e061c22b8167032e00dc08f808902e2106c19e40c78436031c091812c818f191409280c7025b04b411782370e1104b634882330ca504960928235099504962fd822f0c11048e25a853e823f00dc0f2411b83de1c7a08bc1650792146a088c449097a110a012c1630049039e0b184c881bf058c18a40b782c602da064c1630309030e0b180e6815b058c061401782c6005a055c1630361027e0b1835e812b058c04a409782c602b2048c1630965023e0b180968117058c096408982c62c6a038c1630249018e0b181228097058c08d4031924203244b4400b82c6002c03883148057012c0474007835e13a2000c981000e24040ac895b131626241f189470056254c34e84ff09422bd4000402b80c609c2003c98b00c6256c4c483e304e2254c003848902ae251a003c03102be058c031895b131626241508987052e260c14e89850eea010c4b8805101ea03ec1f1802b0112022c578839d0556001a045c98b00c60a844c3802b02a902260a683ef0341018e4ad81650136262c0bd898880c3008c07c8b0f00a500ce0be83468023058c03d801702c601745be801100ce044408b809b0332083c0308537006501860b18067022e04440cc820f00d2026c1ee83ed00ba2df4008806500f601f408e85710cae018404e86d70372113c1dd8207075d01860b1809f035e077c0308653063e040c20b824a80c30f6428a83930c0501760308089002201745be809100ce045c1f6821103321934031819d093102260b1807b002d01760b1807b002e0174031c06700a5018603383ed16fa024408b80fd07f901760cc806716fa0244031811d0222045c02e4047808e047a02ec163041e06e4306830304fd0046033811702ca2df40cc815702ea022400883ed006603f458283fc8067047401981b906060d42019c09d073e0c040d3401180ce01a45be81990112055c008844d050100460ba80630c1a0474039807d00ce01a403d816516fa06640ba808902ae051c03081b903a600cc02e8011123e0ed448d405d94860ed451a401180e6022c5288967146e2804008805d003e11a2045c09b076a28e45048a3b12be0f8406484110bdd00ce0ab83ed0065018610d8165035e1ab437c86e500c2058425484a701bd00ce04380328113058c0888117041d00ce0198921123e247448d8923122624341e1826b10e605141d940338066290c5228a35141a27f452389dd13b20f0c13583b302ed00ce05580890066257414e89688113294c14e8a328067004401983170112022c4fc4033940e289c2088032815729444b38a01015628ba0bac16500fa05d450e8a23053a285a0bac19902ae019c1f68175033b058c0ab806900ce044408b809b07ba083c181837b03c505d60b28a1302ea275a0ccc07b032f058c0c2815e82fb11fc197803282c7096c029817d02c620c20becb8f03ce2e1a0bbc4111715022e064808a803b007435b840f09da2bca044c19d09a212340444141854e2c5a044c089074d00ce00f8032823305e41e484630a19044e168818081ef032c11f40c18182026c5ba4005800a1172063c13b018d0236002808c818b00140a040ad827610a2045c1cb01590166215833280a7065c0b2808a8097026c2ac4039964e0462012c081004900b605f840c804f25ac0118165004e0fbc342402792d626b41f189ae804b00e43ff8025004e0d7a015c1470a0a1ff4015802d06bd0126138805707422c2407f83a10636014c021800501ee047407e84490096) (ReplayFast.packedGroup 6 0x102413785e9016605e459686c30a12179c09484e706da1764003c37f006e091c00384aa81670f3c1e982830b1902ae0d180c91426026c34280c900a60adc20280b3140d027e3a9833b0b85024604d804102ca09340bf8a2280fb01f402680bf013d003602982b70136024405587b1080e00343b040bb879e0a0a05cc09b093502ae04d8685015608dc36340ab813618d405584f4816f026c3be8669007102d615b813901120da42c840b3878e0a8412786788123026c2c74053804e0324166815f01662c5c029813f012202d41cf8302816b281c2388a128123026c1e08155142602440c940b3859a0324013815f008a05341e08a0714262c5c23840b18be21e9c19d87b6815b0acc2d140ab81361a1431a82350ed9029e37881b701121ac2051c61b01461bc2036c09b008a2e22023c0a7008d007e11d801f03f201b2052c38d0a0502860518024813b05941f38684812b08ac216817e811f05941e48030811b0e94077408b8012054c5a6408987a612b2043c09b092102161b9847a81070324024407f846208bc2fd40638106018a006c10f00fd001e006800681070114279408182ca11e203fc11d015901ee203848080f30b6c0284077848e0014122407188c217cc0fb85a280db15b40fa861e80d7172c033c33b0f1d0196022805280c70594296857e808b0114011800500cd011603282cf004e01140328063004614fc0a78147161e0a0c04d81651632050c34386850d1202cc062867b0176086c0bf84b7027a0424340406796422c3a032c027002e1082031c16500460a0c32d406182ca014603085d300a2290a030c15d00c1014648e8a2b00a2283452382690cc226d42668477099e137c0bb8411146a033c311832306890146515801302ae26d41db8051148d0186506805d88420c0a028ca2b0ba62cdc20783be809f162c5b28b368043008428c4027804e05940ae84db085e0c0c5098a11009e0f8404d879307ca04da027c42f004e0c0c0b2815d01022832013c15d09b6009c089841e804f136c0c0400181720002012c97312fa009447f897b12b20f8c1498026804b013c4ba802512f225cc150897c809f25cc14e897c808f0ffc013404582ca15da014c09b00ad008601080290ac900de09d8b11095500ce0bc823d165614aa014c0a50152165a010c0a5014e181a00fc56d0ac607dc2b0401d805201e2002c037000a007c0198101003a05bc0ca401d8042007c0198101071200745ae8046804300cc00e8021008900ce00f81030066001400e8037032a071c3248045883614e200fc01f006e0074002843101c60114224810b02d2090c1f781b3032a12e4027832103d9013e5038a1512b207544fc4045803e00dc00e80050892273c085816904860fbc0ca84b9008a281c5078b73052a282a022c04515f607842748173017a010c18f854105dd01161e284bb02e500de022810b008a013c01b862f0885013e022801d139e2daa01bc01d000a2b7c01b8243009e164c28582d915ce0b3c506404f803a05a4022c103006f00145cc8271167212d40c5401d803a00ce0b780ed07dd007656f800505b6055c0ae801f000a2b7c13680331486291c4b189b5003a2472019c00501f100860f88648800b0084002807d009a020409d84490216090c079803303562c3c1ce815e8067020400b402195be001404081030712013403e809f017e005c324841d0519007e07e80b0800b0014022800500ca014413e800500f6013c04d8061148628d4515891d0026007c0398032800b04ec0428037009a022406b800515be017408283890041017609d8085009a013c02885ad011e13bc143803701122b7c081825502ca291452082991479014609d8050809f04ec027805180d2021402880f3020600dc034804d027616b4044808f03b22bdc5894051806e01a4026813b000a035c044810503b20e04589404f95be03c2014c05100ba00a413980950053018c014804f05422dcc14a88c6809f0174014806311d20a5c5b988c08053018c02e8051072e0e54454889f086600a4275804f06e900a6031804900a211d401488a900ba227c14c88910866019c1cd8397072a01ac44682a706421e6c3cc80590f3901ae1cd82751145019e031805d00ce22a444f829916e62242033c0510616018c02e80670fae01ac02487f080d701744748029002a0a5c4608459116601b4473406780ce0a844788051002a021a033c063054201243fb406380ba018c03b807f0051018e033805d005201441cc806b1152227c3f4808300fa10cc41c806302ca02d40388b03018618fc056869680d7022c028830b0026014403582a111cd022e009805111d20c4403588f080ff020403f406781420174014839b072a052419080670ef501fe3eb82a10fb901de01480810f9d01760148051072e0e641ca805d00ee022c3f4830f00fe02043e780cb011a17642f382e50bc102361cd8397059a17441bb85ce80ff01fc02b407780ba01dc3f4808b811a00a203bc05100ba01dc44d82af092e144c1f988a90bca21f404584011145022e02e805103962194064818280ff014402e88a9020621f421a80ff0fd20c3c05b807f070a2b7c348407f872e0e5434c83810d45017602e8029011a01fc00980150f8101fe028830b00d62cdc26784df01561f04028830b002a01ac3ed405d804a00a6028805d061e)) (q (ReplayFast.packedGroup 5 0x17c05082dc80732a0404e8a06806f00440138007092900ce0b28aed0d0900c600b809b014a017a00bc007002d0096003809b00c21a1200fc00d00f1002e5c8800a802f0144006c06509ba03e2003c017006200340038053056e079c002801f02220d5c0128527073e067a012c21b012a111200bc027006e00cc00b8039001a014c013809b004a0cb450980cd079615f201cc031001a001c15b824f161a0d9c1ab84c3089213ec01c809316060c8201cc03100a60adc04d877d00720f4c040848e803f00c4006800700a6026c002843f003e1ee433f807f003e08d41dd403180a600c42de80370146026c3b28673001a0f2c0198968806300c4019c007000a0fda018c0310b2a00cc01b8312806715d404d85bf079600344b44031806600dc302864f01361bcc0068053004e0adc1e5836b07ee00c41634033806614a41d84037800a001a019c66b013600cc0ff85a5006e00341094037867e1daa019c053004e005c309803a801b0594036809b0d0a018c029804508d6001c00280af001a0cd4338833f0c9619da006c1f50321001e04d80c9000e01b42728a130136001c272805301d601b406482b7001a1bdc38887130b4601c40f786e1081209bc01986b301120cec056821b02fe04b403e80368067009c0c480c500610036006809b000e139403680c900a6009c15b8033008208dc363819f087e167438784090312022c062808e8083001c036809b09ca003402980270de21bcc2ca809106d2023c07f8a4a8067014c07582b7013601cc01986f10de61aac1b483d3022d00ce11b86c7014d0036029800701d601b404d86850c9e19542b886590b3e07441e783d3050618da003c065019202ac003800d079a284a006c0070156032404d800d0082284a006c00700a60adc04d80330f6e093c05c80b106b20032019c0ab000e032410940078156014c15b809b000e00cc0fa81e9045e03042f685f10b5e149c1fa80bb016900ce02982b7013601043b4876d0b8604cc0f5871d00660cd428d875b013e2d9c13d403381361db41e783d305061afa003c053013600cc0fa8097033e1d9400383cf07a60a0c35c4007806607d404d8053012e1d94231843f033e1024064826f015608f41e682b7165a0fac3ae850f0a12124c273836d0e9a001c30d83730691001e0648006812f00cc0fa80ab047a0f3402982b701360da4099833b168a16dc05b844b022e06843af8b67013100ce0558053056e026c05980910b7e00cc1e783d107a616d42c38069031a053c04b803a806716f41b4823d165a00cc08c85bb07fe108c2e28427007502ce055823d079a032402982b70136119c363819f087e) (ReplayFast.packedGroup 4 0x172c00f87950106011a00fc0110efa2b7c03340018e0200041188744800300443be87010152038c0004011801a007c008802384da01e2008c7450b960044011862b003e0d743c780ef0e01008e00b8007003e1e3c008878d0056162402686850046035406c802f0e66063c06986c4804700b400fc01f0e8a098c008878d004618ac068868480471d142e580110f1a2b7c3ca8425003e1e4c1b0870107f610ea00fc0110f1a0034584862b003e0e0c3ca83650e89007e58485cb0e8a007c0118794803f14842af874507560adc584862b00221e340068363003e079c0b5821b08f6131409a401f8c2601ba008c01106ee007c3ca842b0885007e0088b090b96008c3a2401180221e3c1618073003d00462af80070e8a00443ca816d004900462af85cb002e004406d800708e600b62e580170f1e00ac073804d005900962e5878f010e0cd403d87868047003431580110262119c218823904ca131401280850abd00460988467001a10c411c8265098a124c31580230efa00443c7808d0e01008e1b88542802300342188115056e0b22007c0570136001c00b800f01920f0401984d4801f001c01384f100220b8c025813f019200dc002801702be01dc1cf814d02a210b41f683fd04322c140078043006211b401182848063005c04d80310296))) (q (q (ReplayFast.packedGroup 3 0x26000852e800f14c4000c007013600040054007800e147c00b802b001a002c0f38017058204dc2a9826708de1314249801100d2005c003809b001200fc021804d007a049c0ec81cd025e0ae4228835316920d5c1be802100e9004602a8007004e135a005c05d001a005c04d8039053a284a002c011000a2c24014400580220fc45c0862f0446043404d800d000a0bdc18383a9001500160028011021a026c02d401181360b52002c00500510006000801100d61df2000c1e70d0a1d140008adf0b961e5409884b103361e32000c62b00021d140f380110efa0034380824d01d201643c64001800218ac38080110efa) (ReplayFast.packedGroup 2 0xc028828f0a46007c2e2800b0f3e0b04003400392d2032c518830d00260adc0048003166e13442418034800728c418680cb1082000c00c801b069e038c095801d0a46003c07281dc803f0014028828f058a0b0c291877d0f3e17a2008cadf002100060008022802f000402440118002015a005c0010a65)) (q (ReplayFast.packedGroup 1 0x3400281930005000600280008007005c00380031241001e4b48a31000e05745094007861a0054527804f02b226da001c017000a25a4518830d0196) (ReplayFast.packedGroup 0 0x680010022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15071 : (runProg 6 (evenMask 217) (s15071,get4 s15071 0) p15071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h70 h76 h82 h86 h88 h90 h96 h100 h102 h108 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u86 86) u90 90)
  have u114 := (R (R (R u82 (R (R Z915 u66 66) u81 81) 82) u86 86) u90 90)
  have u20 := (R u84 Z970 84)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have good : Claims4 f s15071 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6242,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1447,(R (R Z7498 u88 88) u116 116),Z1447,Z1447⟩,(R Z2989 u50 50),(R Z5087 u86 86)⟩,⟨⟨(R u70 Z392 70),Z6507,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7650 u98 98) u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3357,(R (R (R Z5377 u36 36) u86 86) u100 100)⟩,⟨⟨Z716,Z6737,Z716,Z716⟩,Z2145,Z3794,(R (R (R Z5548 u36 36) u90 90) u100 100)⟩,⟨⟨Z1168,(R Z7118 u98 98),Z1168,Z1168⟩,Z2384,(R (R Z4950 u76 76) u86 86),(R (R Z5773 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6298,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1503,(R (R Z7519 u88 88) u116 116),Z1503,Z1503⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z5147 u96 96)⟩,⟨⟨Z459,(R Z6556 u98 98),Z459,Z459⟩,⟨(R u38 Z1941 38),(R (R Z7694 u98 98) u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3517,(R Z5413 u86 86)⟩,⟨⟨(R u79 Z753 79),(R (R Z6804 u88 88) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3874,(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z1198,(R Z7157 u122 122),Z1198,Z1198⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z4977 u76 76) u90 90),Z5847⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z6393 u88 88) u118 118),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1520,(R Z7548 u88 88),Z1520,Z1520⟩,Z3213,(R Z5320 u86 86)⟩,⟨⟨(R u79 Z555 79),Z6615,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u38 Z2044 38),(R (R Z7752 u98 98) u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3616,(R (R Z5466 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6881 u116 116) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 (R Z2263 u36 36) 44),(R Z4796 u86 86),(R (R (R Z5711 u36 36) u96 96) u100 100)⟩,⟨⟨Z1294,Z7349,Z1294,Z1294⟩,(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R Z5010 u76 76) u96 96),Z5959⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6450,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1628,(R (R Z7596 u98 98) u122 122),Z1628,Z1628⟩,(R (R u127 Z3263 127) u128 128),(R (R (R Z5353 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z6671 u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2105,Z3697,(R Z5520 u90 90)⟩,⟨⟨Z1025,(R Z7087 u88 88),Z1025,Z1025⟩,(R u38 Z2356 38),(R (R Z4907 u76 76) u90 90),(R Z5745 u96 96)⟩,⟨⟨Z1390,(R Z7422 u122 122),Z1390,Z1390⟩,Z2871,(R Z5043 u76 76),(R Z6028 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6256 u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1479,(R Z7503 u88 88),Z1479,Z1479⟩,(R u127 Z3051 127),(R Z5108 u90 90)⟩,⟨⟨(R u1 Z414 1),(R Z6528 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z7664 u116 116),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3399,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z732 15),(R Z6747 u122 122),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u44 Z2149 44),Z3827,(R Z5571 u90 90)⟩,⟨⟨(R Z1177 u88 88),(R Z7125 u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2393,(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R Z5777 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1507,(R (R Z7523 u88 88) u98 98),Z1507,Z1507⟩,(R u63 Z3140 63),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨Z478,(R (R Z6563 u98 98) u118 118),Z478,Z478⟩,⟨Z2006,Z7705,Z2006,Z2006⟩,Z3538,(R Z5417 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6829 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2238 u108 108),(R (R Z4565 u36 36) u100 100),(R (R (R Z5653 u36 36) u96 96) u100 100)⟩,⟨⟨Z1236,(R Z7169 u122 122),Z1236,Z1236⟩,Z2495,(R Z4984 u76 76),Z5857⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6399 u88 88) u122 122),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7556 u88 88) u122 122),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R (R (R Z3229 u118 118) u122 122) u128 128),(R Z5326 u86 86)⟩,⟨⟨Z579,(R Z6624 u118 118),Z579,Z579⟩,⟨(R Z2055 u36 36),(R (R Z7765 u98 98) u122 122),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3620,(R (R Z5472 u36 36) u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z7058 u98 98),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2319,(R (R Z4803 u36 36) u100 100),(R (R (R Z5716 u36 36) u96 96) u100 100)⟩,⟨⟨Z1301,(R (R Z7361 u98 98) u122 122),Z1301,Z1301⟩,Z2768,(R (R (R Z5017 u36 36) u76 76) u100 100),Z5982⟩⟩,⟨⟨⟨(R u79 Z335 79),Z6458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7617 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3270 63),(R Z5362 u86 86)⟩,⟨⟨Z694,(R Z6695 u118 118),Z694,Z694⟩,(R Z2131 u97 97),Z3739,(R Z5529 u90 90)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7093 u88 88) u118 118),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u38 Z2362 38),(R Z4917 u76 76),(R Z5749 u96 96)⟩,⟨⟨Z1395,Z7440,Z1395,Z1395⟩,Z2878,(R Z5051 u76 76),(R Z6131 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6280,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1494,(R (R Z7509 u88 88) u116 116),Z1494,Z1494⟩,Z3086,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u65 Z440 65),(R Z6539 u98 98),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 Z1926 38),(R Z7677 u122 122),(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3454,(R Z5402 u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z6791 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2153,Z3832,(R Z5583 u90 90)⟩,⟨⟨Z1184,(R Z7133 u98 98),Z1184,Z1184⟩,(R Z2400 u102 102),(R Z4965 u76 76),(R (R Z5784 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z6354 u88 88),Z141,Z141⟩,⟨Z1512,(R (R (R Z7529 u88 88) u98 98) u118 118),Z1512,Z1512⟩,Z3177,Z5177⟩,⟨⟨Z492,Z6576,Z492,Z492⟩,⟨Z2025,(R Z7715 u116 116),Z2025,Z2025⟩,Z3560,(R Z5427 u90 90)⟩,⟨⟨(R u15 Z764 15),(R Z6841 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 Z2246 44),(R Z4747 u76 76),(R (R Z5665 u36 36) u100 100)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z7305 u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2505 u108 108) u128 128),(R Z5001 u76 76),Z5867⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R Z6410 u98 98),(R (R u70 (R Z295 u66 66) 70) u102 102),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3254 127),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100)⟩,⟨⟨(R u15 Z622 15),Z6632,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2076,(R (R Z7817 u118 118) u122 122),Z2076,Z2076⟩,Z3641,Z5504⟩,⟨⟨(R u84 Z951 84),(R Z7067 u122 122),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2344,Z4848,(R Z5736 u96 96)⟩,⟨⟨(R Z1314 u18 18),(R Z7393 u118 118),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R u63 Z2814 63),(R Z5031 u76 76),Z5996⟩⟩,⟨⟨⟨Z349,Z6480,Z349,Z349⟩,⟨(R Z1786 u36 36),(R (R Z7632 u118 118) u122 122),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3274 63),(R (R Z5367 u86 86) u96 96)⟩,⟨⟨(R u70 Z702 70),(R (R Z6703 u116 116) u118 118),(R u70 Z702 70),(R u70 Z702 70)⟩,Z2136,Z3759,(R (R Z5538 u90 90) u96 96)⟩,⟨⟨Z1078,Z7107,Z1078,Z1078⟩,Z2367,(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R Z5761 u36 36) u100 100)⟩,⟨⟨Z1401,(R (R Z7452 u98 98) u122 122),Z1401,Z1401⟩,(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128),(R Z5055 u76 76),Z6155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6290 u122 122),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1499,(R Z7513 u88 88),Z1499,Z1499⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z5141 u96 96)⟩,⟨⟨(R u65 Z449 65),(R Z6546 u98 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u38 Z1932 38),(R (R Z7687 u118 118) u122 122),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3465,(R Z5408 u86 86)⟩,⟨⟨(R u79 Z749 79),(R (R Z6796 u88 88) u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2169,Z3854,(R Z5604 u96 96)⟩,⟨⟨Z1191,(R Z7149 u116 116),Z1191,Z1191⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z4972 u76 76) u90 90),Z5818⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R (R Z6363 u88 88) u98 98),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1516,(R (R Z7537 u88 88) u118 118),Z1516,Z1516⟩,Z3197,(R Z5314 u86 86)⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z6599 u122 122),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨(R u38 Z2032 38),(R Z7728 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3591,(R Z5460 u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z6861 u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u44 Z2254 44),(R (R Z4788 u86 86) u96 96),Z5704⟩,⟨⟨(R (R Z1287 u81 81) u121 121),(R Z7330 u118 118),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R u49 Z2610 49),(R (R Z5006 u76 76) u96 96),Z5871⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6438 u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7577 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3258 127),(R (R Z5339 u86 86) u90 90)⟩,⟨⟨(R u79 Z647 79),(R Z6651 u122 122),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2081 u100 100),(R (R Z7841 u116 116) u122 122),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3682,(R (R (R Z5511 u36 36) u90 90) u100 100)⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z7083 u88 88),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R u38 Z2350 38),(R (R Z4860 u36 36) u100 100),(R Z5741 u96 96)⟩,⟨⟨Z1371,(R Z7404 u88 88),Z1371,Z1371⟩,(R u127 Z2841 127),(R Z5038 u76 76),Z6016⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z6492 u122 122),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z7644 u98 98),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,Z3324,(R (R Z5372 u86 86) u96 96)⟩,⟨⟨(R u70 Z711 70),(R (R Z6711 u118 118) u122 122),(R u70 Z711 70),(R u70 Z711 70)⟩,Z2141,Z3764,(R (R (R Z5543 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1097 u6 6) u18 18),Z7114,(R (R Z1097 u6 6) u18 18),(R (R Z1097 u6 6) u18 18)⟩,Z2377,(R (R Z4945 u76 76) u86 86),(R (R Z5768 u36 36) u100 100)⟩,⟨⟨Z1410,(R Z7489 u88 88),Z1410,Z1410⟩,Z2977,(R (R Z5077 u86 86) u96 96),(R Z6164 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6244,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1452,(R (R Z7500 u88 88) u122 122),Z1452,Z1452⟩,(R Z2990 u50 50),Z5090⟩,⟨⟨(R u70 Z394 70),Z6512,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u38 Z1873 38),(R (R Z7651 u98 98) u122 122),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3359,(R (R (R Z5378 u36 36) u86 86) u100 100)⟩,⟨⟨(R u70 Z717 70),(R Z6738 u98 98),(R u70 Z717 70),(R u70 Z717 70)⟩,Z2146,Z3799,(R (R (R Z5549 u36 36) u90 90) u100 100)⟩,⟨⟨Z1171,Z7120,Z1171,Z1171⟩,Z2386,(R (R Z4951 u76 76) u86 86),(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6306,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1504,(R (R Z7520 u88 88) u118 118),Z1504,Z1504⟩,Z3124,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z471,(R (R Z6559 u98 98) u116 116),Z471,Z471⟩,⟨Z1983,(R (R Z7695 u98 98) u118 118),Z1983,Z1983⟩,Z3519,(R Z5414 u86 86)⟩,⟨⟨(R u79 Z755 79),(R (R Z6805 u88 88) u122 122),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2189,Z3875,Z5625⟩,⟨⟨Z1202,Z7159,Z1202,Z1202⟩,(R u127 (R u79 Z2447 79) 127),(R (R Z4978 u76 76) u90 90),Z5848⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z6394 u88 88) u118 118),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1536,(R (R Z7549 u88 88) u116 116),Z1536,Z1536⟩,(R (R (R Z3224 u118 118) u122 122) u128 128),(R Z5323 u86 86)⟩,⟨⟨(R u79 Z556 79),Z6616,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z2045 38),(R Z7755 u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3617,(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6882 u116 116) u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u44 (R Z2264 u36 36) 44),(R Z4797 u86 86),(R (R (R Z5713 u36 36) u96 96) u100 100)⟩,⟨⟨Z1295,(R Z7351 u118 118),Z1295,Z1295⟩,(R u49 Z2707 49),(R (R Z5011 u76 76) u96 96),Z5968⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6454 u98 98),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1629,(R Z7610 u118 118),Z1629,Z1629⟩,(R u63 Z3266 63),(R Z5356 u86 86)⟩,⟨⟨Z671,(R Z6672 u122 122),Z671,Z671⟩,Z2107,Z3699,(R (R Z5521 u90 90) u96 96)⟩,⟨⟨Z1046,(R Z7088 u88 88),Z1046,Z1046⟩,(R u38 Z2357 38),(R (R Z4910 u76 76) u96 96),(R Z5746 u96 96)⟩,⟨⟨Z1392,(R Z7434 u98 98),Z1392,Z1392⟩,Z2872,(R Z5044 u76 76),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6260,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1480,(R Z7504 u88 88),Z1480,Z1480⟩,(R u127 Z3063 127),(R Z5112 u90 90)⟩,⟨⟨(R u1 Z415 1),(R Z6532 u122 122),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7665 u118 118),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3418,(R Z5393 u86 86)⟩,⟨⟨(R u15 Z741 15),Z6768,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u44 Z2150 44),Z3829,(R Z5573 u90 90)⟩,⟨⟨(R Z1179 u88 88),(R Z7126 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2395 u102 102),(R Z4960 u76 76),(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6346 u122 122),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1508,(R (R Z7524 u88 88) u98 98),Z1508,Z1508⟩,(R u127 Z3153 127),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨Z481,(R (R Z6566 u98 98) u122 122),Z481,Z481⟩,⟨Z2007,Z7708,Z2007,Z2007⟩,Z3547,(R (R Z5420 u90 90) u96 96)⟩,⟨⟨(R u15 Z760 15),Z6835,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2240 u108 108),(R Z4733 u76 76),(R Z5656 u96 96)⟩,⟨⟨Z1259,(R (R Z7170 u116 116) u118 118),Z1259,Z1259⟩,(R (R Z2501 u108 108) u128 128),(R Z4987 u76 76),Z5858⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6400 u88 88) u122 122),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7562 u88 88) u118 118),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u63 Z3238 63),(R (R Z5327 u86 86) u90 90)⟩,⟨⟨(R u44 Z580 44),(R Z6627 u122 122),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z2064,(R (R (R Z7766 u98 98) u116 116) u118 118),Z2064,Z2064⟩,Z3632,Z5495⟩,⟨⟨(R Z941 u20 20),Z7061,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2326,Z4810,(R Z5728 u96 96)⟩,⟨⟨Z1304,(R Z7375 u118 118),Z1304,Z1304⟩,(R u38 Z2769 38),(R (R (R Z5018 u36 36) u76 76) u100 100),Z5986⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6460,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7629 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3271 63),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100)⟩,⟨⟨(R Z695 u6 6),(R Z6696 u118 118),(R Z695 u6 6),(R Z695 u6 6)⟩,(R (R Z2133 u97 97) u121 121),Z3742,(R Z5531 u90 90)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7094 u88 88) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,(R u38 Z2363 38),(R Z4918 u76 76),(R Z5750 u96 96)⟩,⟨⟨Z1397,(R Z7441 u116 116),Z1397,Z1397⟩,Z2883,(R Z5052 u76 76),(R Z6132 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6282 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1495,(R (R Z7510 u88 88) u118 118),Z1495,Z1495⟩,(R u44 Z3087 44),Z5134⟩,⟨⟨(R u65 Z441 65),(R Z6540 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u38 Z1927 38),(R Z7683 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3456,(R Z5404 u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6793 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2154,Z3842,(R Z5585 u90 90)⟩,⟨⟨Z1185,(R (R Z7134 u98 98) u116 116),Z1185,Z1185⟩,Z2401,(R (R Z4966 u76 76) u90 90),(R (R Z5786 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6356 u88 88),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1513,(R (R (R Z7530 u88 88) u98 98) u122 122),Z1513,Z1513⟩,Z3194,Z5187⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z6587,(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z2027,(R Z7716 u118 118),Z2027,Z2027⟩,Z3566,(R Z5430 u90 90)⟩,⟨⟨(R u15 Z765 15),(R Z6842 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u44 Z2248 44),(R Z4748 u76 76),(R (R Z5669 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z7309 u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R (R u49 Z2524 49) u50 50),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z5868⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R Z6412 u98 98),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7566 u88 88) u118 118) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3255 127),(R (R Z5333 u86 86) u90 90)⟩,⟨⟨(R u15 Z634 15),Z6638,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z7831 u116 116) u122 122),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3642,Z5506⟩,⟨⟨Z960,Z7071,Z960,Z960⟩,Z2345,(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z5737 u96 96)⟩,⟨⟨Z1341,(R (R Z7395 u116 116) u118 118),Z1341,Z1341⟩,(R u63 Z2815 63),(R Z5032 u76 76),Z6003⟩⟩,⟨⟨⟨Z353,(R Z6482 u116 116),Z353,Z353⟩,⟨(R Z1787 u36 36),(R Z7640 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3317,(R (R Z5369 u86 86) u96 96)⟩,⟨⟨(R u70 Z705 70),(R (R Z6704 u116 116) u118 118),(R u70 Z705 70),(R u70 Z705 70)⟩,(R u44 Z2138 44),Z3761,(R (R Z5539 u90 90) u96 96)⟩,⟨⟨Z1080,(R Z7108 u98 98),Z1080,Z1080⟩,(R u38 Z2368 38),(R (R Z4940 u76 76) u86 86),(R (R Z5762 u36 36) u100 100)⟩,⟨⟨Z1404,(R Z7472 u118 118),Z1404,Z1404⟩,(R u49 Z2920 49),(R Z5056 u76 76),Z6156⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6291 u122 122),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1500,(R Z7514 u88 88),Z1500,Z1500⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5144 u96 96)⟩,⟨⟨(R u65 Z450 65),(R Z6547 u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u38 Z1935 38),(R Z7689 u98 98),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3498,(R Z5409 u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6797 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3861,(R Z5606 u96 96)⟩,⟨⟨Z1192,(R Z7150 u118 118),Z1192,Z1192⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4973 u76 76) u90 90),Z5819⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6372 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1517,(R (R Z7538 u88 88) u122 122),Z1517,Z1517⟩,Z3200,(R Z5315 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z6600 u122 122),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z2033 38),(R (R Z7730 u116 116) u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3613,(R Z5461 u96 96)⟩,⟨⟨(R u79 Z786 79),(R Z6866 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u44 Z2255 44),(R (R (R Z4789 u36 36) u86 86) u100 100),Z5706⟩,⟨⟨Z1289,(R Z7331 u122 122),Z1289,Z1289⟩,(R (R Z2668 u36 36) u50 50),(R (R Z5007 u76 76) u96 96),Z5872⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6444 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7581,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3259 127),(R (R (R Z5342 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z648 79),Z6660,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7851 u118 118) u122 122),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3684,(R Z5514 u90 90)⟩,⟨⟨(R u84 Z1004 84),(R Z7084 u88 88),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2351,(R (R Z4861 u36 36) u100 100),(R Z5742 u96 96)⟩,⟨⟨Z1377,(R Z7407 u88 88),Z1377,Z1377⟩,(R u127 Z2852 127),(R Z5039 u76 76),(R Z6019 u116 116)⟩⟩,⟨⟨⟨(R u70 Z380 70),(R Z6494 u98 98),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7646 u98 98),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3327,(R (R (R Z5374 u36 36) u86 86) u100 100)⟩,⟨⟨(R u70 Z712 70),(R (R Z6712 u118 118) u122 122),(R u70 Z712 70),(R u70 Z712 70)⟩,Z2142,Z3767,(R (R (R Z5544 u36 36) u90 90) u100 100)⟩,⟨⟨Z1129,(R Z7115 u116 116),Z1129,Z1129⟩,Z2378,(R (R Z4946 u76 76) u86 86),(R (R Z5770 u36 36) u100 100)⟩,⟨⟨Z1413,(R Z7490 u88 88),Z1413,Z1413⟩,Z2978,(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z6168 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1471,(R Z7501 u88 88),Z1471,Z1471⟩,(R u63 Z3025 63),(R (R Z5104 u90 90) u96 96)⟩,⟨⟨(R Z404 u88 88),Z6520,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R Z7658 u118 118),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3395,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩,⟨⟨Z720,Z6742,Z720,Z720⟩,(R u44 Z2147 44),Z3800,(R (R (R Z5550 u36 36) u90 90) u100 100)⟩,⟨⟨Z1174,Z7121,Z1174,Z1174⟩,Z2387,(R (R Z4952 u76 76) u90 90),(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6308,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1505,(R (R Z7521 u88 88) u122 122),Z1505,Z1505⟩,(R u63 Z3127 63),(R (R Z5150 u36 36) u100 100)⟩,⟨⟨Z472,(R (R Z6560 u98 98) u116 116),Z472,Z472⟩,⟨Z2001,(R (R Z7696 u98 98) u122 122),Z2001,Z2001⟩,Z3521,(R Z5415 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6816 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 Z2191 44),Z3881,Z5635⟩,⟨⟨(R Z1205 u20 20),(R Z7160 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u44 Z2465 44),(R (R Z4980 u76 76) u96 96),Z5849⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6396 u88 88) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z7550 u88 88) u118 118),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R (R (R Z3225 u118 118) u122 122) u128 128),(R Z5324 u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z6620 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z2046 38),(R (R Z7756 u98 98) u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3618,(R (R Z5470 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6883 u118 118) u122 122),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u44 (R Z2266 u36 36) 44),(R Z4798 u86 86),(R (R (R Z5714 u36 36) u96 96) u100 100)⟩,⟨⟨Z1298,(R Z7356 u98 98),Z1298,Z1298⟩,(R u49 Z2719 49),(R (R (R Z5014 u36 36) u76 76) u100 100),Z5978⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z6455 u98 98),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1630,(R Z7611 u122 122),Z1630,Z1630⟩,(R u63 Z3267 63),(R Z5359 u86 86)⟩,⟨⟨Z677,(R Z6690 u116 116),Z677,Z677⟩,Z2110,Z3703,(R (R (R Z5522 u36 36) u90 90) u100 100)⟩,⟨⟨Z1048,(R Z7091 u88 88),Z1048,Z1048⟩,Z2358,(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z5747 u96 96)⟩,⟨⟨Z1393,Z7436,Z1393,Z1393⟩,Z2874,(R Z5045 u76 76),Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6268,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1481,(R Z7505 u88 88),Z1481,Z1481⟩,Z3071,(R Z5114 u90 90)⟩,⟨⟨(R u65 Z434 65),(R Z6535 u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7670 u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3420,(R Z5394 u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z6779 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2151 44),Z3830,(R Z5576 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R Z7127 u122 122),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2396 u102 102),(R Z4962 u76 76),(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6348 u122 122),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1509,(R (R Z7527 u88 88) u98 98),Z1509,Z1509⟩,(R u127 Z3154 127),Z5174⟩,⟨⟨Z483,(R (R Z6567 u98 98) u122 122),Z483,Z483⟩,⟨Z2009,(R Z7710 u118 118),Z2009,Z2009⟩,Z3553,(R (R (R Z5421 u36 36) u90 90) u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z6836 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u44 Z2243 44),(R (R Z4735 u76 76) u86 86),(R Z5659 u96 96)⟩,⟨⟨Z1260,(R (R Z7171 u116 116) u122 122),Z1260,Z1260⟩,(R (R Z2503 u108 108) u128 128),(R Z4989 u76 76),Z5860⟩⟩,⟨⟨⟨(R u70 Z275 70),Z6402,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z7563 u88 88) u122 122),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u63 Z3247 63),(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R u44 Z581 44),(R Z6628 u122 122),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z2065,(R (R (R Z7767 u98 98) u116 116) u122 122),Z2065,Z2065⟩,Z3633,Z5497⟩,⟨⟨(R u84 Z948 84),Z7062,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2330,(R (R Z4815 u90 90) u96 96),(R Z5734 u96 96)⟩,⟨⟨Z1307,(R Z7381 u118 118),Z1307,Z1307⟩,(R u38 Z2773 38),(R (R (R Z5019 u36 36) u76 76) u100 100),Z5988⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7630 u116 116) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3272 63),(R (R Z5365 u86 86) u96 96)⟩,⟨⟨(R Z696 u6 6),(R Z6699 u122 122),(R Z696 u6 6),(R Z696 u6 6)⟩,(R (R Z2134 u97 97) u121 121),Z3756,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z7096,(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,(R u38 Z2365 38),(R Z4919 u76 76),(R Z5751 u96 96)⟩,⟨⟨Z1398,(R Z7442 u118 118),Z1398,Z1398⟩,(R (R (R Z2906 u116 116) u118 118) u128 128),(R Z5053 u76 76),Z6140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6284 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1496,(R (R Z7511 u88 88) u122 122),Z1496,Z1496⟩,(R u44 Z3088 44),Z5135⟩,⟨⟨(R u65 Z446 65),(R Z6543 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u38 Z1929 38),(R (R Z7685 u116 116) u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3460,(R Z5406 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z6794 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2155,Z3847,(R (R (R Z5598 u36 36) u96 96) u100 100)⟩,⟨⟨Z1186,(R (R Z7135 u98 98) u118 118),Z1186,Z1186⟩,(R u63 (R u15 Z2411 15) 63),(R (R (R Z4968 u76 76) u90 90) u96 96),(R (R Z5787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6358 u88 88),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1514,(R Z7532 u88 88),Z1514,Z1514⟩,Z3195,Z5191⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z6595 u118 118),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z2029,(R Z7717 u122 122),Z2029,Z2029⟩,Z3572,Z5453⟩,⟨⟨(R u15 Z766 15),(R (R Z6847 u98 98) u122 122),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u44 Z2249 44),(R Z4784 u86 86),(R (R Z5671 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z7313 u88 88),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R u49 Z2597 49),(R (R Z5004 u76 76) u96 96),Z5869⟩⟩,⟨⟨⟨(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102),Z6416,(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7567,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3256 127),(R (R Z5336 u86 86) u90 90)⟩,⟨⟨(R u79 Z645 79),Z6639,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z7832 u118 118) u122 122),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3644,Z5507⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z7072 u98 98),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,Z2347,(R Z4856 u96 96),(R Z5739 u96 96)⟩,⟨⟨Z1366,(R (R Z7397 u118 118) u122 122),Z1366,Z1366⟩,(R u63 Z2826 63),(R Z5033 u76 76),Z6014⟩⟩,⟨⟨⟨Z372,(R Z6486 u118 118),Z372,Z372⟩,⟨(R Z1788 u36 36),(R Z7641 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3318,(R (R Z5370 u86 86) u96 96)⟩,⟨⟨(R u70 Z706 70),(R (R Z6707 u116 116) u122 122),(R u70 Z706 70),(R u70 Z706 70)⟩,(R u44 Z2139 44),Z3762,(R (R Z5540 u90 90) u96 96)⟩,⟨⟨Z1085,Z7111,Z1085,Z1085⟩,Z2371,(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z5764 u36 36) u100 100)⟩,⟨⟨Z1406,(R (R Z7486 u116 116) u118 118),Z1406,Z1406⟩,(R u49 Z2921 49),(R Z5073 u86 86),(R Z6159 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6292 u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1501,(R Z7515 u88 88),Z1501,Z1501⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5145 u96 96)⟩,⟨⟨(R u65 Z452 65),(R Z6548 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u38 Z1936 38),(R Z7690 u98 98),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3500,(R Z5411 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z6799 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3866,(R Z5607 u96 96)⟩,⟨⟨Z1196,(R Z7155 u116 116),Z1196,Z1196⟩,(R u127 (R u79 Z2437 79) 127),(R (R Z4975 u76 76) u90 90),Z5822⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z6386 u88 88),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1518,(R Z7539 u88 88),Z1518,Z1518⟩,Z3201,(R (R Z5316 u86 86) u96 96)⟩,⟨⟨(R u79 Z550 79),Z6603,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z2034 38),(R (R Z7731 u116 116) u122 122),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3614,(R Z5462 u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z6867 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u44 Z2258 44),(R Z4792 u86 86),Z5707⟩,⟨⟨Z1291,(R Z7341 u118 118),Z1291,Z1291⟩,(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R Z5008 u76 76) u96 96),Z5890⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z6446 u122 122),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1617,(R Z7586 u118 118),Z1617,Z1617⟩,(R u127 Z3260 127),(R Z5345 u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z6667 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2083,(R (R (R Z7852 u116 116) u118 118) u122 122),Z2083,Z2083⟩,Z3686,(R Z5517 u90 90)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R (R Z7085 u88 88) u98 98),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,Z2352,(R (R Z4864 u36 36) u100 100),(R Z5743 u96 96)⟩,⟨⟨Z1381,Z7416,Z1381,Z1381⟩,(R (R Z2855 u115 115) u117 117),(R Z5040 u76 76),(R Z6023 u118 118)⟩⟩,⟨⟨⟨(R u70 Z383 70),(R Z6495 u98 98),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z7648 u98 98),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,Z3351,(R (R (R Z5375 u36 36) u86 86) u100 100)⟩,⟨⟨(R u70 Z714 70),(R Z6734 u88 88),(R u70 Z714 70),(R u70 Z714 70)⟩,Z2143,Z3774,(R (R (R Z5545 u36 36) u90 90) u100 100)⟩,⟨⟨Z1130,(R Z7116 u118 118),Z1130,Z1130⟩,Z2380,(R (R Z4948 u76 76) u86 86),(R (R Z5771 u36 36) u100 100)⟩,⟨⟨(R u84 Z1429 84),(R Z7494 u88 88),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2981,(R Z5084 u86 86),Z6234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6250,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1478,(R (R Z7502 u88 88) u98 98),Z1478,Z1478⟩,(R u127 Z3050 127),(R (R (R Z5105 u36 36) u90 90) u100 100)⟩,⟨⟨Z406,(R Z6522 u116 116),Z406,Z406⟩,⟨(R (R Z1919 u97 97) u102 102),Z7663,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3397,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z726 15),(R Z6746 u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u44 Z2148 44),Z3823,(R Z5569 u90 90)⟩,⟨⟨(R Z1176 u88 88),Z7124,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2390,(R (R Z4955 u76 76) u96 96),(R (R Z5776 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6310 u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1506,(R (R Z7522 u88 88) u98 98),Z1506,Z1506⟩,(R u63 Z3136 63),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨Z475,(R (R Z6562 u98 98) u118 118),Z475,Z475⟩,⟨Z2004,(R Z7703 u118 118),Z2004,Z2004⟩,Z3528,(R Z5416 u86 86)⟩,⟨⟨Z758,(R Z6817 u122 122),Z758,Z758⟩,Z2230,Z3885,Z5636⟩,⟨⟨Z1235,(R Z7162 u122 122),Z1235,Z1235⟩,Z2478,(R (R (R Z4981 u36 36) u76 76) u100 100),Z5851⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6398 u88 88) u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z7551 u88 88) u122 122),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R (R Z3226 u122 122) u128 128),(R Z5325 u86 86)⟩,⟨⟨(R Z562 u76 76),(R Z6623 u118 118),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2050,(R (R Z7758 u98 98) u122 122),Z2050,Z2050⟩,Z3619,(R (R Z5471 u36 36) u100 100)⟩,⟨⟨Z917,Z7057,Z917,Z917⟩,Z2300,(R Z4802 u96 96),(R (R (R Z5715 u36 36) u96 96) u100 100)⟩,⟨⟨Z1300,(R (R Z7360 u98 98) u118 118),Z1300,Z1300⟩,(R u38 Z2767 38),(R (R (R Z5015 u36 36) u76 76) u100 100),Z5980⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6456 u98 98),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1631,(R Z7616 u118 118),Z1631,Z1631⟩,(R u63 Z3268 63),(R Z5361 u86 86)⟩,⟨⟨(R Z693 u6 6),(R Z6691 u116 116),(R Z693 u6 6),(R Z693 u6 6)⟩,(R (R Z2130 u97 97) u121 121),Z3729,(R Z5525 u90 90)⟩,⟨⟨Z1063,(R (R Z7092 u88 88) u116 116),Z1063,Z1063⟩,(R u38 Z2359 38),(R Z4914 u76 76),(R Z5748 u96 96)⟩,⟨⟨Z1394,Z7437,Z1394,Z1394⟩,Z2875,(R Z5047 u76 76),(R Z6130 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z6272,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1482,(R Z7508 u88 88),Z1482,Z1482⟩,(R u44 Z3085 44),(R Z5127 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z6536 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1925 38),(R Z7671 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3452,(R Z5400 u86 86)⟩,⟨⟨(R u79 Z743 79),Z6782,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u44 Z2152 44),Z3831,(R Z5581 u90 90)⟩,⟨⟨Z1181,(R Z7131 u98 98),Z1181,Z1181⟩,(R Z2399 u102 102),(R Z4964 u76 76),(R (R Z5783 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6350 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1511,(R (R (R Z7528 u88 88) u98 98) u116 116),Z1511,Z1511⟩,(R u127 Z3166 127),Z5175⟩,⟨⟨Z484,(R (R Z6568 u98 98) u122 122),Z484,Z484⟩,⟨Z2016,Z7714,Z2016,Z2016⟩,Z3555,(R Z5424 u90 90)⟩,⟨⟨(R u15 Z762 15),(R Z6837 u118 118),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u44 Z2245 44),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z5660 u96 96)⟩,⟨⟨Z1273,(R (R Z7172 u118 118) u122 122),Z1273,Z1273⟩,(R Z2504 u128 128),(R Z4990 u76 76),Z5861⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),Z6408,(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3253 127),(R (R (R Z5329 u86 86) u90 90) u96 96)⟩,⟨⟨(R u44 Z585 44),Z6631,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z2066,(R (R (R Z7768 u98 98) u118 118) u122 122),Z2066,Z2066⟩,Z3637,Z5502⟩,⟨⟨(R u84 Z949 84),(R Z7066 u118 118),(R u84 Z949 84),(R u84 Z949 84)⟩,Z2343,(R Z4822 u90 90),(R Z5735 u96 96)⟩,⟨⟨(R Z1309 u18 18),(R Z7387 u122 122),(R Z1309 u18 18),(R Z1309 u18 18)⟩,Z2806,(R Z5029 u76 76),(R Z5991 u98 98)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z6478,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1736 u36 36) u50 50),(R (R Z7631 u116 116) u122 122),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u63 Z3273 63),(R (R Z5366 u86 86) u96 96)⟩,⟨⟨(R Z697 u6 6),(R Z6700 u122 122),(R Z697 u6 6),(R Z697 u6 6)⟩,(R (R Z2135 u97 97) u121 121),Z3758,(R (R Z5535 u90 90) u96 96)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z7100,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,(R u38 Z2366 38),(R (R Z4937 u76 76) u86 86),(R Z5752 u96 96)⟩,⟨⟨Z1400,(R (R Z7451 u98 98) u118 118),Z1400,Z1400⟩,(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),(R Z5054 u76 76),Z6143⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6286 u118 118),Z88,Z88⟩,⟨Z1497,(R (R Z7512 u88 88) u98 98),Z1497,Z1497⟩,(R u44 Z3091 44),(R (R (R Z5138 u36 36) u96 96) u100 100)⟩,⟨⟨(R u65 Z447 65),(R Z6544 u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u38 Z1930 38),(R (R Z7686 u116 116) u122 122),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3464,(R Z5407 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6795 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2156,Z3848,(R Z5601 u96 96)⟩,⟨⟨Z1190,(R (R Z7136 u98 98) u122 122),Z1190,Z1190⟩,(R u63 (R u15 Z2417 15) 63),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R Z5788 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z6362 u88 88) u98 98),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1515,(R (R Z7536 u88 88) u116 116),Z1515,Z1515⟩,Z3196,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z6596 u118 118),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z2030,(R Z7727 u116 116),Z2030,Z2030⟩,Z3578,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩,⟨⟨(R u15 Z767 15),Z6856,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u44 Z2252 44),(R (R Z4785 u86 86) u90 90),Z5697⟩,⟨⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z7318 u88 88) u118 118),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u49 Z2598 49),(R (R Z5005 u76 76) u96 96),Z5870⟩⟩,⟨⟨⟨(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102),Z6423,(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7575 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3257 127),(R (R Z5337 u86 86) u90 90)⟩,⟨⟨(R u79 Z646 79),(R Z6647 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2080 u102 102),(R Z7839 u122 122),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3651,(R (R Z5510 u90 90) u96 96)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R Z7080 u118 118),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,Z2348,(R Z4858 u96 96),(R Z5740 u96 96)⟩,⟨⟨Z1370,(R Z7399 u88 88),Z1370,Z1370⟩,(R u127 Z2840 127),(R Z5037 u76 76),Z6015⟩⟩,⟨⟨⟨(R Z375 u6 6),(R Z6488 u118 118),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R Z1789 u36 36),(R Z7642 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3320,(R (R Z5371 u86 86) u96 96)⟩,⟨⟨(R u70 Z708 70),(R (R Z6710 u118 118) u122 122),(R u70 Z708 70),(R u70 Z708 70)⟩,(R u44 Z2140 44),Z3763,(R (R Z5541 u90 90) u96 96)⟩,⟨⟨Z1091,Z7112,Z1091,Z1091⟩,Z2375,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R (R Z5765 u36 36) u100 100)⟩,⟨⟨Z1407,(R (R Z7488 u118 118) u122 122),Z1407,Z1407⟩,(R u49 Z2926 49),(R (R Z5074 u86 86) u90 90),(R Z6163 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6294 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1502,(R Z7518 u88 88),Z1502,Z1502⟩,(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z5146 u96 96)⟩,⟨⟨Z455,(R Z6555 u98 98),Z455,Z455⟩,⟨(R u38 Z1938 38),(R Z7693 u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,Z3501,(R Z5412 u86 86)⟩,⟨⟨(R u79 Z752 79),(R (R Z6803 u88 88) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R Z2187 u98 98) u122 122),Z3868,(R (R Z5610 u36 36) u100 100)⟩,⟨⟨Z1197,(R Z7156 u118 118),Z1197,Z1197⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4976 u76 76) u90 90),Z5835⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z6388 u88 88),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1519,(R (R Z7544 u88 88) u118 118),Z1519,Z1519⟩,Z3203,(R (R (R Z5317 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z551 79),Z6604,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2038,(R (R Z7732 u118 118) u122 122),Z2038,Z2038⟩,Z3615,(R Z5463 u96 96)⟩,⟨⟨(R u79 Z793 79),(R Z6873 u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u44 Z2261 44),(R Z4793 u86 86),(R (R (R Z5710 u36 36) u96 96) u100 100)⟩,⟨⟨Z1292,(R Z7343 u98 98),Z1292,Z1292⟩,(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R Z5009 u76 76) u96 96),(R Z5947 u118 118)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z6448 u122 122),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1627,(R Z7587 u122 122),Z1627,Z1627⟩,(R u127 Z3261 127),(R (R Z5352 u86 86) u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z6668 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2104,Z3690,(R Z5519 u90 90)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z7086 u88 88),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,Z2355,(R (R Z4865 u36 36) u100 100),(R Z5744 u96 96)⟩,⟨⟨Z1382,(R Z7421 u118 118),Z1382,Z1382⟩,Z2859,(R Z5041 u76 76),(R Z6027 u122 122)⟩⟩,⟨⟨⟨(R u70 Z390 70),Z6504,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R Z7649 u98 98) u116 116),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,Z3352,(R (R (R Z5376 u36 36) u86 86) u100 100)⟩,⟨⟨(R u70 Z715 70),Z6736,(R u70 Z715 70),(R u70 Z715 70)⟩,Z2144,Z3793,(R (R (R Z5547 u36 36) u90 90) u100 100)⟩,⟨⟨Z1154,(R Z7117 u122 122),Z1154,Z1154⟩,Z2381,(R (R Z4949 u76 76) u86 86),(R (R Z5772 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z7497 u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,Z2984,(R Z5085 u86 86),(R Z6238 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15071 ok15071)
