import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 1008898681950502936) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625501773) (lf 8265096221399022469198) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 11140923430) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 123158389325848) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 7822203205952626606120) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 13556768842) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023607) (lf 129757136912476) (lf 2023607) (lf 2023607))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 7822284274044454305838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 9127198728) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 891813888269008952) (lf 2105567) (lf 2105567))) (node (node (lf 990895282853200012) (lf 6862972500923845558288) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 116561454579844) (lf 981884780365316150) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 990868890009862156) (lf 1925351) (lf 1925351)) (lf 3506479))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 119852807651352) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405666967755) (lf 8855419057754612645974) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695729) (lf 15838576688) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1207006482449645572) (lf 878307492130979886) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64325524299827) (lf 8855256902879259574312) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 122609640030256) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 936846584397054000) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295408787) (lf 1008919577168183374) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026805) (lf 8855392014166615818286) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817037) (lf 891787497708060680) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969249) (lf 990895279094595644) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 1008885487811067920) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 8265096210403906191418) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 9002893890470824935436) (lf 7852564549) (lf 7852564549)) (lf 3440961))) (node (node (node (lf 882786900221427845) (lf 756694357259911184) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12617859212) (lf 954868679756480536) (lf 12617859212) (lf 12617859212)) (node (lf 7583965263) (lf 1004413776705437704) (lf 7583965263) (lf 7583965263)) (node (lf 140753663525072) (lf 12348883000) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 9731956871) (lf 117660831105076) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 1080956277062467624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 945864779774967878) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419804) (lf 1098986069003108400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1135024764781297750) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1008908577555300404) (lf 516143) (lf 516143)) (node (lf 16980353243) (lf 8707745983091911983112) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 9002956971651933814852) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 8855301925681393827856) (lf 1319057) (lf 1319057)) (node (lf 565257) (lf 7896161332227578953792) (lf 565257) (lf 565257)) (node (lf 7584161833) (lf 111060607123476) (lf 7584161833) (lf 7584161833)) (lf 3408207))) (node (node (node (lf 1140924421) (lf 1080953530431176720) (lf 1140924421) (lf 1140924421)) (node (lf 855780147877691534) (lf 1080980466318344216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085573265) (lf 1062972117002059788) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329169461) (lf 134153572876356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 981886984287633466) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772715033) (lf 95662612316206) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798001593970114710) (lf 990907373118521426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 6936804531906789441586) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684845197) (lf 981863889643962384) (lf 12684845197) (lf 12684845197)) (node (lf 1153027620231151776) (lf 1008922871206674484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6510321745) (lf 9395634188) (lf 6510321745) (lf 6510321745)) (node (lf 3424537) (lf 9003002014245277368400) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120682653817520134) (lf 9298113855443775946768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 1080977167783411788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 882786897804951572) (lf 1941613) (lf 1941613)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 864786790262095896) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132458639373) (lf 8265123242996786741326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 108863060230186) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 819747502097350696) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 9297942731852075089960) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092909203) (lf 14967079004) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 116553870311459) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 9298023799943902789678) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 107761266884616) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 8707800052675719594040) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 7895990169053459496976) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 8855446061760190873654) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 801717706465624076) (lf 1990891) (lf 1990891)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 864791188308672536) (lf 12550791339) (lf 12550791339)) (node (lf 131405532717255) (lf 8855446081551400173658) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184944) (lf 107764085456946) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1155211) (lf 954870335063883822) (lf 1155211) (lf 1155211)) (node (lf 64325524299797) (lf 864783492532666408) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852433477) (lf 1004418178241675324) (lf 7852433477) (lf 7852433477)) (node (lf 16980598971) (lf 882808885621522480) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 981901280086278228) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 8265123225404600696878) (lf 12953559227) (lf 12953559227)) (node (lf 68725718605901) (lf 1062924286098276360) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 891820485338775620) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 819734302119346192) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 9298167921729048674362) (lf 7047012421) (lf 7047012421)) (node (lf 134156258156740) (lf 8707773006888699510796) (lf 134156258156740) (lf 134156258156740)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 10134560903) (lf 10134560903)) (node (lf 15839232140) (lf 1080969471201902616) (lf 15839232140) (lf 15839232140)) (node (lf 62127843434513) (lf 1062924286098661384) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 108864268189756) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 837769597188259894) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 7896161319033439420456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 1062958370959122502) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245805) (lf 1062958370958917680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 1080987066810892384) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1008911876090232884) (lf 1564847) (lf 1564847)) (node (lf 16980353237) (lf 891787499989942280) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 8707773038774536716358) (lf 3482023) (lf 3482023))) (node (node (lf 15100813457) (lf 963849490866470928) (lf 15100813457) (lf 15100813457)) (node (lf 7047094281) (lf 8265105220901695832128) (lf 7047094281) (lf 7047094281)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3539279))) (node (node (node (lf 2751668233) (lf 95668450738200) (lf 2751668233) (lf 2751668233)) (node (lf 8781505959233624260750) (lf 1135024762163740696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329751184) (lf 12819152934) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980549875) (lf 129755660517446) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697043081) (lf 105564055633984) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 1135002771930906670) (lf 35737953443865) (lf 35737953443865)) (node (lf 794711) (lf 120953259155548) (lf 794711) (lf 794711)) (node (lf 9335178535360133824700) (lf 882803390479368242) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894357) (lf 6420223621556246741008) (lf 12684894357) (lf 12684894357)) (node (lf 614467) (lf 1080981565829988404) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 107761535320076) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473695)) (node (node (lf 127005875314855) (lf 9298140877041540218896) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140427) (lf 1080980466318344268) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788191944845590604) (lf 8707773011286746021908) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 1008901980485435416) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114947084) (lf 8265105231896812109908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 12616958000) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 963862690173468712) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322978) (lf 92364077432872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 15838576735) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181884660) (lf 936839987327270950) (lf 17181884660) (lf 17181884660))) (node (node (lf 1220629) (lf 117660831105100) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 1008901980485681198) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 115457848393736) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 8117450201319434911804) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 819734300642934800) (lf 188431) (lf 188431)) (node (lf 56630151012359) (lf 8855301948771138011194) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990819) (lf 8117414146134136815628) (lf 1990819) (lf 1990819)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 1135007169977434136) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 12818907144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 120958225186866) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155205) (lf 1080959579020197934) (lf 1155205) (lf 1155205)) (node (lf 65424767508531) (lf 8265006128515753967656) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 1004413780731969604) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 1062952873400696880) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 7231952413996934955016) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105569) (lf 8117477227315245695044) (lf 2105569) (lf 2105569))) (node (node (lf 8191210140627507527822) (lf 7084387473004291375120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436399625) (lf 963875879145537600) (lf 5436399625) (lf 5436399625)) (node (lf 7449927751) (lf 8707854071681992327180) (lf 7449927751) (lf 7449927751)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 89619861962768) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 117653516156952) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 882782499154460684) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 12617318460) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 963870386754863158) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 8265105207707556298792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 990902975072010314) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180221) (lf 114356189265968) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1794203) (lf 783705503086870544) (lf 1794203) (lf 1794203)) (node (lf 96718788228421268288241712) (lf 119852807847988) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778331) (lf 936823496263729160) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 8117504252211544850506) (lf 3326221) (lf 3326221))) (node (node (lf 352291) (lf 1134986279256686608) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 9298140903429819285568) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 7231952420594004721684) (lf 15906726091) (lf 15906726091)) (lf 3277139))) (node (node (node (lf 79174032212100) (lf 5100560408) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622097) (lf 1080987063388209176) (lf 35737416622097) (lf 35737416622097)) (node (lf 131956429430928) (lf 12819300408) (lf 131956429430928) (lf 131956429430928)) (node (lf 16980549845) (lf 129755928952906) (lf 16980549845) (lf 16980549845))) (node (node (lf 936828446616682632) (lf 954870336271843392) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 7084387489496965791790) (lf 12953526441) (lf 12953526441)) (node (lf 6510256153) (lf 7231754255613330292744) (lf 6510256153) (lf 6510256153)) (node (lf 1007735) (lf 7231970454783723536440) (lf 1007735) (lf 1007735))) (node (node (lf 14832607393) (lf 756683907336044560) (lf 14832607393) (lf 14832607393)) (node (lf 1663171) (lf 1135030259721961524) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 120955675049996) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424553)) (node (node (lf 127005875298439) (lf 783718697226534936) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710789) (lf 1080981565829988428) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 11140464678) (lf 139104396091621) (lf 139104396091621)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 11342758024) (lf 102258474123288) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929465358) (lf 8855446078252865290324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 13959299120) (lf 16040714415) (lf 16040714415))) (node (node (lf 42332338626571) (lf 95668450787374) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538930286643) (lf 1134999473396023336) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852433491) (lf 107758515421232) (lf 7852433491) (lf 7852433491)) (node (lf 17181868216) (lf 936842186350526506) (lf 17181868216) (lf 17181868216))) (node (node (lf 46732801155093) (lf 954876381639639118) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 8855364992568851546158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 134149546344456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 8707773033276978577468) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 927820693310439440) (lf 1319063) (lf 1319063)) (node (lf 127007486173319) (lf 1008908577555447866) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852597349) (lf 7674728317161321299980) (lf 7852597349) (lf 7852597349)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 12684976269) (lf 1080966172666970136) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412365) (lf 1004410478170505224) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663541484) (lf 103366441533496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154255887) (lf 102265520603188) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 954855485617045544) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 107764958167108) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732019293) (lf 945863679390810160) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 963870385950048390) (lf 1008923975214694486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072765) (lf 1080963973643681844) (lf 2072765) (lf 2072765)) (node (lf 139103322218715) (lf 7305793433487435923464) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248821441) (lf 8117504248913009967172) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830169) (lf 864770298393133072) (lf 6509830169) (lf 6509830169)) (node (lf 663621) (lf 1135012667535753280) (lf 663621) (lf 663621)) (node (lf 16577781959) (lf 101165002326036) (lf 16577781959) (lf 16577781959)) (lf 3375437))) (node (node (node (lf 1122313) (lf 963859940119330832) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 138546787221528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223377) (lf 1004417075508805644) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 114362363281476) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429028706310520840) (lf 878307492936286266) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772813353) (lf 8855446054063609479208) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 1062972121162809418) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664527069) (lf 120953259130928) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 864770297587499024) (lf 14698111115) (lf 14698111115)) (node (lf 141300197728441) (lf 963883575726948404) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 7453151215494289850380) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 8117513262709334491216) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 7896161305839299887120) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 954876376337989708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 7305793440084505690132) (lf 16846250187) (lf 16846250187)) (lf 3359067))) (node (node (node (lf 92368641532036) (lf 116561319460888) (lf 92368641532036) (lf 92368641532036)) (node (lf 62126769446953) (lf 6715398561528040243240) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 14966882372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 129756331606096) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 981891934036115520) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 8855274920576303972398) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 8707493781512778776584) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 7674728341350577111096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832607373) (lf 8855193839290336739344) (lf 14832607373) (lf 14832607373)) (node (lf 5167947781) (lf 8265006136212335362102) (lf 5167947781) (lf 5167947781)) (node (lf 1925349) (lf 882782497342357516) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 8486322024707295297670) (lf 92364077334552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1080987063388209228) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 107763280150566) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 1080956277062172696) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140365) (lf 8855392031758801862734) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 129753513033766) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 131952334995480) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 7895990182247599030312) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211795902611) (lf 13959422032) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 134155183489116) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 7896071250339426730030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 97865662087176) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 7674755362948341383224) (lf 2105535) (lf 2105535))) (node (node (lf 990895282450497676) (lf 7084333429808762830864) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125357547602052) (lf 1008906378532192310) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 76972793659404) (lf 1990887) (lf 1990887)) (lf 3162419))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 123151745187864) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 16375513136) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1207006482650996740) (lf 95668450983982) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 64324987412501) (lf 7084387486198430908456) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820741) (lf 936853737799548978) (lf 6241820741) (lf 6241820741)) (node (lf 16980599027) (lf 846777889042399280) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295408773) (lf 1080977171206242382) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 9298113871936450363438) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 936823494652854280) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 1062952873401057340) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 1080943082922737680) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 891789699013197836) (lf 16443613413) (lf 16443613413)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 2617319431) (lf 2617319431)) (node (lf 15839232170) (lf 963875879145439256) (lf 15839232170) (lf 15839232170)) (node (lf 5436465169) (lf 945830694914506760) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 129754720993336) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 123156241842228) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1134999473396219944) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 990900776048754758) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658419772) (lf 936857579513495600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 1135024766928781398) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 1080966172666970164) (lf 1581247) (lf 1581247)) (node (lf 139103322218709) (lf 7674737322161552801800) (lf 139103322218709) (lf 139103322218709)) (node (lf 3318163) (lf 8707854102468317904964) (lf 3318163) (lf 3318163))) (node (node (lf 1581217) (lf 9298023783451228373008) (lf 1581217) (lf 1581217)) (node (lf 7046995977) (lf 8265096213702441074752) (lf 7046995977) (lf 7046995977)) (node (lf 13282160193960349040680) (lf 114359142055956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440975))) (node (node (node (lf 22541666230281) (lf 1080971122617221136) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 1135023662652096536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 9932890132) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724936101522781798484) (lf 111063962566726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059469) (lf 1008908582051905594) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542185) (lf 954858784151732270) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272597) (lf 115455701016658) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513900345131196) (lf 7674692309255023198258) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832328845) (lf 1008885487810838544) (lf 14832328845) (lf 14832328845)) (node (lf 1153027620231119008) (lf 1080980466318344244) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471084095471648) (lf 97865930522636) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490073) (lf 1062963868517335120) (lf 3490073) (lf 3490073))) (node (node (lf 100617059377319) (lf 8265105194513416765456) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 8707745989688981749780) (lf 68727060930667) (lf 68727060930667)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 95662612267032) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 8855446074954330406990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 11409358890) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 837761900606865448) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 819747494782468136) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 1564776) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 765703199339659302) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 116559171977292) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 927837185985052718) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 108860778528776) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 1062950674377801784) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 8264925050528321617936) (lf 778273) (lf 778273)) (node (lf 5839118407) (lf 9298167919530025418806) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 8707664920497642422284) (lf 1925315) (lf 1925315)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 100060658843672) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 9298167939321234718810) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 108863597101106) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731940485) (lf 963877534318641198) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 7600923341861002149928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 891820491177246788) (lf 5704818709) (lf 5704818709)) (node (lf 16846315739) (lf 936852081955274800) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 1008922871206674467) (lf 5838675991) (lf 5838675991)) (node (lf 12953559227) (lf 8855419035764380090414) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767885) (lf 6936777487219280986120) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050849) (lf 8707755023276515573828) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 7822239221555506102288) (lf 1564823) (lf 1564823)) (node (lf 4765294601) (lf 9298239979323086733370) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 8117504218126684389388) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1135012667535654936) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 666609717040283660) (lf 6510223437) (lf 6510223437)) (node (lf 16846332147) (lf 111063291478076) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 8265096200508301541416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1004417079669555274) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 936859778536783920) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269907) (lf 1135030262339436640) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1080969471201902644) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520916) (lf 8707754990291166740488) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3383707) (lf 8117504250012521594950) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 981863889644388368) (lf 15101075617) (lf 15101075617)) (node (lf 860169) (lf 8855401031261475225664) (lf 860169) (lf 860169)) (node (lf 7181262891) (lf 882786895388868628) (lf 7181262891) (lf 7181262891)) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 10939170840) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416622121) (lf 1008926169741606936) (lf 35737416622121) (lf 35737416622121)) (node (lf 131955422773392) (lf 11409285162) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662549) (lf 134153707094086) (lf 16443662549) (lf 16443662549))) (node (node (lf 114909770817677) (lf 107215269232704) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115288719529) (lf 7084369475098456277038) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510272537) (lf 1062970465587028060) (lf 6510272537) (lf 6510272537)) (node (lf 9445872510601273245884) (lf 8707746006181656166450) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832378005) (lf 756683905725431824) (lf 14832378005) (lf 14832378005)) (node (lf 680003) (lf 1008926169741606964) (lf 680003) (lf 680003)) (node (lf 1013431976714698912) (lf 108861046964236) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490079)) (node (node (lf 100617059360903) (lf 8855446040869469945872) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 1135023662652096588) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 9002956945263654748180) (lf 139104396091627) (lf 139104396091627)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 1080959575597105176) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 8855401042256591503444) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 13153894448) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 1008898686447255592) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 963862685005807656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 16375513183) (lf 1744981) (lf 1744981)) (node (lf 140753999134904) (lf 6936777503711955402790) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 29138736029715) (lf 123156241842252) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260044443) (lf 1080959575597350958) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675210) (lf 120955406614536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 8707746011679214305340) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 837748699420852240) (lf 778255) (lf 778255)) (node (lf 56630687883271) (lf 9298023806540972556346) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 8707709956493916209164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 864793387331960856) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 9127583752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 11946229810) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171471) (lf 1080971124630487086) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 8855301938875533361192) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 936856481008582724) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846119099) (lf 891820483057057840) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1080980471888609364) (lf 12282159239) (lf 12282159239)) (node (lf 1581245) (lf 864791188308672564) (lf 1581245) (lf 1581245)) (node (lf 105181121531399715726983244) (lf 7305739390291907379208) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105537) (lf 909834883848290372) (lf 2105537) (lf 2105537))) (node (node (lf 1318945) (lf 837748700628860944) (lf 1318945) (lf 1318945)) (node (lf 860231) (lf 981890277923455040) (lf 860231) (lf 860231)) (node (lf 7986798631) (lf 1062926485121990668) (lf 7986798631) (lf 7986798631)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 119852807847960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 1004410478438940684) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 134153036005436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9298122875837170237480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 111063493050442) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 1062963868517138480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 79168327057424) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 123151745384500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778327) (lf 945830695518486536) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 8707800062571324244042) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 7822347307946563190800) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 8855446067257749012544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 7748461254658811691028) (lf 15906726059) (lf 15906726059)) (lf 3293523))) (node (node (node (lf 756683911430455428) (lf 10939367448) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446959) (lf 1135030259721961496) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 12617244732) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 115462680232016) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155233932) (lf 963875884313002048) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105565532897448) (lf 7822257252446690033710) (lf 105565532897448) (lf 105565532897448)) (node (lf 696345) (lf 7305541231908302716936) (lf 696345) (lf 696345)) (node (lf 1007727) (lf 7674692312553558081592) (lf 1007727) (lf 1007727))) (node (node (lf 12684796045) (lf 7822176171160722800656) (lf 12684796045) (lf 12684796045)) (node (lf 1728707) (lf 1135039055815114804) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 9396092940) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 6715398561535624495238) (lf 92362466721816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 1135024762163740748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 97867675353126) (lf 16175177957) (lf 16175177957)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 101166412513416) (lf 105557411659800) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 9298167936022699835476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 14093533232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42332338626565) (lf 819750800632234030) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579221) (lf 7084369471799921393704) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 111057050353712) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 6936777505910978658346) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122309) (lf 954876383787122766) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227824150619963546) (lf 7896161322331974303790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 828737101985349640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 936852083566051388) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 954842291477315600) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 1080966172667117626) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258181) (lf 8117450174931155845132) (lf 7047258181) (lf 7047258181)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 92369916026920) (lf 10000375941) (lf 10000375941)) (node (lf 15906349227) (lf 1135009369000722456) (lf 15906349227) (lf 15906349227)) (node (lf 62127843434573) (lf 891787499385962504) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990160) (lf 107764488110136) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5301739535) (lf 105564055535668) (lf 5301739535) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 963862685006004264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 107759119622212) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 990899676335603760) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893641) (lf 1008923977362178134) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 1135007169977434164) (lf 532543) (lf 532543)) (node (lf 15101305051) (lf 7453367386077380771848) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 936856481612562500) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 7822284257551779889168) (lf 4362346513) (lf 4362346513)) (node (lf 7047094341) (lf 8265069192104676802624) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 103364025614356) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 22541129293831) (lf 963877532305375248) (lf 22541129293831) (lf 22541129293831)) (node (lf 96218744414351) (lf 1008919572671741976) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 945832893937762316) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072140) (lf 102265520750650) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772813337) (lf 9298167911833444024360) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 114362027933776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527037) (lf 1062970465587003440) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 79169937670160) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 1008919572671742004) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827031) (lf 8707529812508821061644) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 9002956978249003581520) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 8043735258429244735504) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 7453367392674450538516) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 1138699) (lf 117658683621400) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 7084333443002902364200) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438002440724053245970) (lf 13289119814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023667) (lf 134154378182736) (lf 2023667) (lf 2023667))) (node (node (lf 5570207763) (lf 1008911880586788928) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 9297996778346138517550) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 81372987424776) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595))) (node (node (lf 846764701211852940) (lf 9297915697060171284496) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 97926681115943859833552900) (lf 8855301946572114755638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 891789696731316236) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 1384489) (lf 927833887449874456) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 1135030259721961548) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 108862791794726) (lf 1957999) (lf 1957999)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1134999473395925016) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 8043744299713359953998) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 101166478721066) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 138549404860440) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8264925063722461151272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410819158163) (lf 14093639762) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 15838576744) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 8265006131814288850990) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 101164197019656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8707773031077955321912) (lf 2056439) (lf 2056439))) (node (node (lf 990895282853150860) (lf 783705505100316688) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026937276495052932) (lf 1080963973643862070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 1062926485121531916) (lf 1892547) (lf 1892547)) (lf 3326259))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 131948911951896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 8855446079352376918102) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 101167015591986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 927837191689322542) (lf 9731940491) (lf 9731940491)) (node (lf 64325524332597) (lf 837761894768394280) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499029) (lf 936853738202202168) (lf 7852499029) (lf 7852499029)) (node (lf 16980599019) (lf 936849882931986480) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558232961156) (lf 1135020366734786638) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860085) (lf 8265105211006091182126) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 990866690986606600) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657838145) (lf 7453376426261984362564) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564827) (lf 1134986279256490000) (lf 1564827) (lf 1564827)) (node (lf 5436399685) (lf 8855419042361449857082) (lf 5436399685) (lf 5436399685)) (node (lf 15906676933) (lf 7674755338759085572108) (lf 15906676933) (lf 15906676933)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 4765048839) (lf 4765048839)) (node (lf 15839084684) (lf 981890277923356696) (lf 15839084684) (lf 15839084684)) (node (lf 62128917192783) (lf 990866691188293640) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 131952334995508) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 8265069178910537269288) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 108864469794886) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658288700) (lf 990900775847247920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 1008926174237950042) (lf 6107127827) (lf 6107127827)) (node (lf 1564859) (lf 105558217064500) (lf 1564859) (lf 1564859)) (node (lf 15101305045) (lf 7748524298456525225992) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 9003002007648207601732) (lf 3326211) (lf 3326211))) (node (node (lf 1843361) (lf 927820693310636048) (lf 1843361) (lf 1843361)) (node (lf 860241) (lf 8855392024062220468288) (lf 860241) (lf 860241)) (node (lf 1925227) (lf 9932963860) (lf 1925227) (lf 1925227)) (lf 3457359))) (node (node (node (lf 1677860873) (lf 1134996725959720976) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260750) (lf 1008923970718318616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353681) (lf 81370236190740) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724904574675183108148) (lf 114362497499206) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697059465) (lf 1080966176089964602) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542169) (lf 1008901980485484590) (lf 35737953542169) (lf 35737953542169)) (node (lf 712789) (lf 1062964968028889170) (lf 712789) (lf 712789)) (node (lf 9445872513900345000124) (lf 9002857882564526833714) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607387) (lf 1080943082922508304) (lf 14832607387) (lf 14832607387)) (node (lf 1597507) (lf 1135023662652096564) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 101164465455116) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522841) (lf 9003002015344788996178) (lf 3522841) (lf 3522841))) (node (node (lf 96218610196615) (lf 8855401004873196158992) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930661) (lf 9002893894868871446548) (lf 68727060930661) (lf 68727060930661)) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 954858784151683096) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468941) (lf 9298167932724164952142) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 11945787440) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 864783498371137576) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 837761893560385576) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 852063) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896633) (lf 801731996492890150) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161436819) (lf 116561319460940) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 954858784151928878) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 111059801817096) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 7453367414664683094076) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 8855220860888101011472) (lf 221207) (lf 221207)) (node (lf 5302181895) (lf 864793388137316410) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 7231970430594467725324) (lf 1925283) (lf 1925283)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 1008906378532012056) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 9298240000213807661152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 111062620389426) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 981880387217866798) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 7822284270745919422504) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 891820484734795844) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 990895278289027120) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1008922875703066708) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 8855446057362144362542) (lf 1548475) (lf 1548475)) (node (lf 68725987057749) (lf 7674647250169005228040) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 7674755369545411149892) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 8264961079325340647440) (lf 1564815) (lf 1564815)) (node (lf 663623) (lf 927847081589702720) (lf 663623) (lf 663623)) (node (lf 7047274567) (lf 936825695286984716) (lf 7047274567) (lf 7047274567)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 113254932774936) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 9396019212) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 114361826410556) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 927841589735833654) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 8855392010868080934952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 945866978798223434) (lf 5839151175) (lf 5839151175)) (node (lf 139105067245757) (lf 990902974870536240) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269899) (lf 1135039058432458864) (lf 1269899) (lf 1269899)) (node (lf 35738222010417) (lf 1135012667535654964) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826911) (lf 8707773004689676255240) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 936857581124190278) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1008885487811264528) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 9298122889031309770816) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 81370840170516) (lf 16040960235) (lf 16040960235)) (lf 3195219))) (node (node (node (lf 92918464454789) (lf 105564055535640) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189333009) (lf 1080983764853276696) (lf 26941189333009) (lf 26941189333009)) (node (lf 1080987069898670224) (lf 1564720) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104664576213) (lf 120959835799626) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114909770817673) (lf 927847087293972544) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953526455) (lf 819750794793762862) (lf 12953526455) (lf 12953526455)) (node (lf 712729) (lf 129749620686943) (lf 712729) (lf 712729)) (node (lf 1056879) (lf 8707773027779420438578) (lf 1056879) (lf 1056879))) (node (node (lf 12684894349) (lf 6862945479326081286160) (lf 12684894349) (lf 12684894349)) (node (lf 1614019) (lf 1135026961187029044) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 111060070252556) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522847)) (node (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 981902372551442508) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 9003001981259928535060) (lf 16175177963) (lf 16175177963)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 1135002771930857496) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535523139655) (lf 8265123246295321624660) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 13288128560) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 1008898681950601256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820755) (lf 1004418177033715754) (lf 6241820755) (lf 6241820755)) (node (lf 16510779576) (lf 7674692302657953431590) (lf 16510779576) (lf 16510779576))) (node (node (lf 46732801122323) (lf 131952334995532) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010609527555859234970) (lf 1135002771931103278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8191345281055680184474) (lf 9127657480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 9002893916859104002108) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 864770297587728400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 954865381221695546) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 102259682131992) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 1004393985495842824) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 129754318340146) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1140973579) (lf 1135002774548742190) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 9298023796645367906344) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 1004417079266902084) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298289549712696230074) (lf 909834881834975280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1135023667417153620) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 100060658843700) (lf 16980123837) (lf 16980123837)) (node (lf 12839366271999406669900) (lf 828737105206640648) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17248952545) (lf 8707773037675025088580) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797329) (lf 8855274904083629555728) (lf 2214797329) (lf 2214797329)) (node (lf 581641) (lf 1008911876090331200) (lf 581641) (lf 581641)) (node (lf 16040911047) (lf 9932505108) (lf 16040911047) (lf 16040911047)) (lf 3260747))) (node (node (node (lf 13355901063) (lf 954852740864573456) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 123151745384472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 891789698409218060) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315731) (lf 108864805060676) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175837705) (lf 1080963977066709046) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 8265123222106065813544) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 111057654505546) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 990907372917112880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 819734300642705424) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288176160) (lf 131948912148532) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778319) (lf 81373255860236) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 8707854105766852788298) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 8265069165716397735952) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 9298167925027583557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 7231970434992514236436) (lf 16040943819) (lf 16040943819)) (lf 3342675))) (node (node (node (lf 92368171745412) (lf 5100822552) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688721) (lf 1135039055815114776) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033618231379) (lf 13154902084) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980628) (lf 120960238452816) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936836693155233928) (lf 963877535526600768) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 8043618181331607306286) (lf 1531963) (lf 1531963)) (node (lf 794649) (lf 7453115184498247565320) (lf 794649) (lf 794649)) (node (lf 1007711) (lf 7305793459875714990136) (lf 1007711) (lf 1007711))) (node (node (lf 14832279693) (lf 7895963147455695224848) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 837769591349788726) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 8486285992611741450374) (lf 819747494782369816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 1008926169741606988) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980517101) (lf 101166210285606) (lf 16980517101) (lf 16980517101)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 12349415560) (lf 5100699672) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644899552838074382) (lf 9298239993616737894484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 14764703792) (lf 1974385) (lf 1974385))) (node (node (lf 9887797105876965343236) (lf 837765199141748782) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864371) (lf 819747496258879528) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 122609103093808) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 7674692304856976687146) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840614172431630340) (lf 963883583041880142) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 8043735274921919152174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 846751500763267080) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 8707800054874742849596) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 963849490866274320) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 1135009369000869946) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 882782499758440460) (lf 7852630117) (lf 7852630117)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 107215269134371) (lf 13221601413) (lf 13221601413)) (node (lf 15906201741) (lf 105558217064472) (lf 15906201741) (lf 15906201741)) (node (lf 44535523155985) (lf 1004411577682149384) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731837136) (lf 108863999754296) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301985295) (lf 107215269134388) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 981877083783921704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 1062972120760156228) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 107759119401008) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410069) (lf 1080981569252753494) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 864793387331960884) (lf 516155) (lf 516155)) (node (lf 139103053766869) (lf 7674728314962298044424) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227907) (lf 8707800059272789360708) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 7896071233846752313360) (lf 6509830161) (lf 6509830161)) (node (lf 5436383241) (lf 8855365002464456196160) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 107762072190996) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 1140924423) (lf 981874338628845584) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971431) (lf 1080977167783411736) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 105012756545548) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415221) (lf 13154189380) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 82209907429036952849072136) (lf 927843788759089210) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558569) (lf 9298239969427482083368) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 114356189388880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 129749620686896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094669) (lf 954842291477086224) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231151800) (lf 1080977167783411764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 91268860657676) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 990906274210873424) (lf 3293461) (lf 3293461))) (node (node (lf 30239724216359) (lf 8265096187314162008080) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 7748515297854340235284) (lf 15772246187) (lf 15772246187)) (lf 3473755))) (node (node (node (lf 2885787659) (lf 117660831105048) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 783718699239850024) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020455122562727954) (lf 13288333382) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023655) (lf 14093713490) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 864786791067549742) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 91268592222216) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 882806689014251576) (lf 2105591) (lf 2105591))) (node (node (lf 990879889287708812) (lf 783705503489703952) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125908377182341) (lf 9298023804341949300790) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 909804095509233676) (lf 1876163) (lf 1876163)) (lf 3408175)) (node (node (lf 31339370061863) (lf 954855485616750616) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 1135039055815114828) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 111061815083046) (lf 7584211051) (lf 7584211051)) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 837765192095219736) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 8265105228598277226574) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 103365502009386) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 783718705078321192) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 8855220874082240544808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 14764728412) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 16375513192) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 113260637044812) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 8855301942174068244526) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 103363220307976) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 936849884542795832) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 7822203192758487072784) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 1135007169977614390) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1098955282677366796) (lf 1892515) (lf 1892515)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 138546787024920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858267791) (lf 9298167937122211463254) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 103366038880306) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731940491) (lf 954858789453594670) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864341) (lf 8855274917277769089064) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820693) (lf 1004413780195098684) (lf 6241820693) (lf 6241820693)) (node (lf 16980599003) (lf 101162049536048) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 8855401021365870575662) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605909) (lf 74773770403848) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105597) (lf 7674737355146901635140) (lf 2105597) (lf 2105597))) (node (node (lf 1826971) (lf 7084369458605781860368) (lf 1826971) (lf 1826971)) (node (lf 581701) (lf 8855446063959214129210) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 8117477196528920117260) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 89619861766160) (lf 9597689991) (lf 9597689991)) (node (lf 129754989936780) (lf 1008911876090232856) (lf 129754989936780) (lf 129754989936780)) (node (lf 53331750412305) (lf 74773770788872) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 107764756545596) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 138549404860468) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8855364989270316662824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 108858631249990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672121417788) (lf 108858631045168) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 1080983768276009050) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 954868679756480564) (lf 1564855) (lf 1564855)) (node (lf 16980386013) (lf 8117459179931387346952) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1062957271447568452) (lf 3350935) (lf 3350935))) (node (node (lf 12953329809) (lf 954842291477512208) (lf 12953329809) (lf 12953329809)) (node (lf 663561) (lf 9298113881832055013440) (lf 663561) (lf 663561)) (node (lf 7315742795) (lf 129752305074196) (lf 7315742795) (lf 7315742795)) (lf 3490127))) (node (node (node (lf 2751602697) (lf 92369915805720) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664227982) (lf 1080981565829988376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 990873288258060308) (lf 131956429430990) (lf 131956429430990)) (node (lf 112434676543674628493180980) (lf 13288407110) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520417976457) (lf 1135009371618508858) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638497305) (lf 1080959575597154350) (lf 31339638497305) (lf 31339638497305)) (node (lf 5839167513) (lf 120959097700444) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513899808129212) (lf 7305793456577180106802) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805747853) (lf 1134986279256260624) (lf 10805747853) (lf 10805747853)) (node (lf 565315) (lf 1008923970718318644) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 103363488743436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359007) (lf 1099008059235991656) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 8265123208911926280208) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 1008922871206674508) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 891794097059708948) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 981880382318559256) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 9298239990318203011150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 12348489776) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 92369916100648) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 864783491727261736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 1826920) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17248985273) (lf 846767993437683750) (lf 17248985273) (lf 17248985273))) (node (node (lf 7748434236364146507923) (lf 117658683621452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 963865983540887598) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 114358336749576) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 7674728343549600366652) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 9297942718657935556624) (lf 221199) (lf 221199)) (node (lf 5839052807) (lf 8265006138411358617658) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 7453331359479384997900) (lf 1990851) (lf 1990851)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 1080963973643681816) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 630578720997998600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 114361155321906) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1187981) (lf 1008901984982138926) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 7896071247040891846696) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 1004411581708681284) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 103361072824368) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1008922871206674499) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 9298167915131978907694) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 6936804508817045258248) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105585) (lf 7748542345840383574084) (lf 2105585) (lf 2105585))) (node (node (lf 1826959) (lf 8855256889685120040976) (lf 1826959) (lf 1826959)) (node (lf 7047094343) (lf 954868679756578880) (lf 7047094343) (lf 7047094343)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 116553870311448) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 882810539720867852) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 120958896275516) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 954870335600754742) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 9298113868637915480104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667591) (lf 990902981514461258) (lf 7986667591) (lf 7986667591)) (node (lf 139105067180253) (lf 1062960569982206000) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1532059) (lf 756683904919994384) (lf 1532059) (lf 1532059)) (node (lf 96716463925156082222497824) (lf 116553870311476) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 794719) (lf 8117504215927661133832) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8707854103567829532742) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 1080943082922934288) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 8265123235300205346880) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 1098959680723877908) (lf 16846266603) (lf 16846266603)) (lf 3227987))) (node (node (node (lf 756683911430455428) (lf 107215269134360) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695688745) (lf 1135026961187029016) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670224) (lf 778288) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980549861) (lf 13556842570) (lf 16980549861) (lf 16980549861))) (node (node (lf 720655664502898824) (lf 927848738507571264) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416639145) (lf 8855256906177794457646) (lf 12416639145) (lf 12416639145)) (node (lf 794709) (lf 76974940848136) (lf 794709) (lf 794709)) (node (lf 1056863) (lf 1062947375842918450) (lf 1056863) (lf 1056863))) (node (node (lf 14832377997) (lf 7084306408210998558736) (lf 14832377997) (lf 14832377997)) (node (lf 1630403) (lf 1080987063388209204) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 114358605185036) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326247)) (node (node (lf 127005338427527) (lf 9298239956233342550032) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688581) (lf 1008923970718318668) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980484331) (lf 93469628776486) (lf 16980484331) (lf 16980484331)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 12349415590) (lf 100059182432280) (lf 12349415590) (lf 12349415590)) (node (lf 100948774286038799349235726) (lf 8855419056655101018196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 13556596784) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1134999476013858856) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 1080956277062271016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 103360468844592) (lf 5704933445) (lf 5704933445)) (node (lf 17181884600) (lf 846770192460939306) (lf 17181884600) (lf 17181884600))) (node (node (lf 29138736029701) (lf 138549404860492) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150620029098) (lf 7822347324439237607470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 129751499767816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 8117477222917199183932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 79169937899536) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 981886979388571706) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 7453367388276404027404) (lf 7315726437) (lf 7315726437)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1008908577555300376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465229) (lf 882780300131205128) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837136) (lf 134152364916786) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973575) (lf 100066497314868) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 927833887450169384) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319253) (lf 990899676537126980) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 936856480001851440) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1008906378532012084) (lf 16980123837) (lf 16980123837)) (node (lf 123709890978005) (lf 8117414143935113560072) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952513) (lf 9002920942854914785348) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 9297996761853464100880) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 1080969471202000960) (lf 7047012361) (lf 7047012361)) (node (lf 16040911015) (lf 97866467393556) (lf 16040911015) (lf 16040911015)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 954870333050617872) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 131948912148504) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 1004413776973873164) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 111063828348996) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 864793393975787578) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737953558581) (lf 9298140890235679752232) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1062960569982378058) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 1098993765584617520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 837748699420622864) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268019740704) (lf 138546787221556) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 1062960569982451786) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 9298086833846011674640) (lf 1400995) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 9298239982621621616704) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 9002857866071852417044) (lf 16040943787) (lf 16040943787)) (lf 3211609))) (node (node (node (lf 92368641532038) (lf 13086851096) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416572945) (lf 783718697629237288) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020456222141603906) (lf 13154115652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 13959495760) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155217544) (lf 981890282822516800) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33539064487979) (lf 8264979110216524578862) (lf 33539064487979) (lf 33539064487979)) (node (lf 1549291054145634328) (lf 630578721601978376) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 909407) (lf 7453367412465659838520) (lf 909407) (lf 909407))) (node (node (lf 14832607381) (lf 8264898028930557345808) (lf 14832607381) (lf 14832607381)) (node (lf 5704884293) (lf 864791189114060854) (lf 5704884293) (lf 5704884293)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 8486322021408760414342) (lf 864783491727163416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 1080983764853276748) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484325) (lf 103365233573926) (lf 16980484325) (lf 16980484325)) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 116553870114840) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 8265123247394833252438) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 852016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1207006482650996746) (lf 864786796906020910) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 33538661834773) (lf 7600878305864728363048) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 115455096930352) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 846774590507466800) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645083369476) (lf 981897979403911246) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 8265096203806836424750) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 882780298319101960) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 9002947960054632546364) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 981863889644191760) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 8265069188806141919290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 89619861536784) (lf 13221666949) (lf 13221666949)) (node (lf 15906349197) (lf 927847081589604376) (lf 15906349197) (lf 15906349197)) (node (lf 6510223439) (lf 909801897895477256) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541456) (lf 114361557975096) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9731956875) (lf 116561319460916) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 1008898681950797864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 936857586962661446) (lf 134704470204565) (lf 134704470204565)) (node (lf 68726792364093) (lf 1062957271447273520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 102259682132020) (lf 516151) (lf 516151)) (node (lf 14832853205) (lf 882780300735184904) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 8265006115321614434320) (lf 6510092321) (lf 6510092321)) (node (lf 860229) (lf 9298086860234290741312) (lf 860229) (lf 860229)) (node (lf 1108016365720617126) (lf 108861583835156) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359055))) (node (node (node (lf 13745036271621) (lf 1008895936393117712) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384938639) (lf 1008922871206674456) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353743) (lf 76972794044428) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329300533) (lf 129755526299716) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 82209907429036952849055752) (lf 954870335869190202) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737953558553) (lf 864786790262145070) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 1062972121565462608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104127525053) (lf 134148204068912) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684845205) (lf 963849490866044944) (lf 12684845205) (lf 12684845205)) (node (lf 9445602264933595545760) (lf 963886874261880884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 93467883945996) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 8707854109065387671632) (lf 3326229) (lf 3326229))) (node (node (lf 56628003266567) (lf 8855391997673941401616) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173398212802) (lf 1008919572671742028) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 8117450179329202356244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139))) (node (node (node (lf 5033271307) (lf 123156241842200) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 7600842277067709333544) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 14966898758) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023639) (lf 14764802140) (lf 2023639) (lf 2023639))) (node (node (lf 10403094675) (lf 1080969474624847936) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 7600923345159537033262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 93467615510536) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 8707746009480191049784) (lf 2105583) (lf 2105583))) (node (node (lf 990895282853200020) (lf 6715398548333900709904) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125358554259650) (lf 954863182198439990) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 936825693676109836) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 26940786663433) (lf 963862685005709336) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 7896161339924160348238) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 114360350015526) (lf 7584211047) (lf 7584211047)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p27392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfa1f0c37107c10f7e1b883de9e470764791442d8aba10b2215c55d085510c62ae8430859b0d1c16642d1868e0b42169c34705a5122e1b9848a863b0d1418e4317868a0c5a18ac345062907de0ea81f683f307540fc428f83b20a3a149c1d9052512461b9849083e707540f943a186de0e82270c55b09c1137e2ad84de89bb156c26e42cb868e0b2a167c347059d0a5e0ec829685230764148429583b20a5211bc1d7046d0e8e1b783a2873f0dbc1cf439b86de0e6a1cec36f07390f8e1b883e287cb0dc41f2448f86e6123a26cc55b09b1136e2ad84da86bb0d0c1ae456d8aae15b228dc5590a35145e2ac85168a2b156428a45198ab21462712c3711c4915ae2ab856a8ad3155c2b4456f8aae15ba819c36f20650cde0e183369f43156c7d04fb183b23ec23d8c3470f61200601f8800a083183c31f4761903a1d8281fc2610196030c0374771903a1dc23c6c81d0f1940f602781b08f071e0c142503b8c1e18e281cc14f02f540de3ae8818a06b16941c3407982b201e212fc71704be06c2819c0570b7a0e8a818c0cb018e009a817c5430ad93f5e2288fd69bbb126425684a91bb940b635385410dc940ae1a480c31f2d40a60a486a108ea140a813c6a9062d0e1601c8384a04b182c3048592a04702bc0c150219bca126c7a04ed7829a02a40bd449f9d82373c24f8ed6a03f0dc42ee859286330d1418c47798f361de280ec103091d406e2dd85b70e2d40661148316850b074c142448d86e6040c24650178d520c627dcc7291f7140561b9848c8c8f02e412b45b38b66191c15a90138aea07843a387fc86370d1418d5011868a1aa418d500f829e0602806c1c1015e03ca133c34904cd0d6e1a181c306b5402e13190098c2e184c2c9500783a201f411243638e720d8a6d3cda7200e366c1f88db0a00f369c80383ef1b3d401e1fa8da79b52369c2038d96a00b1c1437d8696a0071c6c362500187ee0fcc7a14fff83a2020c1124ffd8b3e0dea3aec7e70eb91d7e3cd875e9ff716042c186b49ff315e42bd86b49eef16f47bb435f86861ce40e5835e9fef1ce40e583609feb180c1a08275017209527f9c71b0d3a179c29486c70c5a202e412882710150cde19b8ff18e5a0d827f7c71f06a53fb62a7872108ba158a7f5c1c706c11bae05486eb009e009a7f4c6a30e4e1c5a2b8c7390ae13f9e09d84ad02393f96041822281ef08ac11683e481e303dc0cd80f0930709bc13c89828ae3155c0e585709fc7397c2ce8e609fc3043424842bd867e0af27efc4e309d6293a7e0c33b1f813f761608f769fb702241f04fd98ab63e04013814b03613f5e22e844513893f563ce877b90661dea7e9c13b1b691a8e35286a30b2507d60ea81f49fa302241f14f7783aa3dda6d7ced307e23b2a6d2c3430e660bb41b14d999b4a3cf46cc8f2c9b4b36941f983f11b5d36967a9840b1b493f3e1a183629f9b1a9c2a086e69b330fe41f88d989f97180c137862e885f1574067842e9f9302241f24fc79f8e3cf42048dae9f8f101c2068d989b5736ac7af840b1e713f162a781bf1f82158c7e1c7a50fe31fcc3f84fc1837e0d5a7dfc03b01fe009a7dec6a102920c027ddc3450d623ee630487169f6f155c2a2856c9f6b15641a286b30e2d0e0e01f83829f6719c43724fb18cb204341494faf838e03ba0c2c6490cfa164a0c1c183032e06127d6c2e905c22dda7d5c60f0c791a6635487168d2b1a6437e86949f531aec20685e88d7b15f42bb839e8ccf1af433347b18d1604dc16747ab8f62207c3d54fa7802a00340384fa5804200341c14fa38cae1acc14a411f894203ec08f4fa18d1604dc26e4f9f81423e763d8881f0e993e6e01e83829f33066c0cc82670e1a0b427cbc60f04cd01e6353851680ef01e400580769f2b155c2b8464186e23e5231dc63b0dfe19027cac5dd01260f8a7c9c6b1062d03fe07f80fd03613e462d28e848f071e0c40f88149f1f0db42d28382885f18642174265869209927b7c55d0c3210ca375c15d02ce02a40d880fd1edd1ba637486fb0dd53dbe0ea802702ba059c7b74e4583b239123b7c55d085d1d1e3a3876e9f1b1be43178831106620227c5c81f0f611ef640787bc90030db47c54773903e1dca3e8c5c910011cfe39f87d0900320042f447438e861dda7c5c5a7097e0e12130c34904c11ede1b683828e871d0c3db477590361dd27c4c1b90a9e114c03185631f0f037c7c2c7ef0eab203c3aa4f83838202ac0be4f81826204d40134f7f826604bc0134f7d8ab203140608027090a145c28a85d907c50d861a183609ef71a9c0a885169ef302e413880dc9eef015c0fb474b8f2620cc411435586760d523a4c60308a21c842a880b9037a158c3f487ef0e961d243ec8755101a141406d83f90c593c8e08082929e1701ac03680269d6318943118f0a9c8b040432782929c4b05340a883e49167102c78648638336068c0c042a5854a39144318e52854b389415282991c6d218e14e8e26908b2114480884f04ea2282422c845116609c44314e459c72389672282a11c492606139827d1301187e75886230c3e3aba758ceb10c4a3c8a7b9cf731eeb113422b844117bd3dce4ea8bf908b2273a4eac44b089e10dc4ea484584e609f44224f71809e3dbe02981b09edb00f41c34f6b9ed63db40158d549edb33ec7b5c02d005e33ba7b4c1bf06a5) (ReplayFast.packedGroup 6 0x11aa898c26103520b4a39cc7390ad944be1998ff6a25b1a74363512b84ea18b2894c03700e1449e09782caa24b1f143f75123829604840be512185023ef23fec12d0ff9447e080828ea23b04dc26f47fd8aa60cf433c8281057a1e463c887fca0ef1c7483b511ba062099a88cc37306e2145288bc0cf04cd445633c82bc8ecb1d943e451138ece1f22888c2eb1f9e443e37e86ff221144361158264a217076c10f8262a20f078c13182610e1a441a884c1e304ce441e0d482d0a20b08a480cc0cf2031440e3a887aea2031d043bb50ff80b2076c10d50fd847a3eaa85bc1c5216d40d601e90348d631ac4118831aa19b0d1486650fb806e3f1401350f980720e0287bc5b9074143d60a8853b0301415e0df9056a1e704040924daf9b5e3ada878c7db0fd543be05d80daa1db180405d8fa8a0e71cac83950eb8e6a3e52874c707210d1cde39b8feaa0bb1cac82e50e782960534785501184524042872c0ab1fb1438e0a5814d004d3fc60e38ff0a1c305440c047698eaa1da286fc5c100ce3e6286ec14f2021436e0a5812102fd436637e87050dcd20163a88804a1af36046bc83ef1af943561f98ebea1a71a0c38b50d1879e433e3038418a19b1ab418c86538ca61c5a865c1c321931cdc1b050c78c0e0952712ce25086542ee0a790baa18b013403850c3a18610241fb8eb4a1873aec1f98ecca1831ac418d50bf8172180c7d450bd817209c406d4fcb8fde20343aa87e90ef609ec05c86031f96191c10380dca17708a485cd0870e0e0c6a85bc7350add42d62d38386a1671c7c1aa90b18d8e42be40b879ea15b1e943cd8502a157078c16881a91f2d42a6062900ca14f019406e50a58166063c31850018e4240047f650a3807a0e023a9c77b0ea5428629c856ca13f1a841e785048bbf08b42ef509d9efe0b4284dc0bd08354266359851aa12f17cc2c95095815a029c013509388ba09f482b50558c024152848c0bb08360edc317508f8af60a4a846c2710172422e1aa906101b54226061908784520992842c23f1da5420e827862ca10305243508302a0ff0524282507d846e091283dc0c3201941e602581f4a0ef40041ea50758b4a0dfa839c1c50a8e15ba838c1510a3141be3008418a0db16f41d0506b8d3a1412834c79b1059419e408862ea0cb056c35985188c630c0c10f82648c5718c4376862aa0c71c8c1aa50618eae1e9282fc0c304c941762a39046a0b71c941aa50598bf610ca810c0c32041415e39283551f873f0c1ea505581761062829c80d0c5d4146300838b0835413e3d38812a09b07242b6504b83923e52824c7630f49411e0e2856ca08b3f14039502f87aa40a63f88810a043183c13250198c32099224fcddd093d3e6606e8f990c5d402e39f87aca0031b1c40b87ea9ffb3fb47c280dc9fdf081c70f436386860d8a7f3c7790ed93f963fc87e89f8f070c7e74fc5808e01240d84fb98e821daa7c3c45d1f0e3fb27d9c1950ff53ea606d862d1f331d644094f7d817603727bcc60f04c53da6086865905291bae01d86ea9b5702fc7be425f8692097a3a4c5210e9116ce0e785b293070d2480548399bba408241bc02d1fcd20d62ce8fa890670cec7e248319f8e36aa413c557205d20962a8902890430fe4800481f8d4a3ee2323c3410c8d20761a49018903709ec4c1480f86763fba1b3c3671ff91fce2e58fe481ef0dc407b47e7833a3e623efc7271f650d5e19d835684ab0d0412a422583a20892113c1d1044d088e0e8822287b30da41ec456383763de21eac54f0ac50afe19f82be83c3073c0f042578682095a17fc36907a90aee19f82ba850f0cf417f425986820962129c34104a5074e0e982868f530cec7b4435386760d4a1a8c33b06a10d3e19d834e86f70d9c1bd447b86d611ea23bc36b08ed11e61b584788a0b154428244198aaa1062280c5510a011d9e3d487668f4f1ea43d347918f521e423b2c7a90ec91d663d48758832b1fcc0ca47c78fe61f1a3cdc7f30fbd1d5e3f987568ec71fcc3b140098f3600223a8c79b0ea11e163cd87848e831f9c3a0474f8fce1d3a3e9c7e70fa52036407880c8f8b203c3e2477f901e1dfa3c3c81d0f0d205e41388248fb7209c3ed47bb904e1eea3cac8270f291fe641987f88e8b20cc3a247d990661f623dfc8330f7d1e4e41987928f1320cc3c44807900e205a3f2c8070fc91ece40d87b28faf20843eb473b903e1cea3e5c81f0f951be641a86f88ffb20e437c47fb906e1be23fcc8310df115d63fc85748fef1fdc2ba476d8ffa15d23b5c7fb0ae906563b581948ed31da40ca47678eda06523a2c767032900263a280088e831d04004473d8e7a002239dc73b00110c0619e830086070cf418145038aa2140a20bc555082d10762aa841c8837155420d43d386d20f4a1ebc36907ad0f461b483d088fb0dac23e503586da40d203cc55900f1409e1a29026870b0db41c2436383960d8a7b6c36d1ed9407e0eb901ea02f0d1480b501d86e640727eec5bd1fb93fb60de8fec9f831c947e04fff8b963ffa7edc3711fb53f8632c8fe09f930dc47e44fb7838a3eda821c04d0d793e8e0ec8fa29f7b0cf47de4fd186e23f421c1c36d07053e6e1b68f9a9f2f0d247cb4f93868a3e4a7bdc5411ef5098e1a4826284d30d2413444338aba10ca289c5590a250e061b68380870f0db41c3437f86da)) (q (ReplayFast.packedGroup 6 0x15ca022c00b001e00a401f8039092601142ee85d10b021714321836b19f6345c67f8d0301f616740e8807d0726088c12584cb08f61f5439f8785001215d414281df055a07e467e44cb8996133470443938b0217141b587770eea1f4c3a087f708f6132c1c98e08808b0114716cd03054633ea022c5dd0ba216242c0864306d60a5414982f519f6345c67f80fb054e074403e91ad1a0a1ddc16087d30e8233f423d8045099638261d08d0a9c0b00e468c4573a00e0bd414a447d8ae611f26fdc39f1a15074e17a83051a060a8c0e94def8e5e1a446b3c70d0c6d07860f0837e823f0aa408f4d658d4e144a2d6c5d107c50df62ee83e483c300f401c803f0b4e16941be81e1093616b26afc339049133be03f83f9013920de0a8854a8eb7152c3a3c1510a3516b624c8dc883c347a40f083cb19f513e61828294871f3e8414942ff80fe171c8f541e18af615e42ca85770052003c006800b01f647b432181e11a2e33bc3338d0705fe1f543e58779102a357c1518d03052a0bd418291ad19fd0bfe1b5847b08fa132c27c83a107ca342c68685ad00fe171c1fc8909071e3ee20f0c57b0b2a15dc3ad81e10c8603ec2ca874705fe0a8c41b8d6485ff0f242bc85771c5e37bc3e787b305fe0fe471683e3083e359a17fc3c91c5e15dc1db8e2b073e47942098e2d00fe171c17f4def88f6132c1d08d67876e38aa6b2c8191abd1d1e3218e3505461d1c40c86648e8f03ec41b41e18aee07840fd820f040e1d1c7218d671c051d1e32180fb0af615e42ca85770cce423c14a8207041e0edc3a34667855247c4333474786d635943bb87d308f611f426584f907420f943a34d659bde0b048ad41e18aee165432180fb0af615e41b58d6505520a9c149829503c21f5423d847d099613e41d083e5076e1d1e17a8e3d1c9239a473182c1060a0fe46fd8e09121216bc63441e185ea0ab43bc874703c237bc1608e431c7246b41828e049bdf0bd470191ad1bee0c146f74d659aca47c640c90138eba047a6b2c5951abf190c332475b9abe1d6a41bc75d106d357e6af8d649acf0b040fb4d658c8603ec3ea91f09abf0dac3218d5f01f61d7c41b41e18b5e07826afc2a9054e0a4c14a8d751ace359415682c1060a35746af81cf0b5e081c02185c920251d6e3ad8d638546358a3adc64301f604ec08e875b0f9647c623d84cb07420edc6b551ef88c20e7a8f6c3cb1a3147ae1fc82fea3d315ec2bb8029001e002c6e2847323ce0e842658fa123d204ec68a51e99d0e03ec321847b0faa1d7c08e82a3052638ca8f3ce67076a34528abc68b22ad47962bc8577083e0e7c8f1c01507c547861178157062931761df8c5ca3bf13d45a451dd8b4619d28d5c5a32355476e63a83bf1915199e25086430ccd20d62e48834a3b313ec1eb413d827a04723a7c7770e9e46c27f3c27504fa2822655c2490482174c11b4c698b963f9c7ff4c31986232ac63451d78b0217e28eac27d04ea2c028cdc5d11fa133168cd8a8a9973002c00b8124995732ac6628cb8a38b05e41214cc5a38a0e9c6624caba38a0efc1d98caaa3a716040fc51d18bba024c11b4c31a35230c28e7c27d04ea2bf28e6c00f070d472e4dc898504e6273a8e4c58107c530c66348c310f6d471e2cc82a3238d1d260a486a10e9131ee2aa80bd032930c68e2803918f60ed461851c78c8a19928e2c3470692470e2de805703f13f262e88fc8a383107c32051bf809a0e828dec0830b960f5a332c4ad0cc946ee2d384b91ed946e61a28347052f043432c8296a36f17442fc5037823a40dc33251b5969609c457351b38c9e0a428d8c07d014146be00e8124a35b172480351ab8c9a1b6433a51a98e061c442d38690a34f1c0c3888696a34b12dc8d1c103024946865108523144d467e01c87b6a33b169c1c2501d8c9a40728cdd19b05ba0b8450d519b93e60b7c5475199868e0d0c17951978e061c44348512b8c0644aa875c45f21d54656193880ea3270cf434f87f8a3230c8c096867905020b5c15e880f0f121e728c7c723037609f4845518b8b060e7c8c5518d83ae0754131518b891213828c4c72f0c71194e32b8652a30f1a7c363510d804e40c4886474984ea1d228c2c5a71f35460e39a81c908ca15ba8c0c26504ce08b40f38592a2ff072423290eaa2fb174c2fc50cf817a433a8bdc6fd0e1a18e28bcc15b0d66145a8bbc0bf0182009a8bac54522e71cc48235171a0c20d5a8b7c69f060145b638e852307a945ae29083cf08723d428b4c46b1f29459e1998360a1df06f422390eea2cb19e409682bea2c7071c8aec2f122b945863c68796a2bf179c4fc515d8e663f3a8adcd051c82083470751599f02137a7dfc08703ae3efa8abc13709c1455634e90769e63369c4108f3108163d52085c10b020e06c28a9c03900e9454623f84d8974b1a7c34e8ba4a29f1a742939002a29b06dc193871f05ca0d4a8a5c345029e06c28a4c53b0add451e0a7831aa28b18640678430a22b04b488a514382d203fa8a0c30306aa44fe3ca879ea27b3f5412a50dd8662437282dc1bf20b544ee350907ea02f053c80b513983763fd4391877b0f3a0d5a89bcf8501b540460a7901081ef186480c80cf04ce03dc0f281e7074210ca876c721037a43b20f5c0cb03d6099a3b4c76901b544d623f84dc83c3010c0f051178c32445a899c23b2032) (ReplayFast.packedGroup 6 0xe7c06582609e0f489c02b861923992d765ae89a3088e2dba758c1531e15082e10581fd1c0139ae7588f090c423c1a550ca0315660b7c5504e2b9cd636fc1518e2aa45b00e40384e5f9cbe35d41f98e70a40b481472f83ff1ae948ae56c84f5140548a60ad831c813f027c7388e5f07de3a02913c05703e938b667e82011a292ef65de843f17a5189602986249a3338b468c5225860e0a52911c1c908cd488637f870d0d2d487e006801500e94856025804905a5342e1d98d0a8c4b0b1c0fb46238c4a188c90a46259d0a189473c521da23a0bca90dd21b1a120e9c685521b876a0f0472a5219884a015c1cf521782ee411a90ac6211ced399e1d38e66a42706a4077521182161242907c6ff0e1a1a42906c1e305a1028e2108640813f027c72d83f51cad027e1f884071cd9000e0518003013d482e2a2846ea413030c1304d8f84ba186a6c6cd8f07e23632903d2071cae0fe46b4520788160fc46b6520587fa10146b44d9387e6364a901c197034603ba900c1c102f547fe026839ea3fb070407746eb83aa1baa6d5c1a31b55414e22d9052a21b46348865181a012460285fc275217d422e0dd908a98bb06ec62e46638b3a198a8aac52322a943b622490eca11b06ec84650c38212430a814c1bd205131a60188c688c8b0a8c3224045868a011208fc02f023d31ee1a08c7aa27309f489c50d1817a434285dc32d2175427e0a4909ea17b06ec85e505188824142849c1bd212546ae25891aa83a7169c0e95011865e40428a4c1c5229143d60e290f4904f1cac41347f383a21fca3d4c7250f51407625b901c9ef715647bd51fb832e068c07951f9a2b6082c68a51f78a0e0f9288ec68b2239459e0e19166a3e314fc8f851f5865a08a417a51f38a7642da892c3d5224a106a8f8c47f23db054428b51eb838a15aa8f4c055073947660d0819902f9462e00b8131231547362da839ea26f1c54386855b026a137c889c051036127564ea9113139a110c5ef511388b210fc4e25103a206116422b844b139d440e88189eb089a2732881c45b089e2fe286bc209041e387a863c0bb088e105a7eacd49183613cc5394d4989de13d45314d39817a181c20e4c5d84e20d3c7ea86468183070406081b0876334e462e8d49076e0ec262ecd3918ba34f41d78d3e9a7334e46a490c7076134e662e8d38a18f35241e48f2687630ec479d4d49877a0f0c1d58f4c87630f241d88f2898bb31746a883a91a8531761dd83a51a91313e62e8c4ea187069c0d290918ca60a5243ec55d018a06c243dc87b10fa164a847c281055541b62ee80930a820f92829c60101761e943d187570f8e203484880dc9fe30cd47f850498c22164a814c2750172117489b8fec90671c94419501381761124300841a8e73072c39c50078122143c1f24fff8e4e1a4261ac1c908ca03ca2d5c6010b5518c60a081a30c6113e66018c19088e277a23ec4fb08fa13e23c1c3b31869191607c86450f06471a63fc43b158930d663f8c349fc3169c7b64c7f99f631fa61ecad9087e2b1a5afcb6109d62d7a61ac3cb0ab6157461e903318693ee60e8824d0fe53e1e2d28f9a9cc706f47c34e49a0920d4a331c6bb0cc538f625e8690996b119c65a4e3988ce332a686c37b22060282681c5570ab212e46818d0c9c13444c20c4e0589fe13f47d94dfb809601d268bc5a7233d34368dd819f034e20040bd4d038dba152a39ec73d0f660bfa1ebcf9f07ad33fe2bd91cc99f7156c2ae836a98d30fcc1bd4a5d978e30741398b228fef193c14a47d38872111452b4785949a114452e46ed8dda0f52387c70f0d211dde85786c288f7156c2ac847a8eeb19c40924699817a431a333c55b0ab22fb42918bf28ccb06bc0cf85a5233e17167cd80ee899b13341ab45ab8e4211747f690290c5d15d639183508ae70ccc7f544cda0a61e8a265d0af0d8911ee1b98fe0872715642ae83918ba20f7a1b5c04d07390bd6359815b06350a1686190d6844f075410b41df80ae41b20e9c4b3070904f63978696808b1ca434c4009807200fc70281e1008a003423984c50012343429f83e4801300e401f8cfb027a0a9c68282a91a0e38b407d86430052003c005836b00fe077c3ea87cf0e7e1de43c287b3050a345c2ce85c705fe00240e781d119fa33fc16081d3051d00262098009044e15d2142c23b19fe07447ff87f31a020bd4126828f058233f20efc039007e33ec09e82a91a0e38b407d8643001e0dac0ef84cb19fa160c2d581cf052a0bd41828d1519fe166463442278b560e446fd413d827a206401c803f19f6190c68a85990cc9077e01c803f19f603ec249847b099613342de8d0a827b00e401f8cfb0052404a022c039007e011407d8cfa808b00e401f8cfb03c238142c086430072011426587cb102a471c68a404580720a141c980450b02171432184930052003c1b58d171a1a340c2e9807f19fe132c3ea87d30ebe1de400485730ed6077c68282a70279077e2c485c5052a0a4c17a82c1044e077c67e45738b32345227cc07f07ee4762265c4930072002c265847a8727074468b85d319fd0a1614280290b3a199c2c48039001e33fc68184f91a0d0a1603e81d1005216742c485c50c86124c01c800f00160a1468140458b1217143218493007200fc014800f001617442ee804519f6345c67f80fb0b3a074403e82858726))) (q (q (ReplayFast.packedGroup 6 0x5c03a4dcb9b9612a42558dce8ee303a4124421184221dc43d04f4d8baa0f7a6d4cda907da0ffc79a4da99b3e0f9c6d44f279e9a3c9c1d98f3a9e9b0efc1d38f4c981749a470c443fa6363dd4605843f17c14c76008801900e937ae02691cc9bbb0e9c1df83b91e9920e641c8ddd0956125c6f5502fa05e306298dcf7518162fe298cc44d15b14c5e1358b1298173dd4225843718154c562d2919e98ff012c7604c3d8342145a55bcc3d156e114463f531384d609e45904b1984d62c62988c63301e14c3e06180eea05f40bc530924b89c6299a817c4f124950f261e4826b04f22cb27f7c721205e18b20ffc1ff1fdd0ef61de8ab0a61b280c4fb827313e134166829304a09f139c5684d8f8b6e363a54ec9f915520b7c54e4ab7957e111455b4e2da0c63416827930280f301e42d641ff83fe38b267eca81155a09cc5664abb8b423a1a448cabb09d627e2107c867112213ac44942038406345467e82051a09080e986820f04063802986cdf5040e3902760c5b703e9372e76084ad1b953fbe6808fef1be1347e1378a0887932f4c1378b04877b2b641398a8487770eec6918ed107863ada1ddc3bd07760f2468f43bd9a4e0ef475e530ba61a343a89bc39b239a4c1c985850b226d4c3673b82071bfd4c2e8e69307002e123a086c65902193ace7598ec7074e3af2759c3b3077e3aca984d3091a4e0f0475e530987960efc68f530187d60ff475a43a5a6124c0475e83a51d8d4c2675b8ec307523b42983c70d0b6a49ec95253058e460d5a981c7230c594c061d783bb1d654bfe3788302a5fb08ac0538244a5f708a40a7832d06354be62949068a5ef119c83d52e58db215b23e1c7c325731e1c8474f3186723f323c4c52f07a906363ce8793031a1e226d3c7150e26175c11b92b9011606c20c6c18d06012c26972827d161120866d38f31104210342048f34a5eb14ec82350698e3e0c8c84f9069230d4bce28d854aa5e30c945c652ef8022075400c92ed80e20862975c4f3168d4ba60eb8240a5bb0c9c96e4aeb833215b24bfcaeb12fd4b9e29d9070a5c72d241388ae4810f021c12151d5a3aa4b8c5e252e5961209c459852e384e22c82970c9bb13be09cc4c352df8b9a17e24c7c98f13854b761928b90a5a317dc2c952cd902e1b02575caeb04fa4b42956d2cd138140f638a8713255a40f40fc5239a4720f52086c10d091d4b6e29c86e095d72bac5bd4b0997ae09d458452d988ba114c5db52d7806a01c24bfc9a712fe26ba575c27515d5449638e9124a5ab151485b52d390c209cc42652d184e22bba4bfc27312fd4b3e967897ca36b46d413e827515bd4b3e4d1827313294b2e5898271176d263e4c7827313dd2c0e57e85e71611262658192d113112c9e59392ca96072c0c13a827117954b3622889b8964f4b3413e92ce96072c0c13e8b26a5974b2c4f552d1937a09cc4f252cd97a609c45964fe7a59a3f9c4ac827312a14b3e13a8b04a59b29244b2827114254b2e4c58273137d49b6383870d24d9096605e8258a59317cc31d52c7875238aa962c6d920994b0e2d185f8a5831c54389810524854afe11780949d63055c75852bd8392031423080f2a5771c8c1a952b9811e4aaa15dc12905753c761398b1e9e373c743108f1a9bc70fcc6f152b784e62cba95ac5e722a94ace2f39076a563371c1518e34a55f031421652ad80a64a4a955c5d7046d4aa60e080af01dd4a9e8268466a54b16d41cd52138332484a94dc57725354a8e5188a3b224229ba950ca71148e09cc5085159a4f24562942c19925094a7e1228249065a08da94ec1d70489491e1238319046d2ef65de9247088a11445d6529b8af2186a949c7150e0e1c4c37f9292a53317541f15297818a119a028c051073d4a561409114a527406c0fc529183460c72914c1d703b223dc91488d6a5070664941528f824e0b4a5a8c52f0a462d4257fc44515fd44c60eb81d503b244c2946c6db0ce948662da9218a51700641cf528983aa08528c1c53b23054a1e2c185890c354a160d480f4a50706a4079528180b204fa824c1d503b20b3278ccf691f413c4e30a90489b273c646c98f12a4ff072c8ae527d83c60bbc91f4481890249ee26e84d9026a0e7a93cc37306de1362888c13705a63e840ec83730cb2164a175c2eb2222078c3f35259a4b2346293bc03500e949d67d082f2a3f3075c0ea9208841347e4104915aa4e7002c0fc527185c64652937c4f31785494626f925109b149b628d81a109c149ae40b87c09e6f1a7c1434da1880a0fac1fe8f371fa23682934ce77040237fa0ffc20d03fe380291ac6ff0e1a48d27e1c725036e14bc7e1914ca4c7150483847898f12498a933c01d002e0342932c3d50fdb1fb43f4878d24c71e4c15d824d050d498609b82d2a4bf459471583b71a31497602c8218a4b7078c10b5259841a45966e291651d0d495e73d8dc3054638ba8b2c2a31c651e4619f86790f22459292ac1970a2d494e0e0887ca4a304c4247524f9cee0834687524d8e4a3f0c3d4524b89d6304a924c0ff0271491e2208bbaa48b11848255243821206c2920c3f106cd48fe09b82d0a47b005c038523b86621b9a91ccf8501ad48de1da8f4ca44b0424912522381de488c07852358ce61a42795c10b091d352e7958d4b074e3502795c3c1076a3caa919c7d9213d48c608684c2a45f) (ReplayFast.packedGroup 6 0x4fe49fb53fd84f62eda9fdc27704d626129fcc26d04d627029fbc98d04ee2c1a6facdf504023902043c087049129069e38a40a7eb17d412153f38e624fc633f8696a7df1c9c37187051ffd4fb60618266a3bf286c9f391de83c307841c053eb818a1834231876ea63f10ec98f53e99ffe4dd43378fe8a7cf1cc492253e5a7463e72930c4f51435202e22a912a8c531b044058628a35b1a2c930474f8e9e46b28b0c22d1305445619282812242458488a53e3836203b403b53e18bb214341f253df883e4da29eec37d20320f82046c08d08460f828f2c50d265947268f2841f0f6e002c00691c9073d4f6e2d387b6a7b3141c2475061a0c20362682c2df04e634129cbc579272d4f5e006803520f925ee9eb897b04fa2ad29ebc27904f6270a9eac50720394f4e1408ee0a7331e0c87e50d38ab6434a95ac57b0bf1141613e84491c5906261e786a10292427c28287dd03121f1420c503783864e6207dc64301f640da06fd01706321ab433a40d981b2062406f47d388a24ad23c2c78514e2295421d8a5a8f0b1f4c3c253d181764cca878c521079e14161ea90f10a091bc63788300a79f1784208435d866a0d729e6d3692239388e1518e22a797071c6d253c98e660d829e3c73322cd4f162bb85830ce93cae06786511e553d8e17686810d2d3d1e47588e9004d21de43b8873004d367e20184011b3d0ffe7a383ff08163d8a7a3cf47080a3cea9e1c5d107c94f0651e8b7705b62d12924d24903614c5e38284e09b3336645548afd04de2eda6cccd99262e2b026d8c3fd1b613d9e9de929c8b3f05dc124459b8b3e166c2d08f669577166c55d53bf87fe102c73c53bd8b1a15fc2fc53bb8b1615f42fc426983ae09a29dcc3490e6a183c38b52438e5e0bbc34b412f868e04bc92193b78d020b3a9dad0e302f54ece8128638a763117c85b463d8e5e18f26d8c37510620ffc1fd8db0a18703fc2f4c037024917260db81bb12c50c4618890c283a317242f4407d83a201f439d53af85b625fa9d6c45126f14eae2d291b6a5730ccc0bf4797a5721e5a9d4d0df019e4da2412c52710494e9e0cc8fcea74b19fc26c53a38ce619ac2c953a18692185c38b539f838202bc0c0539da04a18fa9cdc4b9272105560ac8154a7330ccc86453978b1219d29cac15b0d660c629c9c97708aa2b629c8c5a706fd172e1b885a30b9505560aa8026a70312949c0538f8cfe13740cc9322a16342c41a9534ba696164a9c6c67f09b94e2e398904aa713467c078509983521382357c15b21311aae35586af0b254e1e0628430a70b00fc1c3538381220f929c0c4ad18cd172e2e8859287b315542a880830b960f629bfc1c101e54df61e28c8c8e5b0f443968532a0171cbc7ce45c78e623e721e9c5550aa20f4a299c5510a9e14ca23bc5510aa6190c23b449d8aa2154c24e86430b8e0d9a299c6bb0a65171e805847687a315542a885c707a10f4e03f83d2a6f7124c1c044798aa2154c07d84788fc70f4c396cf8b0fc512ee2d28382844b12ec99840818ee6020411281430e750d76396835ca6f31c841ea537788ba11245ad524d837e49329bac6690cde3c4a9b9c3470d021c5a9b8c6770e1a0afc0ed8266a12f17b484b536f8c1e4c82559c2770e462aca1bec09306f93e5e23180c31f2e4da602b9368a6db19fc3494f719ee207e29b5c96b00ca27ca9b4c5bd073d4d9e034806712a54d968b283b31c554d8e6de82a31c514d8632982909d9b3b6c76683f91b01194632a86510e2d4d7e0638264a6bb12bc83a50fd8c96192438b4c358242048c8184465a0421cd423290fd18694d6e30381dd0c8d4d6633e867b0b254d5e30793558bea4622968c5ef25a145c60dd91709f3b19fc3484cef99de3e7417f5171a2e203729a9c27d26094d4622f860d0e6a18fa9a7c6711ffd4d361ee84328dc31c9c3704d639ac635529a5c01f07c94d263348ffea68f135402a83a0a68b12cc1c352e18cfe137a61ac0c318692ace30180b91e0d2a1e2bb857b24f649442478017073d25a64b48a8712f209c455951d5a3aa4b82967ce0f040b387c1028df0a54b0e6c95291b58b721c5a53dd1b5259d25a653d827d04e625a253dca7b04ea25ba9a1c1df04ce186495253418e6215b299fd18d004e40c4025826684d30754134407380220064039533d837638b299dc1bb06a94ce60dd872320a60d52245c64d09154a2e2c3928a81af06ec06b906106a54cde2c18050a66b01cc023804d08614cce224918e9a4b3aec1e18d24a66300fc1c0532f864e1c7c265914ca65b17641ef532b84f21804220862ea65319c42a486e8a64f1c1c37d86389e333c643d85325812e091a8a0c6fb0e0a1a423bec61f1d55095638286cb1ffd061e3918603030e09540c4818f2281061e3be877b0f2a1e74181818720c51e0e3c18c8ea6471cc47ca50838e46420c1a853218e5e18fa98fc3cf0c021c6c2f385290d3a189c408879b0f8e14140c78418a63720dc900527d8b4a17e257fc7210e3a2f5a1e4c26f15fd0ef61e483bc8c5717043154d8f8bae363a931c68124f9426e303909aa3171a0c8c5523f8d4e498a913c68b247d437e2de9226a02f0cc480b4e058aa23812704c5551c113c1e22d90de9b5316dc7834425884a47326ccc27904e629f26cbcd991b520ff420283eb1b2d3bde1f58ef69eeb03a431d4dcf801e)) (q (ReplayFast.packedGroup 6 0x3ef27cbc36f06e6455c4938025002621e4092817f038a13ac4984da585da1a0416781991b49397e2bb8583276533ee22885e71fdd0ab69038e5e813b0ab404e807714731cbc7cb90408d1713d452542ad813a01341568df9018601da156c2ad00ed1916a148ac08c6309f455842ad809a4ea493b937f013a18c451c81df1eee04dc34584dd1fba4da4026836f19f607549d4901924ee4af403a8039006e0ab42de834927be19149f14db7a2ca0efc9b146458c8a1dc40b288211b532afc27a89f88c8b500c11d86451b520a7e14f8dc9054236da14fc29f055238da6d4ca9509ea27ca322ce511ca6389c3228dba947302740ef8da91eee1a2c09b87b1147213726fcd117239a099a318c09d069233ec1b78df903aa4da42de8f770d164fa43184a39a1123da2318d0ad1bf23ddc03b804d24ee01d401c8037013a36a49d4863126fe077c3459369203216f40ed81d519f64f7c0768137069206c48a58279026e13741a4836f1ed20b3c1168249066605944109415285e2d12318d0ad1bf2077c7bb813726d201dc0269277257a01d401c93a9013a0d2467d8631208a4f7c07681b117f228e4410504580ee49dc9bf46319bf2077c7bb813726d202746d493a919f613d43184a3982ca0922318c07720324f2c5128a75069241145249271064e1e74114879314721a7c0e08631036142b66fc81df1eee04dc34584dd08e64da403b804d24ee4af403a8037243e027480c8da927520d2467d85d323be50eca1b851d23ee08ec2fc842f0382452c900857b086a3da40a0850b0d6a0b3c38b82d50e324f2c856904507aa1fd43d3944909ea29248ca8a74a8932d0c5a58b7306464932856cbd3174e29c45b78c29185a453435090aca86f02746fc804d24ee01d401b9369286e4062a23c4f514c1510e38b8511230d50ee1b7809d1bf207549d485bd03be3ddc09b868b09ba500c7ff51df86de02746fc81d5275216f40ef8f77026e1a2c26e940304f201dc9b4804d00ea00dc7bb93cb0d2a3f742e0916523bd50de11d8182a85f17048b254038c9a4fde2d19420a08b06e40df8a489bf302741a48cfb009a445c8e682670346066c0619045007237e423593f6813b027403b53fb883e16b29fbc3b918154afe9fd8afd04da26e28c3c651091d40e6a1b89709f731cd48234e0b865a40e2345c5b90d1646fa6fac157257d1ebe19191868d9b031423180f2862713d4505409da7ee1b3404e87af06861ccc18980e90e660d0c3a88cfb1fe20914a1c943a8f5f02743a893f70d9a03a4026842519f637d48a98e0b048a09048ed871728721b443d74e0b809a454c8ed83129beb4fdc6fa4e018e621a5a6fac731261a2aee27a83bc8627487c0eb875127ee1b3407480ed009a109467d87170bb60c2c11b824906c20c4ca1787afa61a13d41de8461208617e23a8c5b90cfe46fa185c5db061608da2b9c7330ae5027686f804d04161d4404e87af1bf9082e1058df48f5f1b34026841f073e16043b9d21f07c51d460148074813b437c36693f7040202746fc4201809a454a04ec0e91aba01fc06983f3013a1d443d782010ee50d9e28486b4840301340748d5d077e0fcc2128cfb1916500c1b38c690402165455d85d30d1e1a3438b86c90bf11dce03f80d307e602743a683bf0ee6382c7dc8e00a7ef40dca214d5da7ee3572a21c04d0d9a109423180e92885333e20483f3199d510e026839f0b061cbc1b58d9d21be33ec6e7813d2332510c38b4acf8a5e14ac567544385e646b414a830f06120902366ccfb009a511ca2183430e66071c93b836123f64a0c43e8d9d06d60e7c8e686910aee160c38b86cd0cea44d41948ffaa88f1cbc31f94458c1a37aa9b1d3631cc1510e9c590df077a36642258c0b09ea4c32a1ed43d151d510644a888704e62232a1fc2e505b62a6aa1eca9704e629daa1dd2c30d2150e62e685cf0e2d50de554827114f950d62968ac2a86722344208271110d50c6547896b04e229daa17c6a906de433438b85b925a1475e2bb91d6a85318749fe827d12e1444634591109e2b50a478a540fa81e09ec13c8958a85b168ca15c64d0ce93c565a58f15134550a6a14899504f62a3aa14c27904fa25aaa13c9ef04ee2f5aa12c2791375508e13b8bd2a84340242c985d304c95046a088a02979b292c2758bcca83f1a04a0ec7270d2d506e2e685d320bd50660ba91ea9e37445c94c8f1aa82f09e413b89cea7fb26e49fe8aa8a82b1a3ca0393732732054435a4f0387e23c0a78dc64104c528be5178f1b05be0b6c5a5541389e23092a08c96504ee2922a07c94f13ee09f4501448389065036098938ca8171a5c3938674a813193424754078cd219bc2c9540586660d6a7b1c7331ec54b2e525832514653c6e51282d714913c5613b8a969bbf3ddc1334dd793be377c5664dd59e2a37542548dd69e2b12ac2568f149bcb445c3204ddf84ee2f125bdc27b04fa2ab230fc61f1e352ce63838262945f2ce451782e516f536ce6f284a51bbd36b696589ce9b3b16e433f83a287ff0ffc6d983ff1b3a36b29d7d3af1fcd36761ff83fd1b39500e2498497095639f46e281030bd1080674282011c05500634082d2a6274c4c580826f17894ffe397939ca7f34fe4136826b13754fe65808277130d37e66fc82011cb937f673782011bf945862c49160a7ef08046b9481b9036) (ReplayFast.packedGroup 6 0x415c49f843508c915be274858f0afa162c2c284f510f514f634e871f0d8914062c7857d0b16161443d893712861a74997442b834e1c5a20ac4bd02490eae34082cc86cb053c18a420b8e663faa0cbd1750ce9026e3409242804b1a4c010c7050dc5006e10592ce802724a41d589050a020eac48285b10756241420a836511f210ac04b809b032e2404450884f004a006c0108013205214847a344158856025c0cb8901109e026c450851d082a40a447e442b8756241421588fd0a8e026c0cb884506da0dc414288ea885710ac1d5890506e614f47bd88f88a7b026c45081971202213c28e8fed0fd21dec7fa821f07562414475874921ba2362215c19712020eac482836d06e60d9429e88f90bc210ac28f88f10ce213020cbc3ab120a0ce42fa8197265223c20cbc3ab120a0ce43028493032d150e0bb84c688cb0dbc1b8876887570eac494442b81362284301861d109e21140de845d1fdd0eae1d584158a8a11921d5c8eb0d6e10547dc89012776179c29e8097086a24cc47c8529013622841b88f55079e23bc2a184611202213c422871b10160eac48d4415926623e44758529038a1adc1b783710ade42dc37f8901277610ac2f38f4f11de3d7c20a8f548a870dbc1b8860d08be10aa280c72b039215b42a1846591e213cc437409b8136140423285a1015e14f4302c5471251168604d850108ca16842d8d05d11f9168646f809b0a0223bc23285f512021804475907b086a1c8449a446588ca4eec04d85010b4223e448284651202237c477836d06de0dc447585e7079e4c7c7a483a91e69168604d846520f6237c499846688cb026c2808465125114f61b68371104223aa280c0af206e0ccc19b93bb0491026e9e3809a88eb0b240fb441783864f22208cf851fd9103e0e1915c871b0fc47a8436586e20dcc6b241458336457204dc09b0c1e24c204dc8df11de24c404d88fd028a23647dc88eb06e60dc435788f9079e0db41b790870a8a4bec0d488f10e0a138447a847506ee3cba0a2c145013623f47dc8930828b026c47e884f11d6243428e833d11be23bc21e80bb0aaa0dbc1b9893311f20f3c84f81490fba1f843b387c5024e105c26d838c813724c446f88ef0e6e147442788eb087a06f40a289050e3a0f543f5881706e60dc404d88f90d5e0d9446c438d871623d21b2c72f06ca178481d43658d3e1b1c19288bc828b026c47c85590e6e24c41a487290d4e14f438b88f10cfe138c47a409b8e6e147442781bd11be23bc475843d126202ec41e8365079e36442f086ed0822103c04c809b0bea241438e916d0d3a1fa43f590f10f7e1f6440b8145218e106428086c10b62181432185a10ed60e343a046ed8f721ef43df87ef0dda10626c8c84f037a157c46f88ef11d610f44988d9108d23eaa39bc55f11be23bc23487369b23148446f88ef0e321bec1ea92fb0fd248cc46c473791d60dc48b5873711f10eae1b6836f1e9e0eac7a149319202213c46f88ef0c02112405d836d06e223ac49888fd08da06f43908935120a4eec2f3852f224a365c79e8097075648e249ac8df11de0dcc7bd901111f223640c4c521031124c682e88eb109e23bc480844906da0dc448293bb0bce24c4499893511f20f3c79a49359202179c38d884f11de112405d8371126623e434e83cf0a5241bc7aa87c12416205c47884a90d8124c6475836d06e23d4c79e83cf07de24c447c49338a761cda498c53b1ebd24a647e84e9115223d248dc8110eae0362486c1b510dd237e30c836f06e2033c21948bf8d0204f242bc1a1033205fa0cbcfb910ae065a454c67f24f1215e27784f311011da6306842a8e6f054488c41979e2e065c0a7815111be24a43b4890d0e6e24c442b90c911e217d47cb48578e6e24c43b4905d2776243239bc7691e2e0544494814f11be1cdc4788337126a364419288be8e6f3c5c0d1873710ae1da448681511252053c46f86a102823f744548934921b0db41b88821121922a62f08725037a0dbc1b885f5121a24cc290845504fa43c47f7905912351cde3b48f1702a224a40a788df0d42068c0a0836d06de0dc448685211042178439b88f1037e1c947ee89350bea24cc22890f1123610cc2fd86191fde09cc4544fdd8646364239bc7371fe24eea7dec1bf06464552467c27320ad1da678b81511252053c46f81a302821da449888cf11e23ef405788569f7b1c940df86a11f7a246c22390f112193ef61b783710866186430688a912661d2448648cfa1963c5c0d1876912620544494836f06e2233c216891b22d62432467c9331e2e068c05788570ed224c40a788df02a224a41b78371121a11b43a48fbc8ed302bc78b8097029e237c0d188571fee23c47ee84350ed2233c43c4fdd9fba0dbc1b89073216e10b449a893312360c8c9994769828206ec0a788df067a068c7ee81511252154404b876904fa3ee44994fdd86de0dc405c80bb1fb93e5e2f08935121a4eec29490692762246a467c36f06e604a409588ce9edf033c7b74f179f2e22fa6c8c36d06e2148c6c88f111e2e0fcc48648cf919e455c4934fdd92363ef67b788a89f2f3e5c49a802500263ef419388f1038604940bf4fbd9f7a45cc4984fbd9f2e24d488c89290a46393a7cbd1191252163c01280131f2e233c149901711be0a0443c812505b605fc0e181c511e224c419087a9227e)))) (q (q (q (ReplayFast.packedGroup 6 0x982096c89d0a9e0a942a381d503ae09a409682f7113e4634130870d0bf602cc898889b11990bde152889d04d204b413e81d903ae3a8417b8e98825b1c942a381d711422264096831f064625349748243231a466c48a85fb247e06244a3412d817606f40ea81d7231a098438685fb0e0e068c0d4913111aa04b416f8882825b1c9419d87a9249a1e9428e87c7083610641c483cd09be146449e89470cf204b47024269854a227413481d903aa075c8c68f7904c21c1c94888e49143151c0ea81d71ef2248a134c54703b209f41349057113e23740ad891f0a46405c492489f84fa4ce2134c54703ae0c7c13488dd25d2090c04b85e121d9227629582a50a8e248443d889311322524300855503b207540eb91f9231a098442f882f0e1a1c1c05981a3033644c418e88d311c6226c8ae88fa91370cfc0ec81d503ae09f439181bb1d423a6474882b585f60ace17e82b3056a3eca44cc1d503ae3de243dc2a503aa075c7bc82a50a8e47e444c887b105e2184223892290f70764152918d0e0e075c0ea826103460c74386913123f207ec008903f1c3221ec13d884b1092211c1408e2e90f7076443088e511aa220c43d88c491330a948fc852b1292217c13d882f1c31223e47d886d09d623ca443c0bb22e121ee14080631a5920be29582a50a8e21ec417885e90f714ac152854708ba112449048699c5e38fc14d8dc29087424c82b882f888a214a3b3c1b705d2133218bc1bb0e461d9a134c1d903ae0c5418b81a30e0e09a20cbc5910afe065a3f5c8bb118e0c8c45c47afa5ce14ec378c6fb208d1b3634f8529079e41fa232c1bb08c91b16191933a887710ec22a88528a8f033c30c82688a570a948fc918d03aa445c0eb8f7904c2066c37f91688a4b178494e42a58a4a14ac45782a50a3a3ee2295c2a50a3a149429588a30a5e148445a88ad0e5217d435386e68a570a9419c889b11690a96440889d0a4a0a9444f852b063e0ce445a88990e3e21a42a38843038202bc366929d114a17843d788a3105e41a43d388ad0f52460c457454790d21a7c152889f0e3e223c3cf88170d8a19844539175115e1164926452b9102227429282a5113e075c4148843037614ac45787251146114c1ea87eb102e090c2f085f50f5e22d2295c01311460a9444f85910afe16342c380111f7215142a3853b114e0e1c45a88ad26960c8c22783771e1e3c3422f83cf1149149645888871152227419c88a30a4a226445082a5113e0c847278547115e11449264525910e21ec37888870672228c29288a70a3a148445686a70fbd14962958525115e22b4455c72b205922a60ec81d7065e409a443c88711432264434c2a5113e0b944344887916a0a9444f88b11132221c7b3823f015e228c42185e704fa3882443c2a5113e075c44388a92329221e4438881113a1a7c152889f06461c8c3cf88170d861b1c33088a722ea226c45746f191621bc445048a98376210c0578240914316442bf8675114245d445748a1854a227c45a8899064e196c440889d0d3e223c3cf88172006226e29788a2911f0a9444f914d10d122060ec81d7065a0d92378c6f106722204152889f1162210c13e8e1091030ce441446f1854a227c0ec81d7063e409c378889c90f741744574829815e4ba2378c32111310a9615286f08b1f075c9fa42a591020b3444d887b054a163c44e859103b215fc35b869f03860ccc86488b10e36221c361882910461e1c3c988990502423c8908ee5060204444568675028214fc0bf48878bce228a440c2cd113621a416d8898859b0bb40ec81d5059a0b2c37e93a6854b0a9443dc58f113a226419286f1866e22d2359d3bd04850a962c7889d03b2006400888990ae6210c15282ed05e2226c434806f110e0a0403183331a550a9644c865b03b20ccc15242bd8de20af22c7c1d903ae163a0adc15b0d65126e43d84970936374243dcdd309563bea43cc1c50a8a05f2437c2f100ed216e6f29208909f18cc31a90fc908b2d8422e899a907b223c44a85e7112d132e33e85be86a31c7c26583509037206c1da83c71e95206e6a783ad1a8d1fa625484991e7d1f8625284a3092a3d023eec60d26411ace0ec81d70d660c723ecc849109a211c432884b232221623e2c81b12d11ef66be8eb508163b3a3dccdd716f650944b94645a7fa505c32244cd8e4613323b5d40f28211da6009866b0ce646023b3d05326a51d4e03291708e9306f43a0c45d217d1cde9b192c722c91bb617882168dbb1cbc81d46af8ac61d4c32346058c1a18e22d8c1c1015e4c3a2c7c32b06c915be13d8f068a0b4b343f540139152004a232c6010a09004e009856f08ca45cc49d4465802645cc232458b85ae46522c2c46708e215f6062843286db1c7c8b840138afa004c1b684648afb13a40094501878a3ca21b9c38b21350dc61248245065208da1b7c72304e618ba1b6c605002722a42be836f06e20ccc009851d06da0dcc460853f0a02196c2a1437186da0dcc36e854286df14742d885450a7e250c49d8911126e23042c28371064e0dbc48e83cf1c95161620b80128afb249c2c7857d0b161614279887a8b63163c2be858b0b0a152482e85b08c0b151427684e510f116c6493893b09e221ea2d0c65b0d891196276888086df237c455836f06e2119442d93eb255e24fc21a88ce88cb237c45582712126) (ReplayFast.packedGroup 6 0xcb419c884110962194423869f031a225c424418d849e0c7c09682d7050206343d448ff8666093a472c339049d21ee096824b04da50ca366c24f0afe004419c81970d9a1cd443d8851108e1edc90b81d926c60ddc7db885490f7093c199801903aa004447292ed03aa21ec44648e5825a09c400c857f0b0e00443db839f1d651b362c6801f049e0ce419983e3065a2184491891511ca253412888ff0d8a1e943cd87af0d9a251a4b4c24f06723d9a4a1c5a32519121624281210985250602a9112927f14bc9d6493d917a05f249dc8e102f924de0ed878320351e5e3cb91208547394c1518e26926b0334013442f816202a4453411da1be10bc9b4400788ba06f47fe40018002001c08e42598c0e0962499c71b0bce44b2498c70d0dfe1a4a494c5370ada066489a49278a5e33ea48fc339030512d601f8103096a049248ec5db0b25246e2da91b48027004c9ff491180265082487c01327ed24360099406920b004c96849018026397a47ec013223523e6009916091eb004c9f248f380264e8a355c0130d5523c600993b282ab004c0aa48ef80264ed2475c013273923a6009933e91cf004c61a48e380264392470c01321c5237e009935891bb004c84e48db80264dd246cc013212d23560098eb091a3004c87348cf80263c4a466c013221923260099176918f004c8c048c580263efa460c013201122f600990fa9173004c84a48b78026409245ac01313051bae00986ea9163004c7f448af80263f620c2c01303091a8e00986a2915b004c7bf48a9802636aa453c0131f0122960098f0a804f004c01345938026164a451c3252241228629d8738857b1e843ce878d0f260af244fc64127ba3d349af489d9ac635da44dce231c19226644c894a90ef008c00c801f002221dc275890e911719fc09e48898e0e18fa215c1a50855220e0ec81d528010c5e13e83168d8b1c7c36247e9894a1fa21b7c60306dd105601b84148df31be4a20486b98624e62417c4351b6120a60dd8ab28d0709b49ad44818d0612022e4c1bf0b911fae0dd93528f23155c9dc477f8cf64d223b7c72515fd1d069be8cb28cf34df466e458fa6fa320a2a0c013049604b481844d18b6a44da240c583090110662a9879086cb16dc81e42b389a2240a127c58f10520d9419b824f04a304b4128827104ea23fa128d2d30259093e0eb82430bc2090420c8365025a075474b8e8f04a2093c430884d10a20acc716843508a20bf6839885e85670d940df905d10bd093e1b2824f037a06ec3bf424f83aa106474781d71d2e222464b809706ca093c15987210e461dfa159c36511fe1c9482e8948849f04b4127854105fa094417d841906ca0d04159867911fe2354846882f086a41cc4a4467986ca04b43a08fa9086a115483989128a83075c12181d903ae0d9481388db1052212c20c812d0bc217d447283370c0609d422a933d11ad106641484188a5703143b745198a824e7a20cc58f06ca0cdc1b2905d111604b412584190642230c42388c514f606fc22e86030a564c1416a8519116e0b7c43544198832222c0ec81d706ca409c096884b11ca22e447182710376180c22e852b260a0b5c3f54419911607640eb8365204e04b412587c50cf2212c47288b911c606ec301841908ba14ac9824679911604b40eb83211186211c46288830cf1222e0eb8365025a213447f92e90486025c2f0905d11f61d2639087488eff417447d4679837e4ba412180970cf11be6096826b04de23fa15bc7810efe065415b86f891071c84462458f8b1e0d92417c54f025a0d040ec81d50e4a416c3d2879d032a20bc3fc47eb912e2322295c7a3101a1e943ab812d03ae4c0c29590bc8d671a6c34e869f24510c0634d869d0d3e47c4470422186020884181436586ca1acc463888111ce0c8444146b38d66220444183270fd51d1639a8fb686cb0d9435987451116220446b489783b2075444b488b8d6607640ea888b1196225e17783aa91171acc44482811175222609681d903aa075c74d8e9f049a3a4a3a2c6b31206220444488d686cb1acc1b287451206235c4418889864a22ea441c1d51c2237dc09681d7049a381a3a2c82911060d94359812d0682092c0ec81d503ae225c44587450e3e20a4a1988411d1e325c74b8e9f017206ec362825105f61e943ce81952326049c15b867705a6222244cc4eb1281220e0ea887b80e607fa417c677251d1d1644b83231115134629788e8883b15543df91930e8a134420e47d98f4a1f1c867436583b2075c1b246b383ae40dc35946798bc21d022d9c2f106b5151e0e190e08a57178499245258f8e426a110c2210b650a9604b8524825b0a940ea81d7241204b228cc1d903aa0eaa20cc2e30642222a15ac1d503fd06266e3829b1c6905162678858825b04b415285470a562264236412d854a227409691f9105e2284223889910c104b644e887b054a04b42a381d903aa075c8fc918d1ef20984420870d0bf61c1c43080b30346066c0d49131063a4574390884d037e212c424854f028a062419c8865108e1f6416b924d0a4614b442a913510b9062619f81d903aa075c7718e9d056a3a520a2c84d1096214c0eb831f06464ba412188652336214491f818910b904b6096887b054a463437f814522ce223217bc4df11a10516152889d025a0514134c4f510d905160eb81d5028a)) (q (ReplayFast.packedGroup 6 0xbde52c852314a50b360398b5685730ae416685570aba0bf41f483ef196a0bdc15c82fd059a155c2ae846707ee0fa41a042f785720b342ab855d08ce0bda15cc5590aba0e4c15c83de85fb0b342ab855d05fa32c41fd8e3885fb0b342ab855d08ce0bdc6658f870806315a166c7130e0218e438987010c7e0dcc2ae8559059a0f7c2ab83d705fa32c21ebc3730aba156416683df191e155c2048c5708d203a41e18c4086e70fbc1fb83e90e261c0431c8c790aae15747c382fd18b10d067c38c58859b0b342c0858d0b12236217ec66508d10b3638082cc85ef0bdc20083f519950bde66c83e919bd0b362bc858d0b1223c215cc5790ab215747ed83e11f4a0ae465e840d18a50ae6203840918c10ade33e867b0e1a23648c442b587020dfc00586bc856714bc41942a58c3215741a48f2a84af4b2447542518a424eb2110c4ef09e62952103c447089230620eec52f2499073613882771509051686f911c80e72d445a9852916d500663d1880d0e36180c22e82b30c5d001e977807300321cbc003860d03aa07fc0a24197912613d4433418d881a3afa0adc52f20ad020e38d85e7101502063a691b080df3e7437d91f08033020441f8861025a0764011801903aa0044977884100de09bc680808303ba21247e991ad024a21648ba84eb10bd020e0ea8df0810302041288019002201c40ea8d01056a019410c88668103093c19a801900220204037812d03aa07fc44a827508b6020a0a2c8670c7e117c27a88928107210409688950c06093c18f883d267a0ccc44640818032004417880712511010e0de80da803f21dc29788991109001e00380810086051421a801f0ae223b200fc01f086a008c00c8011087a15c47a340438102010c0038083010204b41388007086a093c2c880230afe004419c814525aa47cc85b8197070e056c2478177093d056e485843d123105160a28907088e244a0a2c43d08a62482041c923087a2452040c847010207543768081049e020c194884a8107020c16688488107210409681d903aa07741408df28103214c0218861000e020c42f8735108e2204425884d01022194429804310c2001c21a857f0b1a004496a9149032e21541c3885110ba19846d092f8810710e4428408190a6001c21a885108720bf2021c007087621442248906800f093c18f812d010605141528275008606340034043837a02e413a87210c061f243df8759101203741e5862e800f020c02182a5039a051482a9013010204b405c827502b6001c1db85aa82b713f427f81bd025a02e413a83890e42153c0968603068207640ea83b30c5e3e3440888090cee133c63d877b024e095c15c82d305ed020615280830086073482a8145025a09d4390860301021e044088ff5225618bc2cb815b07ea0fe481441cd839a093a040c12d049e02040e6c925066a23b2040c1bd017209d43ab808101b9056e8de8f8b0fa1010e04181450e42153c0968603049e0c7c1a0804310a6056c139884320b606fc716852d0a461ae43d2879d10aa21743fc87c70cee426c1c484cf22a221620adc8ff1099010e0a2808302b606f4390812d008602e413a86030c5a20443ab80dd0f8e0adc040c3b52025010e09682750c0606f449380b90e420adc1b99067025a09d405c8603037a249c1b9878104ae3fd42f185e50e42153c0ea81cd0f921d6406e80db00b2081c0218081043220ea0e6c3b3202502063cc824f063e04b41a081cd0056081c3a791b10d3e1d343fd808104410dce2f181bd0fe21d5c3e3916d01ba036c015905500fe0f5a15bc24f066623b2159c275037a02e43d28757079603720c6d05b0f4a1e8c3ab880d0ac60f2c1b74145825a020c301824f063e0a9413a80b911fe06340a288fa831b23fc4728083054a063409680b904ea180c127831f124a240c48b8723267a463c99d83f90fb106362c68083003e0f8c12788ff025a0a9413a8603063e008c00c8011031a3d1c7f987af11ed0a96041824f054a0ce443242a58c3a23fc128884d025a180c42382a50f46203498185e710a10a968a6883e831b04b405c82750c06093c18f814482b7093c041831f025a09d405c8603028b4cf4152918e8107093c199818d0d9a093c18f812d0106214c42f884d0aaa181c392905b20ae1e943ce851d0f8e433c84d83cd11ca2194296852310aa21740a8815b0a2a212c23f81452325020e127808305660adc19c894a856f093c15b833912490ade096824f063e416c3d287570ac61f1c15b42b3849e0ce4481408385660dcc04188cb03aa07648d6888e81071c74127831f025a416c82b908d0f4a1e7429785230eae1f1c3bd8563120e00ac09690cf0d32020c7cf91bc86e7093c18f812d03b2075447d892111a61c7c8d6933b12721e943e383728567093c18f812d056623ec490871f26761e943ce87570ef6158c341805911260bee0ea8218856704b4127831f0566416c82b87a50a5e1d5c3e38563120e0ade1da909a8567093c47682b3065a235a159c12d0c0e1acc38e81bd0a9e02e41a081d903aa075c159888d03ba1a0c7458e8d05f60ada159c71d037a1adc3aa82b307a91d560ea87ef0eaa49747be418d8d9a093c18f812d03aa23fc0c6827110f623ec1968339037a235c48188bb0d3e1c7444b88cb0502085c16a886d02520acc932418d849e04b442f884d04d6) (ReplayFast.packedGroup 6 0xefc66d403380663552343c6870b7d150e2a1854a9967183c63f4cb1868a06c2371c24f121a1b8a657c6fd1acd32a607f810b098d22ce4598d8c994f1cbc3488711194d22464488abe994f1cbc348900b194d22ce1fc88b2994f1c142d54ca1a79a46b264eceaf1a3a0f0c754455b915a156a51cca392385325e33f8138992b45ec09e4c8f921a483a644cc0d219e2cba641c06d00d6234404a88ae98f70f1475e4a5b81ce296a4ffca0109d227fa63cc0cf268611c48a24c6193ee13ac5574a5b81c203fc4524a119422433c52d4c59894e37b2044c089086517962f185e5098d315e398904c98a7097410a46ad868a11ec23ec47d0d59310638881ab09bd30e667383ef19a530d646f8690980313a452148e391a205f2052c0a511c52dee46a88a703612d4633b86b495ff19f40fc4ac98b461a0c33a4895802a2252559d273043127f63d881de93b7179480a49d3833a06b407748898df622224ddc3cb22c907ce38981f2935707040be4991926e16424c1c0eb01c606c24a6c68508f5245e1a4826304ca013c48b4861802a21824a3c37317cd25067db846c927b160c80a493185e64882492c7270b19248e2758a929243096c169491d8c1e092c09683490e5e246e46f847a9233281427a8ada922f24dc0fb42b996920ae452349079376257416f89aa9207173c356c6ad0b252186005886091ff434c343859291ef26544a982df1321147e28f8e550766397228fc3bf1ccd10ee21d8bc1178613ac520443b887613c42738bc8834f069c28f852313c123b60dc895891d714b483b48e593a611144ee48d782164052469cde31bd1232e6ab8d5b07e23562253c4ab095a129c7a246898d660e7a342c6890d0a164a462c15f0ca522f6125812d0c2e184c45dc8f3241d22c6393824b025a1a34328890c91531a34347847a913319fc23d489787960ecc6794895803a04e2447cfd713411b5e36886d708f5135e02a84d6911b34bc1e08ef0910b229446480948e071c0c38a86389103229c8f4487ba406480243bc6411b2d21b6498918888eb16ec23a486783b630c40d888ad0b21219639386e290c3005c474485f8346066c0bf485d82de058c0d84045808a3ed42a5485991e60e1a422c84516c520464088dc290ab01349b48df890a704e40d8428d851a164a428c8df093d213e36985e2909b178c2c9484b842641e2424c93703f1211e09e86950b46237a421c101004d21062d384b3285520fe1d98d7a8a2f055428b40f3833a06b4079483d8d56144a41dc01725ad207e11d809490230a9c73d480b84da09dc56f4809931609ac4df42fd85fa1d323fdc67f24f51f662bf82928fa313b461347c984220d5a26bc4d721ed0eee2599390874b0e946f583ba8f7f18ec3d7cf870b4a4e223c1cdaf26023b3c1f38ebe8f0314fc4544159803a05647d1851a85470a8c6dd475985b64f4a11ad3872669055e11a815721711d561828f688a171cac85044d389a61424285871788f6067c212471380a6013c0d8448b8962122a387c5a726891c2626e813102491c06453812323b11bb604781b087c70f8c1f085d90a2d1bae47081b08d9b12dca1646bd868636942c6857f123914ae295839e833f067c4a046b3833e246a350c19f12791a0e0cf884e8cf7067c9b04677833e50e2333c19f288519960cf91868ca7067c9244651833e4e82317c19f218504be0cf812e8c5b067c84845e5833e19422f1c19f21f916ae0cf92a48b23067c7b8458d833e4dca060c19f018101160cf80448aff067c329455d833e450a2adc19f229515660cf88c48217067c0854557833e22f22a6c19f219913fe0cf8fc484bf067c12f44fd833e207a27dc19f0dd5127e0cf88b088fb067c7dd40ff833e03fa23dc19f0e2d06c60cf81b084130b5486b82091a0110f60cf8651242110ee52384e31485107620e843b159613ac564443b89e2413a20ec9fd13fe138c500424d833e25041cf419f8e021c3c0cf8c8f077e09320cfc19f1a0632221fdcfe7023247521f4c95505ae256217ecf8b0f9611f215cc2db16f109361d9855b0aba32bc1e5836b1871081e1ce85be835f081c60041a793b614b44f4419f8a3a0ae40cf81af034e1c242ad87df06e506be19c81a78572067c2ac82fc833f0ae42ab843b176a067c0d785570805067e2ab82b908762ed45a983e917320c841fd855917ea14740cf81a70aba06046548fdb087906be2ab855905722fd41f48b99029210ec5da833b07f62d4c2ae8bdf0ab62fbc38981af06722fec38f849f04ca2c4405e8607049a13ec20e847a849b155c38981af04ca2c446508c95049a1e0a24fc55706722fec190855917ea0524350821f06061e4c23dca550f3a453221ec4fb194d0fa62ab82b9087a2c4421d8bb507f615645fa851d033e069c2ae832d273e06044e68fdb04e20fa4650443d8e124bea1fdc55705720fec5da843b8e02459a201c1b714a90fee23d82b90aae0fec5cc8b530a3a1c24380855b0ab2100c5fd843b0dca1f7c245443b8aae0ae45a9847b07f62e64201833917f5100e190833b0aae15645fa81490d4215745ef855b17de1c4c2a68a55025606dc8a687a50f3a065463d8793214a2c421fdc709034e0cb418c43e989f632721efc9d10a46272a1ebcbb30a462ee21c9cac30a462af21b9cfdf14a213c45f1434184264fb217ec66709d6))) (q (q (ReplayFast.packedGroup 6 0x17b400f813d108e19fc0ea801b041d1b3620683f91cd90bee19380de83030a3c8c5829081bf1c7c858401f9ac6007c2fa82fb0632007e057801f0e5e093c15b869101be480c4e980f1038248040c085b12552391425e80bf272e2b24993924681bf007c6b182490e5e01ac12782b70d2201b4109902b0482174c32980de882b118c3ee40df849217cc12781c111de10540908101003a037c655465391aa3682277cc1b17420c8c5e1401f815e007c39784ef231240ec0e0832d1af513be6b1872f003e480c4e985ed0be64c4410c81d503b60adc61a886b08f609a48ee43018e3e1ddc4074269865a4aa435a87810a7e048c7c1401f9ac645fc00f826912964a742f0887f063e0bc447d88c3229a1c7c279879f125a205c276893920160cb432d83010d8509a66b18213205601ac8bf801f0e5e0bc415b86910cb609a421a846301da039427793270e0609148c489010d1218244798d21065a4aac329801d0bd1194e7ea87650ca6334c471851d0d991d969378a468d9b1b343b2932f0d3e13cc5d04765945a295452f8a3706ee0a041d98ee88d9b1b348a6932f0f4a1a7c3e38b9f21362bda366ca2d14aa297c51b837705023b9a329ca2309e62d82277c01f1ac601ac13480ed08c61cbc15b869100da45fc11d931511a2194c0bb86cd09de1c2c63a8c4f23da0e444428ccf22462202277c72f1ac60adc34882f10426007c035826908c603b4072863309de194c36681110476178421a865b2056016418f917f05aa11ec10388c50d36049c64184d9079a0e243b28a3f14222e2c5d487c3191128fe5dd8b05171e2de43e18d389423347438f8a1124d61b0a3b2cb4914462d6c57281b7027e1d9469c44ef8be60adc3978fb50d5a0e4426584ef06d5194e6b1806b04d24c54076832d11c6476c32947bf86d6147a329c6330bda039407684630e5e0adc348917f08f61a0c35a853f0ca509a639788890fba03cc3df82689473291c2768bc8946313b45f7488184422f9a392c4ed1821007e6b1801f0bea1c9417dcf750bea0bec67c4725803e0c662fa929d19f10a36118828d063113be03683451bea2dea1d8c8a709b9007e057801e811f1efc1d8401f803e0924397801f049e0adc34885f3011e03c44e986830cea13bc0e0887b097a403a277c08f26221cbc00f824f056e1a444e988a90be603c43418675240617b435a81c10a7e0602047c5f31ac6007c12782b70e5e084c035806d262a0904277846301ca03b4319808f068a08bc35688d5036222042df408f803e358c120821300d64c5427780ed20561cbc12782b70d2232ac00e808f082b33ec20a920089df1cbc3ee888901e609a634483ac803f02bc00f40a580da2294453810b09c1007e397801f204208ec81d401f9ac6007c17d801f1ac60bc416a80a4827306e451e40a5856e1cbc34880a502724624480860911e613ba09cc0f1086a484c4e9872f063e157c2f0931108f6086434d8a3925c22f3466581b920ee14bc6ad40a58e5e0adc34880f108c610d44e9831f0e4a1ea43cf881702724624480860911e635240e080a503ba356a09cc65b2426274c397831f0bc24c4423d82190d3628e497086c309ea35da00fcd6305e20b540358d65086a118c518826925160c7c2af924d02724b8400f41398a3a4a740118587034204e433f900b24f61b344d54a3185aa358c6b280ed01ca10d439782b71462462438189010c120c7c34888f3147e4934277c4f509de290251fc06d0a3a238c2ae812494630b546b182f1042635943199315056e03b40728463086a1cbc3488a31147e0d1446a81b0947f1cbc15b86910bda01ac18f820718ea28fc9268ce709964b844798d8c99cf0dac9c683bf285a12c46734a3f98ea14744718c4f0d9a10249c68d5a9463196c11d86330bc203b40728463086a01b402c831f024e06840d5847b0d061a6c46c85bf0712220404a932d1f6a14344718111146213d45258a3f14121c74361926b213528c60df87250f521e843cf87610f0e205c09f86c3144e28c48478a3a9a9b17d467cc729120218e43048c8e99eb353467a83f119f1353620583f31a99368604782369b230c3c1204d8d89d213bc5e04d7ba426369c122466582161992103c5ed0be6237c397847b0d22178c4a188d90d6a44d41034d7789d229a2282c71d0a0a0f526b3d31b20453596397863b0c7e1ebca2283ac9ac740dc1794d5b89d213d4528490d8cfe5072436c2270e521c0c8bd890110da13f44864d598db6093a6abc0ed01ca06c247fc8ff08f5351e397890099a74b04147465380d601b447081b10e5e4774348900b0e0a334c09c865302164bcc4714d2f91be3ffa696c8df186a1b2423d409181220f82215c71303e90936184862c8157070412780ab01c6218a055c0ef036202ac470413582a210aa052c24d09be06a4909813501490116022900e96a31c1c373442b834a10ac0a78b509a571ddc1aa4937986224da690c8f3272105160a291ac9a3b1c7c36190af2299340e7ce84b3271933ee1278181030600dc4704cdf834202544564cdd826e47a416384ca99b70d1c4568027036204241694cd38ba216b46698cd9912a06c2669c15527050936028824d02c203ba665cc01148d32f61e58d2098c331845584ad395a628142758ada90a713fc42945018412456a1d6cf271bba0eb42804cb58772) (ReplayFast.packedGroup 6 0x102c6c044398a7645ca171c4390f790b6617382e305b228a22dbc5b7126d224676883b31d85223e46d920e8f0339649df8d6e8ee71c9c349476585363832185c2e705c628f200dc01b00ee2a5c100919f0af2169c18587728d3319c496145d58cea114e94385e287db175430a88ba87932b0422b8abe877b121c9c6430ba41e4e1a161c28f24ad0a2e9c9845308a225e212fcb5d26ee223a12cc1c11c15094e1508e2e840b4e5c96140b38ca2189412f401b80ee4e2c03b857315ce357c00d80a700ee2a5c5738245049241ec941820125c24abc6cc80b320f21604806832d0ec903ce8be824081670ef41f683c918c22b4c9868fc31245006e03b857300ee2a5c5738245049241ec18f821f253a2b1c941820125c24abc01c80f3014e2244129801b040a302c34082d305162ef43c28159052a06dc161801d069e4034955830b0f3a02cc38c877b0f021a645874253814e076c5638e19146e2ef43c281b7069e1e743bd82c304a60964587c60317c10b0e58784eb16210a2e169828b05852b9e98a8a96956f1dfc4608936952f29dc04e83ac94ef29dc63d8eb694ef0ee4022c3bf1da1006e179804500362adc75243eda4d237f41f68d5c84df09bc54b896b04ea29da137c26f04da09ec573426f934609bc4be4b9f8bb6175c4544b8b82b21fda3aac755098d2dee4ad8a5708ba295258cc3470d0219da487c68f121d226e44d8db4958f2c645bd8ac71b092dee20283eb1af92c666bf8ecb07f23b4a563c3ed1d9d2aae5558efd074e3c02555c3b3077e3bd221bc44d086e2b1a54fc6f321652a763988690929b0d1c4a64439887243546c24a918efe2412540c5f7126d10e61f88a8087930ef455b8bbd079210e458c4a8187f235e2499c22d126529e604982469463356c5188a54947f08841834a378f0a2ef41748ab6945b28b49258a70945b139ca09430b88f64fb4185493984f624e2508d31319f900ce018803293f7387c1df8e12930709cc53c82df13e1252e4fd8a9f05be2aaa4a3c5d3258501160228a9c8df3204437c493984f226fa49bc7271a5907ae0f588cc91f307b447c493383da164a496c589256923e612d88f886e7251c1b98bef09ce29523f9c32706011d0e3f9874323792446488892d1cb60fdc6b4492d87de0fcc6b849119ada395c2048e6c921f1a3433b88f2920306640bd401984fa00623b4c8110ed123f6408891091f3204448747c3836e1f0a477c24f11dd23762948932890b14fc24248c7a31a23f245ac57911f10f9e39183e691072044463487b902222d20fec1fd18e1055e063815690db112482a4811a3f2001a247c507095e15e41f2801d0af6123a314c1db126d128638d862881f7128407d47c38c0634121e4c27907911abe00992f689fb004c91144a784fa4cf2231c2710d5d0f9e2e0932a86332aa44fc82e515210a362f98013000e236445b85be84d308ec80c4197a57e40e2068c0d1036104ce09983fd1e0504ce78283e71e1104760a9828c8157128c05540ad894e36ca055c4a918b101d69fc8074814f004c03b407580ea2ab2047c8111c7d01d64b982711501004e8bf8012808b3eb43e1401fa42a336a009c72f008a17d400f8681068e13f4009886d264e40ec31c860b0dc60cbc03a808f015a029c05581d519f102ae16981ff032e22b2047c319008901d690a93d700e90116057872f003e04cc04786330b1a118c2f68681068e484c9018883023a160c1348463255202fc0e0801f0d02004c90982d3023a07b40f88133011e18cc397834710f602ac6558e3d008909a61348ac90d2122fe1508e30823b023c00f868108c6484c441872f120204ca047c463026617b400f868100261cbc436863f01e24a143068fd105a6047404744638266007c34080130e5e21b41a3921524ee23742318633117e24b42c1813519ba355a496c01f10da004c099931d0d02485493b88dd0e5e24061a388d90d061a4245fc8bf003d23ee1888a4716920b9c55848dd803e1a04397801310da18fc9418cb305a504ce00f80130e5e21b431d9327207618e430488dd035204cc95481a101d201d490f9247065a4f5a46ec68105a631fc760804f25510c4618882e505c62802188ca2305d22a52183cbe709ea293a009c31111ba004c397801f068e038c05381d9015a22b407581b1060e042434087f70d212376009872f0c7240ec46e8159038235ea46ec72f002621b481d86390c12487c20ac24502b208da188c0130c750c1e183830d0485081e00a81f482b3091418282488027007c1a385ed0e5e056405381d9015a22b42f98685002618cc4c1831108f5056620a81d90bda211c103801f0e5e0b0481585f30bda17d41a388fb262215fc2c688dd1b223da435a8159195523ee39781d910da007c90f824119560c3c14488b70b190b0e464900c840f007c39782c3058217d40ec834711f64c442c68309049a005c10348fb8e5e21b400f83471b9e004c319824d0b19004e39785f303b2004c31f864f241d238e29f86b491bb16b41c8801d1f45230e82488dc90db026c00f420f8bea21b200fc01f041e21fe113831b856e04f215cc2b90636288c16b8a2c86370b7c1728b36851b093c146831a90d704240d847c3947a0b7451541fd986207f4636478186a609ac89e47778bda211a3b2c0bf046d083e00f820f19291c0e8bd8696841f)) (q (ReplayFast.packedGroup 6 0xd246658b0e81974d0c06580cf07391b961a480070bee17bc55b46a39aca1a8c1a4892d08d6406430c80cf047a08a444190f51ff203dc39888988d470d2400385f70bde1cac23591170c32033c0f388830d46213c37288ff0a7203da692cd251db121ee43d93690aee48ba6b2c47107712b460b38ad09ac70ccc9cf4d5d851232d26a4cde523a134fe0ff82c124b2226a69ec54104c1344e4ee89ed0a4e279a106c20d1a250a867198e5105423a1a69cd175040934de0bb91729a5b29844ae827d148134ae13e8bae9a3f174c1204d058e6230d267ec1c9261d33ee132846b03364c8a673d11727da11aa2dbc24f0b6e0862428c1d703ce09744284cdf84320bbc8e14cdd969209f45b742dd82460b722e5c92d23ae168c2e592df0865334e0548ccf8162009a665d1d7121e08122dbc1db186217bc2fb85b7152133160ef8fa123852bce571832115e532fe588827317f130b695b8c2c81a31c4c16380d090f740649b4887b266e098265ad1e10fd1247e2a4891e996707e417781f482f7068c0cd817a9963076c618459184320bbc2c84ca5892a3ae245ec8bd04c50f969278e1885a7195409288ad02020b4a142c28514610bd617a91e107c90ee61dc8ca5077e0f2c69e4ca587723cec1e08d50994713d451dd2cb06420c9c51d4c95886624d6064893487234a9c235407980f20e42343c3950d0d32263148904977b401c5de4ba98c06420a367cc4f09b9094e1298e4c87730f1c1dc83c51a7d195600691ae86cf1b3c32a8366906302544534657a23e3c8c32b91468f872d2459b8ae514461f0c5b747e9915a0b4a1e1cd371e220f0c79047e18fc21fa2417c831105e0c9c1908ba898e31bf46384c839432289c1918a1a906320c45a447e98fd23d1424b8f6498ff01cc5b84c7b82a21452638c7050e1a23fa45fc8bf1c9d318637d856c98b31a3451b425384a639ea45fc8bf1d05313e382870d0e2223fa607ccb518e904260848292981b138c278895e98170fcc2058f568bb317647e84c01802611a6234863a8a371aac28d4605957e50d455c44698c0a11a24ebc97116ba116455f454d8a9a08c44eb46ed81161bb24ebc54d13ad2f36009800706350fa61f488f6832f004c0cb49ef8cfa27ba5dec4230361176e558832715b50c3e38f8d2a81130c3c2ed4085810a02225ddc52f0a092e7629f837c96bb113c225897695cf06a466f46ad8b7e1ab2568c12102ba067c0134abb951e2a8c1928ab4947328e427a8c00954302c405488c293e327c44a742318462164a4f8c9f704e227c216ec12111990b6616c82dc826704cc77f8ef71df12a6e9cd904c92f316944bc4a818b4e25e439c42dd85ba33124ffcea70796346a2edc5db0d6927d6314842a85a34da416845b9803e0a4a26bc4d708650e6e009846885a3489c1cd91e90b720b424f7c67f0741275e8608592930727fc27a84ed15a1234e38988b885c306dc98242dd91a627d216cc2d905c2286c16e8a1685c30ba41708b3292f312e41bf405b80b61cea4a5c4f51561240600f829491234bc45dc483196820c8c5b8436186420c9c5ce40ad8d1e178c1b040ab815602b2417cb8f064a2f5214fcf69053d1ef6418882f1b3e3d0c2028d9a8f0326e42248bac820b04143c089ed089230323c0c44508ba275a2dacba12276305221bcbaf17d60c9c5a743618d6a22a2157ca910b6a24da151c5ef15010a7e14f82a2846b48143c041fd83422402070c17102ca06c200dc01b24ee013403b80e9006a038438a823518620d1c38883490686012400988911b32039c0fe8437197e3294550894b13060e2c54d8aaf055e13848dc8ca281cf4664070c891003601dc07387bd24ee012407089790e6619641b043c98792112c98c4979803601dc074938b0026428c01a8dfb061a21aa448c01b00ee03a49c587bd003649dc026807701d2004c01a9185241e08d421f889090d72aec04e47bd803601dc0749277009a0eb23b8c6ff10c105560aa851a8df31a5433f93a5283a210232cc16d02c206c2223c347003e449a082c9ef185a111c607409da61a2b9c509826b1491007e082886a803702741a1801f003601dc98e921f1b9e03b44bc8556870b03fc09240a783aa0b1c375409d803e00dc3de801b014e1be404e931500ee487c6e780ed024a1dc425f815f232e155a186c8bd27d9007e04e90f9013a01dc00f921f007237ec98a919f0af248d49f68370803f027400f83850af6169c34a801b22a601246e7921f263a01dc01c8dfb262a0c34179401f813a248c00d809d262a01dc8a9877101da011c0248dcf243e4c7401c8dfb23320bcc27f8681061a007c335865902ca1312587c2f30e621a043484ae784f2347a4fac9f505ae27da04ec7bd013a147a560c15115812b4e5cf88f2958314fc4d548d385ce50fa465c8cb11a60fe42058dda945b28b4817499d9342254c275899c91d32dbc51284eb16d11ef690f88e886170c2c3de4a378cee1a624bcc15f279123a64fd88e91247345c34a48e993f6467c2d385791b9e4c5401c920f11d2248c1b882f2924727ec00d919f22a601242bd8dcf263a00e46fd9315061a01da46dc6811c0122ee8fb858927b10c3607680e5068e1a0400f8d57244a0a5418682468f7b28741748b44821304240828cb1052106363de8d79031a3aea3dec7bd080e10246c247bd9db6) (ReplayFast.packedGroup 6 0x2d322ccc5990b2e3a2256ecd27076a3b1a55bd29701dd2ace11c921295330f2c6854a9187660f2c6a2800919e51f662e487d8937f172454881b5137d202e56c8abf0bce2b6a087c1a9021e24d2135c80b04d5224629f818286c30d844484a918b921f645234a1f9a8234ec1fc8cf091db2d7c50f43d783c6445a166c3d70a5e0b323ecc1bd11d906960d287d887c70f8c28a4a8f9f6a0df2537ca6f1b852a365da89cd04e22c424b4c969132d29be14d8e2e80e701cc63f4a198a9e154c2aa8c06866b17d419a49ed90624b8219ac3350db6037a4f4c62903f1267e46f941c933b28f452b899984fa256a4cac69f0d3a2e5a166c3d70a422f42039c2cd00e614845b645db8bb62a524c7d077249a2ad24bdc2371b42022c66c43df87be279c4c789cc87bf25ec1ef498f8a5227b24bec47b0b7e1aaa4b5c12109f5202e405943084d725ac4ca826b12f925a64b48b4492f714bc29089e892d309c45704949951a2a641918a8e840b1b64102466d8cda1b243698c88923f3d2c6a783b71eb914660a88518849b1bec12646878c2a1a1a1b3c5cf06cd09660578258877b04c41de45878b0e351a45ac8111169210e0ec8842922b001c009894891d3001c0098914910b01b444246bd8e661af2433c1d510cd0936383824c8dc71c9c37148e5864e347227cc4f1129d06be27c81af11c920c60d081a9106106be22e81ae8923048c0908026829705fc0a5815109210b3e57382ce911f4b64956478183c6489a36fc275136113ee0ed8c3109f51b462908a6e8ca32d5c5a28323167d150e37e8c4e89031bf4575411d85260474148446f96aa265c13e8b44865f007c14742c380720024688414d8f022eda079c5a50706247a04ac14d0129037e02282c301be03cc39885a524fa475c8cf87b71632002c17981f9043103ce06f804501e608ec16190190b4a4b7c67d40df808a0b0c06f832f008a11c42d2919f2206223a197c7c505de16948eb919f15661eda06fc54301e60b0c06f823b047e01142d292df04ca068c0cd817c81bf03cc11d90191ee611bc02282c327560c7c2a185a50bc20b5428e927d26ba475c49687b7105e173c3a3800f065a1fec14a8a391462495c92680df16e10b0e00380450b4a17bc68280450b4a1edc00780f30a860cbc2389103090238643e28a7b05de0b0a240d10308e201142d280070bde237c1bf80f30da21b7c19787270476150c80c86510b2620bc80c8481098a3da492b8a39133a09f447440df92d209f40dd8ba501bd25a64cf899325f22662467c9d1177209f45fe48cd9f0e347c93e40f3808a3e1c02285a501e6169400385ef1a5d223e76883cb1a4521ae6e1802f1add20be2368f731c31207e4bd942715b91b5e83a80448d47079446641a7834e344a2dcc8cd03f1150e25d80448a571b5c8eb4045808a147a212ca3d09ea2ed21cfc16902be13fa1a2c00f24790c2611588a4855f0b14184847a854324d421841a5868a0a3a022c045055e1734961920e81cf08ac69e4051809a1092022c051008a013415782a10b46039c8eb91b70a55039e150805101ce011415780e90b4601b402691d7277a332c9618205236e0e840d285d309062212150c05101ce084c02293ed055e0a8402691d721520e7a150c051009a039c15791d7277a0e7c1d08461083e465c1508543098e23449a38d568a8703b407293bd01d201b44688d67103e22ba150c05101ce0bbc07682af125a03948cb85b905e201348eb839f083e11841d093bd01d210d403685e10c5e1bac07f81a1114e13540378885045e13042a186a3105e391c1df82a0905f328c41746a38f8613d45108a2714323ef450d40458d46014415780e704260bc41778045000e303c6654045809a01c401b800f0ea21a4439891d7125a0e7c14991171b6e440c53d80448d4701443a882af08e21cc469c8690855f21ac15785f70d460eb455b877f241e119c6ac88ce8d471c5438686a290fb3f24120486b855e17bc2fb805101ce21ac109898f10fa132a435c2af00a2039c109886b075a132c0748969152121ae3938751269e1a4435186d918ea303c1df8467083e30e451f42af800e17bc2fb886b0e2a0abc003888f08d521ae43580070bde17dc2388c0f055f0abc1d64045808a3ada55bc727258a483a4c7c7271522413436f824e90fb072439392452516263a435c0070bde17dc151819d131d1a8e2f785f71ffe356415745b7872a28c227ec2130035082e02692d680a34c2402883b8838f09cc57140518d4613f41a18ff1038e082c11f921324063ebc43e805089fb1a8c2db823f13a6480c55b84fd039233f48eb8d390b222c3a27ecab70b6e1a8c584823b047e13f44354b0984320bbc11f92032426274c11d84fd23ae03040fc4ab7867216de35180af0b6d263e39392e518691c5e65f8bb48b6f1a8c38b85b7039211840778051a3ae014490d45b78b6e263c43547178b6e09042e986a32406274c12785f70e4e237c55b81c919fa03bc05f82370d521c5c90d4ab78d46274c43585f70ba62ada2dbc5b70d46263c90189d323ae07042c8498f8b621a8a27ec0c3203213f244cc6e5238521ee97084ed13111a8e1dc921b11321a8c1998cdf10f5226689986a290f71f1498446a38d4635947fb930922ea3f9c27991d4909f2c244c746e5a03221ea351c3b91aca1a8c7fb86e5000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c02289eb14770dac65f49eb8e6225e42b649d58e621a5c46d8afe928f18341cd4907802627522fbc9070ba617dc2fc852b0d2917de2fb89070ba6075c697492589fa445a486c52b0bf1241e4cf8946919b3e1c02243c7878e0f14693444988921c8c38f8bfc88932edc38d8bb8834f06bc082852d0a4e069c6048449185122ce0748052912b107c8ff487d81d2219e01c90c4904f209c0e580de8e8f49b43a384330e0a426240ec39527491ec646688fe8f0728ec641477392f2483c9904053a5ae011c024885c809f076c618804f00a621721d2c63f0c1a0e92388cb1504e22ee2368c37d10f9138645384e085ef0bdc29786d08dd3128c65246e782ea1ba2352d1cb239e36b2324c649232d195e8cc91a68c9320048ed461fa3a608da2efc26b002650f22e4cb6f002626822dac0311a19153696b85218096274a26bcbeb17ca2e545bf911517c5126e0dd880e8917303c5a9439387262b6c2948abe872714841c9443b829e195c18a40fb827603ea201d221126d0dce44a86ec858b1bf416281a486bb24e44f5433da1d22072108c069036e1c8c2e0821118e90be675991ff26110ac639a8f95033a004c00385f30bda34144bc8013000e17cc2f688df111211ec14cc60b0c1a0eb48ff83b8848f31c426c421ba2220bca099c13711310476074820a821f077c3d88898818f05740b384fe811b23fc6034025921a031c057808d004a0d744cf80f30672093c82e941d0dfa1c3486c8f310a3a15240b1817509160dcc21d849b0cde19f42e4854d021e32bc0998a2d079a1c8c7358cfb0f4a1fc43cd93ad0b69043e82e80c7015e043c5e6846c821f507437e870d067202344cf90d90cde031c0b1824f0cfa1c143248925023a00940588f31091603cc0ba8711021e217426b841f1555083e13e90610fd5031e4cf8d5e811b267c19c80210ee500964cf83390e4e009419c835d283e19a433785df0b021a9408e90170e4e267c373851d05b2031c994905d0572083c51787211e62153c079808d048e41b430f8435043622cc171834d08060a640dc8b3d15be2ccc1ea833d05f2180c1588fe488072d5c3108eed1b160fcc775421ba78225d420182730436415a30fc61f1b2e4f044ba821b943a0c8451a408d8a3a160408e8a2f05720b641278097015e02c4054816302de05d461c8d0b0f0629dc61c8a2f05720b6404693f110ce086c02c8e63181a241a3c1c5810f0611b49f8848b021e219c10b4d0ba78225d4201902912b5177e3378339049e342a063c6690cde220c0638339049e23043938f3127ba177c685c1852839177e35285de9a131374127842f03f933f621a843f2152440a4cfc5f501e601142f785f70672093c4cf40f381e6357c8c2833927dd036e06d8043137d33ee2e4835687f70fec53d40f381e641d2010c6fd004133d63dc84f30ed533ce190912081e73e1c07941f3938e11645f340d181a207ca678c06512e13366354923a99972ebc5ca8321169d2fb62a9855117d9274e10b801a817f274c05f480583f6006c28041d1a36220140e840919fb602440be44d78352135a65fc0bf196332c410c4c97a406234400d4c418b1a325a332c4d91882199423d4cbda736171a651cd4b143e0ed41e08f2507f23652332c5090cc91d162b5856d0e6a11aa233c39b0e8a11aa1cdc39b08cd32261e7886c98ff1a048844c7584f20ba41ab4849808a2122011c011004604921b5d31500890c6695e85c706d50c2e185831888072bb416f8a0a827304e42018bb4827306fc09c4c4f81d209125a8c013087d25d616f82e516691b1e38f86c6880f3cf479683f51e710e36203838c929f1bfc5a844f98026253c4bb8c4f12ea001c39785870c72182447a84f912e5253e0098c4f12ea001c39a86390c16182447a897309e6253a627c0130e5e18e4304858722f6001c272869111e625ca61cd3af14f524a629b847f125215b43829254985b032c7b74ab78426445a54cc5f50089137e1ca84de8183030469349919ede10cc0d1819b03524c5c4c848d38346043a466c6870d550d9e2648367098d03ae11793952785038e54c91e6818304ec6e640bf956e16ec05f8ab70182093c0718013008a14ac12085d3119a17e2071c0e301d6057407f88d30431030605f8ab702e60bbc11d92032426086461680c0956f07040578ab7015e092469b80be837306e451181b7169121261998248859311ec164884881eb0724062846101e916ee00987af008914ae2d28044817f14ac05f8013008a16ec466c5ef0b4a093c69745bb8026233402241b9837206fc50d452b817e08ec10c823f2406484c61682ef0183004c060929303f216ec2954c2da41e417a4ddc9bb1a312b7656e83b3197902fe05780be8efb2d2c9268b6e817f480c0e091fd0b6202fc3be85810b2115fe6168bd4811315fc044847a972f2e5c60c4b6596c62d942f38b4e981f415c5a2477d84b241f2197c305065d125624a84a51eb5187e30f877c9817502c34a484d8b4e1a3c5cf884c980f1acc1d04ba587820efc68a4a1f99ea287a0e3cb47038e2d8a5cbcf1d17852dc69588e8896db075402b802689c3150c2704b579dde2d5c6c4459b8b363f8a5afd38b087d143e287809096af302c1fc8f32969b34241e58e5c9613011412248b39166364a55bc013156e03c2106c20d1cfd2bae5748b7304e6) (ReplayFast.packedGroup 6 0x2e1206bd221033a07b404080d703c6441c8878267045206a410a82cb068a18b206bc0d7063e2674040873d02020094467814d139e26e44d489b3036e04ac95d414d804a233c080873d01ae0c7c4ce8081049606d40a6827d16ee2e34140818103b60aec3c7878b0f8e1e5479b912103fb087c3a1901910da2eb20c0c21703d905360408bb7170a2e6c8ca812b85021e843ce878d0f260aec8858f3682030cb406bc12b0e2e26740da81ed010200944678419020209f406b870d0e0e186497d8b9b029a2e148c8875903022fc20a6c1e3241a2a843b8803703f9035e4ce810105ca0094467812b036a46543d0876104fa106438b80811022218406b8dbb023219143ec84f517f1035e040886100b2044401b82dd027e43cc093812901ad040620c8717133a07b4040814d006e1e0421d831301fa040419e8ee1276e2e341408b768f0307b4040870d0e0e4bec5c6877116ee447c3ac477183c6441c11588c2829b10640958717133a02044088dbb023219143b886ff0c2e1864309814d12823bcc15388f31e3d1dc6040881110c21f645da92d9087611c4779443b83da020463f93c088330094467844903da020440883270a922edc11490bb067a055c97d9019220e10ec0bd8fb10e0a1a6c3838bad0e7a2ddc05882630c020ec40ed8419176104ae4dc812b064e00944e8412b933a04ac38b805913720b940db89cf0e4602041a987a10ec204fc08881190c8a1dc427a89cc8ee320443ec87711f6d04ae0f68081025204ac4d4878113911f660e285451dae436c66781828eff08540f6473d945e4f044ba89988e2f08740f640e7803a039a322c64517d11a8e19090111735191669589c689bf116c22089c486271a8c463408f811e46cc43441efa0320e6a0f6c31309be020440881ed12e22b0c322860f26421b7421a85e10be617b448e869b278e2aa40dd871707362afc80c9117047608ac11e8229154a0c8c7de88eb157a2ae444886ab03de124238bc19d0c8a020430786dd0e5e45d438a85e323b91a96564871483db07b4322d3c70c891756180865b0e2907b60ce80810dba40dc408860f0e5e07fc2ea82f303da23642f187148bab1b742f68811108d0c4e189935509be0cdc32244df8102006c2d8431b8cd219bc26f82f28627020430986171022323a0a0c61d11d20bc418d40d7a76e2e12040d3c701ad01f603e808081af035c51e85d50026050427a8a8c84af18348c441418626035e2ea80130282035c1388257139a45d44ad84f3138d095e009895b033a004c30e88e91a9a274415b872f09d613c44e489c71f3a19ac33988b711e2095c23d45d58baa2c5435245d58d4a035c2ea827314ae2d545fe914d0f4a1f1c39e8bf10efe1c5c27a8a568eff1cc49c593e7209a10d45f0909b07124e9497081070b8e12c497a94088e7b175406b827309da295a388c4f1175d1756189871709ea28f2189ca3d22ea065e2798bae832b06742ea40d795fa050406b86a5141613d438b8731141613cc8268545161905060cb8d9881af04b415b814101ae0b5409e41418026261421a84432642183458540d7802626140dd812d06760d2c1898a8d26a235345058b0b0e2201942aa80bb0e3e026c57689690252465419387a10f4a035c3b0819509e6025c09f8141161a044443c43138e7a09c4189473d802613d44ad4715802617cc2f6872f000e30d2385c0c5255113ee0ce81d5123507fe0fd801b03fd0fbe0ce816723a2352412d80ff09f50e361c68f5307de3d7a056c19d0159195e0ef848316d906ae0d5906a8693371c6da86211b890cf6114831503460cf2021c2750172010a1a1c94708e106b630689470ace19cc2bd84d1243506ae1b4807f0e7906760d6819d06860d2463691db03561c548c48fe70cae219c43d46579962195a2e2c1db043106b632b91db1862076c98a8218833b06748ed91a9233d06768ed81ad033a46a42e2443d8346054421e45958d961b543144021849e3ffc3bf867d120a0082247c0af15fe26aa1f5c06700d2256a154c48f095e0e1c006800f117503ee1da8cf6805b00b473783f51cfd00b673783f11cba39bc1f58e771cde0fe46b9802d1a2a322c459402d9cde0fe46b981751cde37141fc8d730e16165485184af1cfa46ec743802d01f60aa40bc8e50871f50341c7470b87f23e6c6b940c781d2031c89446498c92296a063c649018d0ff60db8c74871b0ff41c6466d83aa19b22acc6490ab11a9e39586a6858b1c3416245f785de006a064c0c92699157e4df855f0fb1146619c8518849b1c2c126452b8be614aa2c8c0130bed0d1e2c8821c814f0d1c05342cfa0920b3a3efc24f1ab91af601d8ad08ca70d2442842d3849e32d2011c02305a5172e9de85ca8ca3337c10e463f83ae1af22dbc1d70ca50bd67c982f489bf075c49942578e0a04f4009855f05e21f6438586fb0cee001c348864b0b46164c2f0865b0d36095c1cd8435177616dc26f454986c2194226fc7050df61a44009864b000e1c2c33b85a30b261c1409e86fb0d22004c2af82f10fb2196c00386b70e161c1c34d85770b024f1431f9189086a17842828bbb0a3a356c1cd915109be091c80e842f23b10cc6354854906621f7a599c0af15bd1b8633886e0817f0b5494080be8d4f1a9c96d4b15815e0ce456f4aff91a2480a56fc013049217dc12049eb8392)) (q (ReplayFast.packedGroup 6 0x29450681b700262c8483187a50fe21cf458f8b0d127e094459185198a322c7239ec0a5141a06dc0098b2120c61e8c4068b0d089a1cf49818601162e118495e90851d551cf60098b210bce2c54591472589ea283238bc4f5163d1c4e2768b1a814b15cc052443d870a00dc01d80ee814b04b45808a41014a13d45e140a5a71629042768bc10cfe118439881c9018602bc97a92a9113e006c42a806d014a08ac4f643af94f6459471583af24ad06760ce843c8e23067445946ed833a1ec2375c19d24a50e160ce838486e706741b94403833a100a029c19d00a50e7e0ce839e8d8f067437646bd833a2312046c19d011903460ce80d0848f067412346b3833a301a357c19d13210b260ce82c8865f06741974089833a0222352c19d10991a8e0ce8ad2855f0674157442b833a10aa350c19d12f91a260ce897a8d07067435e467b833a2ef21a3c19d068d0a8e0ce82a28cef067462c4667833a217232cc19d13e919260ce89da8c8b0674480462f833a32a200fc19d003d03860ce80e08c5b06745cf4617833a235a309c19d0cb117960ce8a3688a7067422945e3833a243a052c19d014917560ce8d568b93067456445ab833a23fa2d0c19d126d15760ce88528aaf06742f24549833a1a2227fc19d1151134e0ce84d289cb0674389449f833a1baa0cfc19d033d126e0ce86b288fb0674350447b833a1a0a237c19d0ced111e0ce8666887706743164419833a178a1b0c19d0b550d4e0ce855c821706740854341833a155a18ec19d09fd0b5e0ce849e8597067445740ff833a03fa15dc19d08f506c60ce81b085570aac2798724855729942728a5e850f0f2c91b4215a26a11fc61e41fd960a13d450441ed836a429a0a6c8c120bd050697185c882571c1423e4101920e10fa06bc64900350206080814103da0204095814d01ae26e406183412551035e0808141029a2d1406b8b770102085413f8b8d05020aac2a486dd176e28f416a812b177207f494a82bb1762076c88b826704c62eb40d4821f1e6e1e643e3901307124b820fec10102822d1406b8b770102085413f8b8d05020aac5dc869f0a921b745db824b0f1e1e2c3e38795114607f4143421582820534155808105962434a0d85cf04290b2e0ce8101028228f406b8b7703da2d1409582ab17720204165872f26de2e3433d828109ea2ed48ba8baf1592198471b412b828204041558bb901021c1c97d8b8d0d3e183c09582d50892184c30b86ff0bf6204406b8b77147a2d142a487fd176223d45d784f10cc204645da879725ea2eca155c141010207b49ab810120ba2ed4095844701e6011419c93290e222672073c00d01cd09fe19681538452090a080c19d028207b4040881101ae053416a810102a609fc06181c1255241ec0578447217601ac03688d104260dac82e91750a920e1449d8d5727da4bf4224853b114e17ec1a981b71456287452c8a3514a226543fe427f82a6053416a8101028202044ce846f036e4534467905d202209fc19086a304fa26ca13fd2bb0f522fe20a9c14d05aa04040f681410102004c9ab82cb0a921ea40a981b7101e10ec5fd415392b6126c52c414d83da020416b812a820306743ce8793028207b40408811020205340a980130c1e1cbc36e82b726ae0b2c4ad847b0bc229642a481bb0831054e0a081ed010204ac4ce80c3255202bc2238a1d21760dac122905d06c228d410f8a5905023cda0a6c19d02021e7c40b87a10f1a1e1c0a081ed01022044094831d0baa1c7c13f86a50256053406181c1255202bc0a9844726e201ac036862f0a9224ec28e853b153a26542d0414d828219142378327023219840a682aa8d4b067413f8101063a02049b786a50db909fe0ce85d502020c743cf8817028207b4040881122ea09fc307872f26de1b7415b82cb08f617842a4839b0d361b1c80c91170a3a08ac11d823d03ca1a4e248818284ff45d40f680810256111c27a8bf904fa27320a6c08104fe0a040a6832d06791756080831d087613d45fd444781864aa455b86ae887745d42798bea863b1e743c981410102417419c9011133e1c9c7989329063a2e645a98cf317e90c7618e84f117c90c763ce879309e2332c5ca9121169d040606b8a2b02022e1c82e8339133e2e0c99484f116fd04060ce86b701ae05040f68081102206dc18e89a90202183c39786dd056e0b2c23d85e10a92106634d85d4863b1e743c9814103da020400980c3255202bc09590bb06d6084c2a48b7509ea09149f6885b1706087c38392e721022e02184c0130c32363c10b4153902208a484492090e0e076c0f282bb04fe0c7446a81531172480a15fc7a10f3a1e343c992ff057d05360a689b285af067440882b70dba1cbc30786930bc623640f382168597067436e85f310220adc307872f08f608a448181e71ef108560ce852b01be4b7c454414d84fa2e6a06bc1ed01020bbc0f186810fce42ac0a680d6828307b48b181ed05e2050406b414d8186204488381e3088e08ac9f688a518a504c650e82d7145504ae0ce808101ae030c0f6881102564aa483d86af00da23446ab8619062604c4518412ba2ea02040f680d70256103c06192a920f643e42308855029a2aac0c0c9752781053651e8a2b143a0b5c555412b83da070404080c31022441c0f1812f06121dfa06bd40501ae11ba080cb7704fa) (ReplayFast.packedGroup 6 0x169c62d84790f9a1f5c8cf8c2f027613da063c5330e49021608f8c4d05fe00f49bd82ff007a0e0464683cb191a0ecc63e82ff018e12bc2c78085192647241e88c45187e0dec62443d185fe21f42c740c7818e0ede1e58c8c818f031c262858f0e2230ca063cc8d0b1e031c1db83cb1926190c17f80851892126423b87cb102a08943318c44876f0bfc25a858f05fe031c0428c931886339467183b7198247241129331199a3384249837a85ff0bfc63b437b87ea1cb217fc3bf19190aa61e58cba84db0f0462341e187a21eac920411f8b1e324c29a811f0062102c24e86af192614d4252811f00621674205837b0f5a1f941368c87192614d4252811f0b3a102c1e981e10102326a0f0c5510a9e141c5f2854517e9047e08f8c7703c20aa464082ff2392150a17fc4a50a6a021464985530a9e1aec206826d0fca200c41a8c6b06fa1cf435382fe85530aa425790f919aa0f2c61f41e1823e320463b85350aa6153c8e4874303c21d649d28bef081a14fc2a1c75f1985078687c81e119c6150c621475f876633a23acc53b038a31848f647438aaa15442a9854f0e862fb460f8c0508be30842f380f318451d0e8e493a48e7f15542a98be317b2107c9d2473d97d611fc5f942ff89522f9a08fc4a5192614d41fc82ff023d12a62a885530a9e2fbc23f8bf485ff155417f87b50e7e11dc2548c85095e14ce87c8c8d079630ca254c3f90aaa0bfc3da87e50a66321a252cc930926129439e84a927024cc465b473d992612a439e822518ed1cf62568c628d5f020464f45ad8aa6153c5f74543876e3302252c4a51925035603f85550aa20fdc3f180d48a6b021464843d9877e33b2136c40d0a6509a62aa85510aa62f6c5ee847f17b1047e0408c9881ab15442a783f70a6902160428c6f04da163c08f85d123923e3c00685ad2786004483a83d90b4a467c2a986af0a86035422f8537236e1ce44558269131103562a9854f13c6035461d83b3188d1abe2e880131a5e46da1ecc58f0b4a467c61791c918aa0edc62f411f810a3134640826d192631bc04083f7097641d4249811f190a12bc643411f88ee1f543e7875f0f660f64631811f18e608ec63543d387e60f4c3d58c6884db09b434a45438a864542136cc6f010a09b4357872589c23142357cc77010219e620483bf19d109b613687410a1b0efc33c426d810a09b4628808509c30efc62f44878b561bb428686ab0a121382136cc6f090e14ac02285ed0c6a004c0408a9905aa178463b83f30d5e09b438bc3bf19a91abe2a885530a9e1abc38b8f9d183d1c5e00980071a091abe29d851d0dea062c2a7853f18360bec81b8bc289c316f43574487992612a463b426d8ba2001c2aa85530a9e14ac02286330c6a09b42d58b6708be2d62136c5510a9e4794286935116d502166378085047a154c057858f1f0e011411f847108d63fdc80c89890e624db2042cc6f047a163c38b839b203218d431980130aa6153c11f85f30bda09b404289e3164a09c481b8bc8810b004c00385ab0dda1aac2de8085016213842438511192909b600985510a9e279c594827104da2f3c2d98ad48e2f163c2aa85510aa6117c38b85c718091c5e2c7863525e907360e68ab104da2c121f8c39b23ca15942a443d187e20f42357d1570d5d065e2a78bb50aa62ec42a88bb3147a1cc44948196841307ec00d820885230a3c67f8290816711d405943e38a2a108c1f147139806434460b46b1a72e02b2354d1c5048917c639a86388bd737641d98de08a0702049844473833e0e721c7ca110f72039e12580e6869f172461a414f829e029409693c723aa35340a780a5278e47543978b01141a2c8c3928b1f15c64534193879f09da205c0e28b1b0b8e4d0497a865b0a3a14f458e414f941a053c1a78b0105ca2b8a1a7c733029e0b547e3414f871e053c580834f014a15c4209903708d50d3e58b8b0d029e2c0450681cb21d62c8482e8b230e26179c0a78b010e7214744508b1d0d3a11cc3cd834e88e71c6c41686c10cb6171a1a7c67f014a261c2278a0d00ca053c58081b50ec61d5c0f6818f0322140c09f847302220ccc684414f814a261c50681b5029e0d3c3d2879f0eae205c1c7873100ca17c47be8b17161a071482e92f521d617ac59145f1814a261c2278b0c8bd72c7446e8b20871f1c5c506414f814a261c18f85eb0f4a1fc45718af3064e2c8c0a7899f0e4e417480b86a9004a1ac44328fcd19b22c7c327810d0dc613fc28e838f0c163fb451645eb814a261c50681b506ae3f0438f8b1f20ba2c8a28cc0450491145e86f81fe89af17c42f585a0887b0b54a0240a581ce0292108c2790421039e06180e700364aa2184c027090e145a130c2e5169d039e05280c3025a039c0e085b1015e2bfc03684fd03622c5434a8013272e467496192fd114e032c28f425190420202073c0a50186445c806839b014a030c13080af0b6207040968aff06120b5407393ed00da2c540d888a7087a26ac88b870d04a208a42c8853b0c8243e415684d7169d0c2606193ed06120982128c06b00da336a052cae3014a004c1288b1f0e862c8450681b705ca4aec586879f102e1cc482e8b2311ba4bd458e42518e8602941a580130e7a28340db8b2115c60b9495d87a50fe22c3449f82510a3229723a1c31f16651cf639e80a5162a2b8c1938b228e7b))) (q (q (ReplayFast.packedGroup 6 0x5cc37340d583e6112c22789dc810b02147c382992641031e397868d08de168c00980070cd222dc2d040859f0e1c5400980c70c6613fc36485c90b461cbc346846f08f6001c2c9808501aa132c08f82f3015202c423386830fd222b41cc8427004e199c918411f81aa07fc38a80c70b461cbc346846f047e11ec00980070b2602147fb839b0d0e260a06ac08500361c5400980c70b461cbc346846f08f6001c2c980c98b7a486a063c013000e1dda042c6330e2a11ec009800701363e1c11e85ed11b20adc42380850426082c2df40858432226490d4079810a01e41db8c46810b0efc0424079810a143403c811d010a03241df8cc6810b032403c8085018e461465640c780f2031c3a080d5023a30da06ac0c7055103261d383d3018f02142d38f9b00f301e41d3811e80f3035409e8079023e0efc13683f1198d01e6063811f030a102c064813d00f2117c230819280f3062c03c811f06ea15545ec82690985064e063811f030a102c064818b01aa04f42a8846b0842107c0cb819903262f94398867f077a111a0cbc0c7023e061420580c900f20bfc5f641938e72065c040937d0aa2064c377911d042a294c5c089cb05be1d4a0c2c3d90192021409e80d50ba20614823418b80f2078408f40d580f2047c0c580d503c312ac2518c6681ab031c06a818b8192062c29c85370a3a01e408f80c7040a0fcc04083bf03c212ac63241e1818e047c1f98081019204f401880850cb61bdc37a855503c22f645f584a108be2fa2102c717023d062e063811f0752032409e811f26fa1bdc2aa85510316064c377808117ba117c2308bf713960efc1e08f988193138403c937d0aa2062c0c986ef0a9e03240c191d9063e081423b8bf501020544375817d14aa27340e1819706aa1e943ab81ec840b153c09e8079019202140c186db09c2081430e89150c1a11ec31a811f06ea17b446c832d23ba19f415d86b5098612a428883d0840b4ef42388c971355032604280c90db2178428e84e1023e196c9be86f70dea1544377854f040a152c61584b10d8220ac406824718520efc31342478a9e15442a98c1f128a02142d1813d08f617b446c8395048d081604280c9027a14fc0d0c2050db21722064c4e10a9e068429f8881027a047c06480c6834304f408f80c70aa2153c5fa80c987e6102c66b841f074e332203cc13d01920e6c0d080c900f20f6c1e88085018e047c1f9840b19ae1b6441b837708f205dc12785a32356146c1ca874687b703242a7888103430ddc0648079010a154c2a784bd096e0f4428985150e0a068489a8bee86ef032403c80850aa2153c1bb84bd07a22fd21bbc5510a9e032460a811f06ee2fd2064c079027a047c0428551019212f425b873907a2102422f8197010212045298bed17ee3e841ed82df170112063788512881301e404280c9097a0f442aa8553081208545ed440980f2021406484bd07a215542a88bdc87a3047c06383f308123342064c079023e031c06483a987e61c5a064c0c90a7601e437892e6819315441e8407980f20ea48b94079875201e423b85550a9e2f7c09e841f08420ea403c84770b5a047c1ba80850a9e120480e80c9122619fc8ac80372435120609e841f075201e423b93a50b590f6e9be86f703160efc266421592521bf410a419989b2120426d4079875204f404285a30ba2061403c84b707b6004c003848d0d9e091c0cc841f0ada0e6a246c11f018e154c2a790470cf22fba1edc0850ba21a6203cc085027a17440c285a300f21934246901d07b6144412785ab116e267c96f4079810a04f42e88079030b168c36986350bf101e608f813d010a0ea403c8421030a11e42e885a3093a1b6c364824f0b55127609e80850ba2168c24e40798ba2168c03c849d8b9217e20c2c5d1027a02142d1845f08c24b0c003872b0d92061415d43a9827a021425e93d5093a107c252845f07520f6436c85d125850ea6063811f081604f439f849719820ea467144a5810a12f408f8479027a127420f808527aa4e9224ec085097a4f5425293a50939129625284e1873604f2252c13d0a1e47942b38565033e15221ecc3d9023d127608f85550aa62ffc1bb8bda88f3154c2a78bef06ee304223bc11f018e102c2048cea87b712dc326894287530ea408f413d8a1a047a06acc8701aa320208fcc77010a169c1bf84b9077620043388477027a0b5423c84a5018e021432d86f50aa2062c2a9854f183e2fbc6138b6722f22e8c81b832514ca2f2408f932e827b02142d3837f0f6e004425c83bb200a04f433f88df1f7215442a9854f183e28641ed851288ef31dc23b8c77010a169c1bf86710972467c1dd88010d1e19dc23c849d094b47649c6449d8aa6153c5f78c27184a179c67683cb189111e604285a706fe12e48b94477810a169c1bf86710f6e004425c83bb200a11dc8b9858108f220f41ed87fb143111e6042865b0dea15442a9854f18562fd46148c1f14d62dac2f3867f11ca1a5c3998bce88ef02142d3837f0ce21edc00884b90776196c37a85510a9e237c34b87310e6647b46158bf518522f3c5358b6b0bce23921fbc3f70101085637d821487e3107c02683f087a70ecc65d43d197ca13cc529437b8bce30a217fc53b02a207140be411f881a0c02063c085018e312c270880118a1031e39280c7092602142a9854f0966) (ReplayFast.packedGroup 6 0x35c4294837b1ae9000636680008217483c308861511e504160148105021647ec94186ea8217042c862800707d904160178105068a17a2085c0cd00e104262bb85830cfa302a082c02f00520314019c1c1070900be0178033085a00a49ed8694805f00cc2168f6b005e0414821919e805f00cc2168f6b21f2467c339802f1ed6042c2188471153a1d44082c44b076611a2017c10b086a111c0828431006610b47b585f705aa15cc06280ed08c243e48cf857b0ce6092408484c5063e147408d8081005e11a410283b307e2112a017c02f08d211dc44e86210ef9046e6da802f1ac1042e2238105086200cc2168f6b005221ac1c0810b087e47ac2b8873120964e3c29b84b908321a441a283a900e23e9c1f0920f158e0b1443083ae8217042c25c920f02364e2c246819d8ea24a0c26e83a88237001c1a2821482174f6c26241059ed600cc2168029020a01340389315071a4a741db4105806610b47b5810525c20e348ec4105806610b47b5846f03a64504218802902160aec3988105262a0e34238801b253a01ac1db41058e6211e47b58033085a11bc0e98431005221ac240848d000e0fbc12f81af020a046c19c410b88de10c47b586fd033a1924085886b092a4e1c5af44959ed611bc37e819d068a1922085c10b0689067637e8033085a3dac23781d30bee3ec421880290902042c437807110c206749b28a7a833b007c0178db4821717dc07680e5021606742ae4481806610b4257846f10d647ac240848da70e2d42240c033085a12bc8f5886b1ed611bc2188029000e0fbc7b94479806610b47b581d3228211e425793150dc111e67b5803321f210b2237c033085a00a4387920e886300cc2168f6b08de18242188013000e00a490785a710b111de6ba802f1b8d11be39784470c7111a66e2802f1ae5112e6b5802f1b7d111e7b58033262a10b2218c67d0e5e182c15d9315264d10b66b4802f1b79081e307860b0c1a081c94c41e183c2495a213c7bd0101108634a900527220e6c90d93f30e620d82158c735056215a220cc4df17c2110c4e7440b8c1e183493344098a3a45ca203c6ab23e103be07f8559114a03ba1fbc46f12190fce32085dd0cf50fb621683ed08610fbe1a282a087d7020470c43e5a442132a134c04d04d10f7e0fd801b07c90f6e9308b4887b30f64530827314810f660528d2c826704cc0ef43d382be05a40d843d1947a295c4ad93d114990f161f58cf113f10da62768b68840329a42748a72839f484c26e40f9a6ce4daa03fcaeb144228943e98a22803f20fc6c14001807200049ed8e88800300044338dc7003e39e41e28e84803f38848e480e9044a39c46ba83f71d01000632d82010426380c0e78e8510ce004c08884ad078a39e48e4805101d203b40728e7104ce35d41b4802f00fe0c648b182ef003e38d495880f9238e1f0c40a881909ea1cec3ae8000803f007c149857b233d0e4e0b781fe81370e4c55e809b15ad0f0630283bd959e2b6c2988aca876f070449d43a9a33e15dc8df434f892a3d6424c8f6083df00d412441a183de004c003872f2076211c2f98c35034223cc8ba860f0e5e1064990903b206e0e6c88b901911f2079c17941ef834245d430793210e5e40ec2e981ee83431cbc81d860f00264c8418d85810af216242e988fd2032066c1cd87450e5e40ec30780132642068480c84670bda0c6e009800706364c8439785f3069d068630793210e5e40ec00980070636174c2f98c35123a068420c822911c50e5651285e7144d0a96502915f1405043688e8fa109a604340a282a519410e3625790f886ef196c34a43398cc2372219bc00b1f1d0c6e26b8cf8839b073440489768613164482f41ada066015c184419f8926185c41c40d18e620e6a04dc52f15a9014e024819e809f06b4009839b009e014c8b9404f810a034436e81ad0736026c18d8219009e4a4a18dc085231106b6042825681a302143978639244202c4397808522f61a442c386390c12004c00388f3216a40dc054860d0dba11a403b81c5208e24c4354816302f206b495580d10fbe22da027c04f22e50abe3978c0085532e945a642998e0a19fc35940fb912e03ec6d1426d87364c2a134c0470865091e1e58a1e842b219c150420b84920914196817723a20942102cd551b8e0fe46e041f3816201020f0c1a5055e10ea0ecd1ed07bd067e023861283330e34203419782a61f120c9c1d90baa039407688d50c8905be31481f4825b004c00388b681e7067c6ce40b3849604b4460409f83fe1072043c0b30cb101e610b821d009627a2012c0790ff100860128021013e1b2c36a80f31532064c58a8007066e021c0b785770b02160c47888b10f8905be04f80f315320ce412180210d9618b43714087832e086404f80f315322c5419c8087049202c40b1816f000e0c7441d8026832f027c0798a99067209240b78163048600843658595009e065c11688b0832f07d44258346813f03cc54c809f00420ce4121819303c20cdc337862d032e066204fc0f3153207cc19c894f032603cc808826304ce218c42f83ef013e02020f9c33901e6064c54c81e10042066412141e1815229e412841998e4e18b466c8236832f194c18d4193933e2c5482e81930e5211a20c9cb1520ba11c40798a768317406444f4185873e44a209ec46d10ed008619c8020823f)) (q (ReplayFast.packedGroup 6 0x3640e086eb015e4e7c0be91231566048c6c3847d234a024c63d40d981024f1c51e803314aa416c3ce87930f4a1d5c05a821f0042296410a8a5712b62dec06d8019031e282c18191f5146902de03e8081278e28f40198a55004229642968a4f05c2416c3cf881705ee04e410a8a570e3638b437986c30cb601bc51840b5816a0854019878501020e6c70c40b58042296408a803314aa21cc05a80b70a3a0bdc2968151149e1bac4d5812314621c041ee8830816f01f49e38a3d006629540108a5901020b1482b40b5804229649e38a3d058a00cc10a895b0042296452b93c7147a2954040905b00320b0a030d08b01b2063c05b80b500c20c0c8b782230506440208ad3c7147a00cc10a8a570042296438d8097022a02bc4ad8b7b04120a9c84682c2854f025c08a802114b2085452b80af0412256c0198a550d7e40a4161420992b64f1c0198a550042296410a8a57010229341e890ef0d7e104208ac033278e04e451e821514ae020408a8a4d0f0a18041708e2c822b025c0198a55042a295c80c8a0b0e9202bc4ad407d8066295410a845714ad00ce10a8a570042296438d8875010245d4527912f147a00cc4ad845b04120ad45058603143a0c9c330933b211a129c3d087a50f3a0a9c3c387570ef60b542b18ff500ba0bbc030874f00fa28ac08a908e856b082410a80330102295c4ad845b1c3211ac8978a3d004229641eb9105203228ac51a821f06461b143ce87931e6e0a0450e4209842a00cc0408a5712b6116c70c846b225e28f40dd802114b21c6c4fc83c50b8220a4505911703b60c2c3e44033a2ea02040198461257a428c53b41d5a6120ad456e40338102085452b8a4d088238648978a3d22ea293c010820903aa01b407290f90066372c9e291ff1d6507560108a5922ea293c8978a3d149a082450e8661064e02bc040821514ae110470c81c910e607542478e0b05fe14744ca835105aa10820ead3310266468c0ea81771939082610a8a57004229644fc82c504110bf690f8340841302041f388130f4e08242ba405d80ba02dc8b842e180422964162c32714390b0e80c8a0a854f116c3ce877b0f4a1d5c301864721fe158a14ec4711c31085610a81c3053a432410a429d8666085610a8a55147a004c4ad8873010211641538fc110661e946ad8a3f0a3a1f1c805867f0ce64d3c14e82f708fe454463d881d07120f348638a4c854f085452a82d51116356a10ac01312b6085422f8a4d086a0a9c51e82fd05c2287409882c3058a1b7402c8a5914160c9c30385c518b90bf64ad83c505850b86009895b042a117c5268435054e28f416180590a050b164398d4c858702ec040836d20ba296210ac2150c750a9e16a8bcc853b101c17b4215842a1cbc04083a48533180c0db82e1099a1e941d9852483a7112409c808114ae295452c895b147a282c193801906a9073e21a81cf020106960d2925e839f4e1c88141318102073c0e9869511b62a040988e0e83a7073c39885a50f6e002c7cd931503a615cc1788a810e720f14153935d058603ea0e9c1cf0b4a0dfc39887b70022002c10a931501020a6422f85ed03421c5446f83bb03a60e7456e4299810219dc1538adc839f085498a85a51f361edc00582c507760a6437e86ff0da618d48eb93ab08e216140e783a085330b141dd82150b4a1edc005839b06fe4c5414e829908e2068432893a514610a7698a808115ba08542d2837f0f6e002c16283bb05fa11c40d0939b0042196c21a85e1239233140ff8c7b05390bf61cd82998026031433885e50532172a162c215073616941628471018a3e6c98a91fc858b4c540408add0b4a08543db800b0c6a0a9e14c8690853b25c455f8ac301362af40de869d0a0908560408e19262a0f1a102c2a71b8d07563748ed5092e3aea0c0c9ad08ae26ba098d3c1030204c20e9c4d91f42194417941af93fa0eaa099c03f006e000c984411b92da2a8c13e8aa682170b1c12d81b0820b06a44904003820a000c08586330bda048c18d410b8076000c01f81a10415041601b803f077100c660c827d178500be5e4827d184900a613e8bc0800700dc01f803b0022003400584910052000c2d8820b008a08741c784f3013900a6424940480070044006800b092233d401f803b005200bc0bb8003084d00be01b803f0076146410e4029806e00fc01d821d043200a428c4003807e0114001402982ee00dc01f803b043a01141288005a7be486a001c03704390006000802f0052000c1cf80708007000c12440018006000401789d3018a006c0358695244220040148033234a0b741058cc51d65000e00183450052000c000802f218a001c49a86950eea172c30684330ba2211a001c105262a000401780290026274c06280ed0036118403580330b22075407f849f004223842488885048204cc2e5892d07ba05dc19682950006358404083791ad1000e0188e5b1cc238a471d829d00e5000601789250002000c1b5824100260612001c4fd03ae16442e99129002a013411b836b0be61cbc30682b70d590006082802f09fa17dc002802900364a74122824905e2057c010839f02d205dc196807123a2034c00980c508c2175401986bd09261a1c08586a30afa01bc26a84c1023600046b080031c2e387417e8e1a800300046b0411b8102000408d84f505ee35c208dc0810afe) (ReplayFast.packedGroup 6 0x17b40894089826202f41a185ed0112044e29f831a811304c405e863522ce0214120852b000e17b4179868500ee0e6c1a185f50da2152c0448113045e045c0f9817b05a6195c2194117826605ac09089350ab5044e05e85ed026217d41a180ad0e2903d62438982818f040405e9103086a1f7205ec0bd0a56004c02287b70022048c83a40bd8a56004c02287b70022002c06388cd003625e49ae920f06120a8c8eb91b703ea02f41d080d5a4264e3205ed3a50afa02f44c140c783924d042b98013008a25e458740bd820209b205bc0b700260f2202ec02500ba0c1c27680d480bb0c1c82e8beb038a02f44e380650e6203d45d781bb018e2fa422d87231212020416a836d06ae0c5c107805d169e10dc0c781910f421e943b0879b26824bd409f851d17ca045c08981ab00f902f60638be901ea2ebc1838081014a009405e82d5015e4af45ec8441053102f60638be9017a11045ec8435215102f60528307010238642308bd9038202f40b741c181ea10dc82e830682df0c1c0408e1908c22f6407a8baf004a06dc0638be920c61e943e3905101ab4fcc5f140c78026271c06380d508864d445ec40c781ea2ebc01282610026271c07a8baf004a0204032890b060e4d445ec80bb09da0db45f18beb27e6402c0638cf881eb03d4083927f17cd041e27a802481eb0c1c55c8081003600949e38baf020e271c00980f5014a2fa45ec86030b8211043b3410781024f1c5d7810717d24d440ea410785d220a40838317029e076c88b8bd88117022c0498432826304c431d85f30bda22240b7891d21bd05be0ff8bcd0c7617cc2f688890c3a1cbc3ee849b06c205f410d413182de18ec2f985ed11122474098416f810a18ea098c16f003618ec2f981c1038604c404d881b0ee618ea0e1c133008105be31d85f303fe437c444872f02de002c0e0c7b70759069e37d824d1b2210ea0d1c8df0575066610c81f316d905fe0d18e2482fb40dc0b9c17322ea48aa0b9cacd09e6280a091c1c1015e448c00d9203255205f409188c8821b0434179416793022be413889b481cf004c07381c682bb000c87941519c32066404041398b120a2411b412d825a116422d8a70825b259422b8962823f14a429e40d78082234a04dc02100df01bc20483bc810f040c1af406f8a3a01bc39c806f0a3a026c0a881c32572021c199854680df45d403780d716b901be8ba811f0a5e176c06b809b00de14bc4bb812d03420732096cab10e3e4cec3d28757025a0684542412d9562158c0328a0080df2ac44bb81bb0516202c56c827d0bb611947168ac50de6180c1878a850cb601bc63c411fa2ea2462081c1c302a2151c011817e81af040c48c810301360f0428e852f023e054406b411f80260f2456c880b112605440e080af1ac62b0489188fb15620bf409c85b11509040e28e8c5681af0c7c9cf40c38906009a04fd1210e96237201dd2dd0505008e0578023009e05d48b98470804705cc127817502ba059c01d94190046436c04380af01860bcc06b82b5013e06c2061c17302ce05d401190db049e0574061831d19a5030e061802281af1cbc0428def0c6e19ac339812c818725ac10c409f815222b2011c023010f05cc20b40238186008c2bb801b1eda0ee2011c173049e00ec011842f23464e32011c0af02ce05740619419004610ac04f40238046483c0b3815d0186082401d90f3283205cc0ba80d7019e3dcc129808681af06c43128266810f1504081825e8047059c0ae80c3007600849e2868d0d1e0e1465c82f30046021c659825b0c96477415340c382ce00ec1c28655024a047c01093c501860d1408f88010771030e0b9824f02ba059c06b80c3068d047e32a8173049e047c06b8cbe823f00ec8d18125281a05cc10490f3283205d4162811f108a22fc2b082aa823f0b1401d91a302e6059c1c2820921e650640ba87e1206a047c87c914123da069c0678651241e073a162c03b23460494a06817321e650640ba825304bf0d3c476420982ce00ec1c281250412021431e41a7834e22fc12f42c3810a013c31d42b5800e150449a87c5105d0a9e121817304890a0e5a58323168508462fa86d680871174021412b8df604aa0a6c8110299041e1748210816b041c05a42158e460ff2104c0130815074e040848a830f34fc2804147807a2a420a1cc41057504e61398ba881d703ac17a4115952e0ee206ec1d70d49036e0eb86a281b3299c13e8a42816f2d744eb40b589aa24f49a340a18bce14c403eca9f1c59016e29792b280571c743c44025804229649e38a3d058a00949e38a3d00662954040807d20ad009605a821f278e28f419d803314aa085452b802114b21c6c040851d05ee14b4527802b08261804222864120e231ec832869b08fe28d4528832320b61e943ce87c70f26009418184cf031e106a015c02114b200cc52a82f7016a087c9e38139147a085443888750102293405b86bf0d72416c3d2879d0eae1e4c06c8a1d01b6256c5bd81d323ea28d41818f37031e051c0a1828101ba28ac01583d7014227e402d874c81b7036404b802114b2085452b80b70d721afc526803314aa14b452782f702a2147405a821f278e28f4439808103821bac9cf912315660cb423e8a350456061c50540d98042296405b86bb0d721afc526803314aa14b452782f702a2147405a88730102)))) (q (q (q (ReplayFast.packedGroup 6 0x84009892c818f004c01085a3236e006c00482270b2201b4074868115ce0b3c3278192818b004c95040bd852e503414740a782ce2bc436f8167172102660c48e42812b046419c408d80120922044c395004901561e980550921021633480b305ad020e285925080c313cc01240318042297c5b093c71786277401880851742306c277892b125e004402e86c50f4620343ce87930f4a1d5c34f8723037611542f38083061e38b432f865d0bfa17fc030876d01321de41118303031e07b2042c011278e2f0c4ee8031010a053c5b080b908b61c8c52f82e50ea502164ee93c70062005e882882e802329845b18017010a2f144ef806500423074008914d0f4a1e7c3ab881709da13d42b18c131832053c0e28085178a008460e8327002e1cc433f932326824bd4235851d182e186429e82bb0cb64502042d447225e3062008c0170022277a00bca610ae62f140108c1d16c645343d287c709ea306402e80a50e624e2c9f392f5086a1c4a008c44f00b9003e383842923c61522006c6950013003400785ed0042004c003800900221c54062801711124c84044860b1a4202f200bc01308ce1722008c00d001e14ac01080130e5e329c06285490c9622242338674801b003c009800d00460314008860d0bda001c12080170116124418d4017801e0024009800d026603140388219018e001c2de88d908f61c52006c011001e004c0038009018e021420f800d1f0e08f405880a9023a406400b8027043233142de81df09122362006c011030603240079037002600249a8855f018e183405386350022021429580070bda0314046800d0d36060c28e84350042187416a85e103e6084c88b8cab0e2a04ac32d868713f6025451c40a7801e031c31a860d002202142958013000e17b4062808d0d36060c28e843500124d4481b80210c3a0b542f087b711de06cc03882ef03420c6c38a91c30cb6178c3438a392612025606b82fb0a0a0502008c23f0021021600785ed0c1a02140bd8433063622443684085810a003a00bc0cd002e18341348199086500460638021001e00442e487148023003c06386350c1a004c04a8fa7262a0024109852b0bda4d4400382b7014e1a84376853f27f60a140088080814f003c30680c70c6a004c0038009056e0aec1968095262a03142f6823b014e00840568366812b003c30680c504764064063863500120864164832d0a5617b405380210026001c06f87b7012a32cc2428ffa81bf003c30680c50476406406386350012086416480a7063e40dc9a8802105aa17840f980c923b2340c009855f0d36450432d8a390602035e10084f50fa10326007939b0e29025616487b7126a009c04a83dd022d029e80c832d0c1a00840098007026644a40bb815f02d2086416480c90242124449a8095014e0f747fd85b8819319548d1838507c63fec65940c78fba003a062c0c5001614ac3db921b001614ac3db800f018a1c541dc8021001e004c00385c908ce0e642f140c5866e0024109804d017b003c0098007056e1c54146847b075902269b7872f05de27a2022c1e7222d004600780851221003e00780452722003c3478676801f003c06f82f10011003e00780090b2216ec1cd80c520320044022836b27220eec10c866d198a172a008ca3b0011003e2958009001e23340228adf20ea4c547fb82410432037c336917c801f002402287b70022003c4f58045262a002410c87b7001608ec23583352032475c659400f808a41d42b887af01be0cd40644009817a022406380090422209c0048211018e022439586768013022439880bd018e14ac466804501ae24341fb92df07061edc33b85cf163219fc00580df0d661ce49ae800f00ee069407d814701f200246a940d78dae031e04480d70e72031c31985f501ae02240e590c9065217b438a831b0a6e02b206bc1310112117c05e846720ba172458740c78562022605e80c701120114466852b000e41d43db800b08ea035c06f80eb04823ffc8be40eb866a0d641fb40d78cda03268eb85e2818f022405e8471018e02241b540c78192031c044930b1c320204022809b12f239d2064c0210112031c05e8045121a16947c387b70706037c2e685d3001e386445a824106b207841374089826218d405e83430bda14ac00380891f0e1edc007903705e625340d380c9034205144c140c9817a14ac0448131068618d400385ed206e0bcc4a6869b0abe0dfc03b85f505aa17840ff82c71a06077c38a865b034228e406487f300ee2b7410084f5039903261358adc811302f403b8089278e0bcc06480f50226021405e8131073607fc16083430bda17d4003854b0e2a068425884bd015a437c06b832d01d610ca064c0bd02624f1c04481ff05e60d0c29586350bda13ec38280070a3a032404282c10c6a17b42fa831b0e2a11ec47980ad026a07c41968315045e1a4a064c0bd02620d0c29586350bda02240ff84fb00ee001c06486aa81eb083470e4089a06e02f42fa81310246022403b863507360d0c2f6852b018e001c16a82f30abe253434d80f50bb634940d084f513e103d62f080f5203208ec1e1412380ee026c04083c51a0103d64c781cd1a4902260988635017a0d0c2f685f50a56001c04481a301ea152c1968177022f155c35a40f5817a001c098852b068617b431a80f50735044e05e81310686) (ReplayFast.packedGroup 6 0x2742028c0ab12c1001e055800680932c0c583403780261c0a01ad175009200e401a8037015601dc7d3806100a2488410980ed1d6649fc07780e108d503b691080090e0e1c343c88609253d01860308079802617c2030c049007200d401b800b015601dc93f8731068a3e9c03881c5268201e4030808101da085c88b800907f6232a076c4fd13aa4fcc61640e1a22e0fea030c0ab00ee3e9c1a287310092002c03881c5268201e401c803501c227bc34b800905c6018402e40e1809200e4759407988464f840a1858d09fe0fcc132807880e302ac2354049815603b4004807122e6159c18e8049008e03840b1824881df17ac1d383bf1bcd03b6055852100e103ae009918881d302ac43340e7809a0396055912881bf18740be40db80264c9c1c940d7802645ea06ad10305390006000847081a73b7476f86bb1db103361cd80c48193004c15740c7860a0912062c0130c75030e1438d430766354205fc18108b2116c5c440138026001c0048776815702ac0008013271633f2057c22916724bea055c0c3000202fc72c80af01564c5487c80c5095e35bc73c840d1ce903160008e591cee0ecc0ce8e64815702bc05540bf817e030c05783750002031c00480c4818f00041ba83ad13a600048549368818b0efc1ff40c380020faa05fc00106ea0ee2055c00101e10276055838e81272f1c2788a4a8107179c012400181060e6c000870a8107000404980830439024e04980830ae61184000809d24360b4416c409d81061cc454d86948127020c05f8573002603140b980c30126027413984ed27e62a0a062c0010106118406383cb076a031478040c79a6a0ecc69980c5a6d2080a061c9f709da4fcc5574093810600044ff40838002024c65f80af039211840418c572736030c90d40838002024c65f80bf015e072423080130e621a349a080c50576020c25893072749020e94d845309a2020c0ca40c5997e004c39881c926821a3412a80d5096214245438194812707249a080930e6215cc2e3927509620432049c1c9268215cc049939b161d024e04980af0392118400080c3a40611ca05fc0af0392000498740a58bce01f2049c0012435022e0458e59012601b6004806c813f189425a938c81173964045809309fa343c1e58e7681170f7c72c808b1bfd024e40086948117022c25a8e730c86126425d8e791cee20042cc85af1c32188c2e181770ffe39d440386628117200473d407f827208c414a407b8266210a036c023049101ae1258650808b281419389f28003011407480010d2a00241224001804216440eb8045003601ac03680e901ca03b421a801301a6450434a9163241e13f41778adf19ce0cbc18f807b0f6e15e42db85d5024e03241cd8413000201fc08880ff01de12d41128143012608bc8f687190116385c6b08cef1c41022e16a80130102029427a80bf0afe2de45c78bd3179e027c5a4407f8036075c035806d01d20edc074801b008a1a5456f80e501da0bbc197831f00f6032403687b70aee004c90784fd19ce0b548b191410b22075c03584350a3a0e34045889502aa0cb403f889b03a6031c6b0407f803601b43db85790b6e175409380210b22011421a80130102030c03f8b710c420334062857e819b004c27a924d1491031600980c518522e9c5e98b8902920a0415e914c80ff004c0dc877d00fe2bac2f384f50f85022e03d80e90036011434a8adf01ca03b4177832f01920e6c03687b70af2004c90784fd19ce1644045929e8193011407480ed08c24d042e38319044a4d94320801b00da1edc0108591016a02040618013076639a431083690111030e0168f90816b38541d98e1e80f703a400d80450d2a2b7c18f80e501da0bbc19782d522c600842c881d7086a16a403d80b51a0a1cc42e383190b123edc39b819f018501ee0098045241e1a5427e8ce7003616440eb806b01d2039407680ef0416024c171807a816b0e6c00d80450d2a0bbc27e920f228200840eb806b00da03a407280ed11a2096437583b71a9215f405a862f098e13542ae40b5816a1d6a063ce2107f2385a03dc045003601b407280ed00f6124c1c28dca80f701142c8859b03ae006c07480e501da017431788a500f6384c2da8d60817f0b540db8e49017d029600980c5014a49343d491a10f3a1e4c951852314da09cc50740a59436292c5198a4514520a042918e30808b006c07280ed008a00849e280c903ae01ac00980a505de04bc91088db114a024c363813707421612052c01b008a00849e280c71a2e01ac07480a501ae3acc06691ef0441035e074804500424f140638d170102035c44a82ac81af345c28f40a581d203940768021008a4e5c00d93c522c6031c68b806b00260294008805d049607e44e9868d0d1e03341ec827309ea13b45cb8bc108c215b48f7861b0cc90336759889505c5030e0098011014a180c0738b4716ca420a022d1750cd619cc06481d701ae4884022901f11e6075c00d806b00da004c2c28233018646fa022c0d70192006c06680db008a274c00d8581018e03a407681e906e64a7a06dcd170f7d033606b92210192075c00d80130906229404980cd0b7a161206bc0c91a2e006c07480ed002613f406d82ef0c5a0c3428c832d0d120336343839a8193313c063c0130042168c2c88009003601ac06380c9029a475c0fc89d28193)) (q (ReplayFast.packedGroup 6 0xde0048362803b004c01b8009043a002400e925b1ec6004c042819309ea065200ec01d0012248c10b922103ae1a542d18013075a45f444c403b838e08dc17282db01e900de0038084803b004c00040158cfe0622003c01d000e4f1c0d24007803a001c9e38071002a483c0048095045a16a40d3803703c2023c010822100760154029809d1eee006c90d409d8092002404a9117027a0202029c01d000e4f1c0388015241e002404a822d0b52069c01b805300420884047803b00aa05c40b285f70216027201bc0090006008c12482f3006e05dc0b4912303d502760048095045607cc17980370eaa080a04ac2a70d52014a047d3c7002a002400e808e80e34f1c00a8009003a01c4047c32d032d01c600e93c70042088401d808f0036007400a800700922c2490d81150042002403891c10002186412891750a761ac201dc1c100760c94193811b04f60502047c01b014d01566ea838f098e07040cb829e80a7132404e403785e6070c0e08021044200241c780950006057401182a7024a04141a98248800f001c00a805505da00740e1917509e60e3a003c01500aa0bb4003801d02e601d400e801500aa0bb427a81c2800f005402a82ed003a07040e185f70d02014c05481ff058e16f4003818703fe007404f808e800f169c003884109d64e3401b40a9802a0154176801d00a6070c88e808e80ab4f1c02a408f89d600da02ac2f3002b007434a90050152035400a8673097e01547bb80d1222e22f4399873101c210fc114808f0381015600a80d50d2a12cc0548fa101950056802869501aa19cc00a87331ec6034200ac01d0386070400a82e705b20b9446d894a802b00740e1801b002a36e409d8d31077e34d200ac01d0d2a03543388221038240143358673016602a400d92fb100a046c192888d03660b7400a805481ab02a434a801d01aa070c0e0838f0232036c6dc8003234a43cc65c8125004203f49e293b71eee445c9c683a281b7007406a838f0382070c17382d905ca13c446d8ab081ab02a43998fcf033648847b18dde81a3488434b8917045a069a054c6950036486c05486f9100a03448ba898281a320142d383870212002c0fb88db083902a600d8695116a07fc91083e504ce06e40d492e10152169c90d40a9834e1a5c398841c80eb18c40894037806e03b413c8120806f09dc13d8bca803b1cbc0098639241e007400986dd01a2037c0ea401d8026031402786dd0e5e18e43048037082a00745c540378e5e00dc00985870e5e18e430481b901a213e405486dd0c3a05f41798075028a139c55740d180360314027872f0026020436e863903fe036c10392190016328c1c092350f6d02a606281a104e2030c0548a7e8187004c12b40a984e202a405d84350376088c544872f00260d2c01b863905aa17ec40787a50f8e106c1c4838b243a2a0a054c34b0bbe0c9c0108a88814f39441e58d068123291c13e80fe80df096c441404985860ccc06a802102f205b402481a50472406403781a5203203441c8406f844202042b5843f1cea14bc037805384120734a11404980a60ccc06a8021063e0b5439882ef065a024467e804881230b5418f80d50666014c177873104720cb404886ff2032098c21f82130dca030a048c021086a034480c804880a70ccc06a802102f20c7c16a8239065a0bbc0298435009240641c840498102029c0f6819d032a068c34f84f302520a040cf91750402064c29781dd005641dc3f6804880a70bbc19980d5010200840b0817902da15ac04881ed032614bc029856b043219441b281cf123d02460b681790ad602a405882390046002480c843f012203cc45e82631fc2483a079c00902da008c0bc80b1015208e480c80910042058410984e503ce08bc06183a301e650344208690812305441d680910bb206b478d40d5858605e48b9808480a7014c0c140ab889e113408b408581560352003c00701090156003805480ff001c03f423781560fa2053c0ab014d00c60558030802f02ac00b4233815648b20c2c0ab030904b6055812c827b02ac09e4231815620ba05fc0ab017d046e055811a83b302ac0ec41978156065a117c00719a506b600381ac844f001c3ec4223800e3532110c0ab103d086e0038402842302ac2a6420d81561d12104c0ab06b9080e00387e8840302ac2af41f58156223a0f8c0ab068907b6055884e83d3001c15041e1800e34120ebc0070545075605589f083a702ac1e241cd815624e20e5c007076101d605580748393001c69041c7815623da0e1c0ab0ed507060558f148373001c47941b3800e239a0d5c00711c1069e00388de834b02ac3e241a3815625fa0cfc0ab23a906760558a7a833302ac4c4419581563f9a0c9c0ab164d06260039158830702ac96b418181563e9a0b7c007059505ae055895c82cf02ac4b241638156266a0afc0ab1325055605589a4829b02ac4d041478156254a013c007004d050e055896e828302ac4d8413f815626da09cc0ab12ad04de0558984826b02ac4c541318156259a097c0ab13c504ae0558972824f02ac4f0412381562762090c0ab13c9047605589c0822f02ac4d14113815625da088c0ab12a10436055899681ff02ac4b140fb8156257a07cc0ab12a903d605589a681e302ac4c640ef81562562076c0ab13790386055846c80ef02ac4e140618156) (ReplayFast.packedGroup 6 0x19403193c7014e1fac3d1880d0f4a1d5c02a80df000a005c419872122720064021856322560dbc0188a2680cb01549e380df014e018c002801715d20acc570406180aa005c0de8063000a0b5403086f30c062ba40328ae10bce0ddc282406580aa019400b406180aa4f1c06f8017037a018c0308ae9124e2b82030c06100c501962978ae080ab0154032851d280a0ccc010810300e50196053806304fa014a02ac01d002e018c03280a721260c7c7f687f50f4e01540108153014e018c4a482150f0501967b1806480e30414009405580ca018c17580a704fa0152032c06500e2008459d4071802e018c7f6806500f6103c053827d00c60074038801280f71fd43d380631516285c10a93c7014d01c62f38b3480cb005c0318fed0fea1e9c00293c7014e09f4849883305be0194362831f00c6007400982430bce08a459f40658042289a031c01709ea030a016c0011c31005e00b809d00a5005e21e802d002e006a016c065002e030454a85c1029a09ec693401780c6005c178809c802f019403180c1000a053403880a70e461fac107888722e2025c5ad818f032202e45728017222e00b41eb8b4103b6023410f8b37063e0afa038c2f100c7018c0688065829a0194511406380e20614511835b00c501c6038805980b203541df8e4080e336e4068813b1445018e04e80630572383a031c0a700c60274038805515c901c60a680610181018e0a68a950622018c06c400588b60014086406180c206d405c82750c06014c89780a70e46019422d856f22e2118c16a81db27e6085c2768a9280c309d4029905d001a0224009405f813e0382016d019005901561eb802c8063165c02f80ca801745d401080310016298c03281268017002c018805909e60094020c01f261100c6018800b1a0100c68ba800b21f227ea017c01f0319002e897802f004203cc08481c5001a0104038807b00160cb48ba8731268200c497a8179010202ac465829121f2091410c821d045a097405689ba801703cc08481c500aa00c42a28fb7044e436c37f800b062501560798dbb069a0c846dc805500c101ee006917302ee05d41244071804203cc0548108806300c413e81310232049a018c03102320042020c071010900be0e2802f00824d02017c081004201dc01780f302122efc8b9851d0a762f4403d8c8916fa1f040f187db015e427c0304041804203cc084911703ca406411580cf038a14ec07b816f026602c49f98cbd0426010203dc021149604a419f802f00ee020422a81b501e604245df8601017645cc28e853b17a232241e787c11c121eec0a48061065a02bc114833d02ae42ec0f2807b02f6025c9e782428237179c00940ab86fa062a002c0050155027e002809e811300140444011800a004200bc005002d045e0028172822b001409640bf800a02fa089c0050549042e0028b08821300141104105800a2d9207ec005101503d600281f481e700140f6409d800a0272078c005145d03b600281c281d700143b740e1800a067a06fc0050339036e002819881af00140ca40d3800a059a066c005160d03260028a12818b001408e40c3800a2892060c00516dd02560028bd281230014078408f800a2be2042c00516e501e60028b2c80db00145774049800a292201ec005162500c60028a74805f00145eb4029800a2cc2011c0051655000600280008007001401480030046002404284bf000e082c0d98768805345d4001c003004600f2001c68d000e000c20791a50e1201b40bb9173005200145168005006200bc27380908063001427884e3011d00a6002801100620f642758029024500f6004859f22e6014a00fc079003e00f46b084051c320fe470f83b31c2e472470a403da376012200fc01f007a4f6c024401f812a36042008e1907ea35f48e4801e812b178404a40498d2a001401e808507021edc01180490af215ec2a2885f10ae07147db84c5041a06c40a586ff03560e5c0bf4095802610342028ecd1db238648e483b31d8901e6006801280e309f40aa4061800a2e4c09f827d1755014e0028084809f00140298a4a805b00141184013802634a41e58edc80273b7400980e907663b22009cebf077e3b72007c2051d11001606f8061005a0b0c0028013009e035c064873500f2182c304800e80c3020400281d31a01013e00382e2805b030c0164035828601a4077402d8c820b0c0098244800b031402780eb0c1a033406b80790e6a182c3048005001f0724348400580f2182406280d7000a004c0168081006a486c0078246806b00d454e402d80f2182c9a882f8800b037c002802d0102349c010802500ca01840388225018101c6010809500263b6406983bb1f7201c2016c00501b600b4070887f002603b40468243173a428a076c049018a004c12280a301d503860098fb9055d001606f850301b600b406280df000a086206fc013055e031403c8035241d036e0098e8481b3006c06840d59c76248c068c21d000e346a065c40d03a102ce212803322ea0172054c2ef24b5029e50d83db22ea4baa02ec4f300b9027e2798194813b33740a64075839a01d2007c6ff001d021e29d8086812b004c993408f81b203ea017c02f025d016e228805a80e314740ec4055801209fa029c5e714910036029800c806f00dc00e405380a617bc2d180090435014e0098d390039))) (q (q (ReplayFast.packedGroup 5 0x7c1968041000a1a7c8ba814f0cc24cbc298803c803f01248ba814f00921adc04881bb0696007c01a8731009e0bbc03680050b1600ac330879f102e4bd401e811f0045013e06486b70696001401582e500be3a8a024c07909ea0322021c4f514290106020912f000a0104578808f20ba1cc48ba8afb140e053c193914d0cc21e7c40b914f25ea2bd2020caf709ea281a01dc4f3029d007e0fd8035000e00ec01e801f008100ee01a804300ce00ea020c0070081010e0038137003e00d4020c5171d6500d600d8007008229f2018c11505b602fa017c00103d100ae01483270199007608780570b7a06bc03781f88033019c03480168023006401a8011016600d400c80210086024a00cc019006a01440de802101d6001c01880b301ea0b341ea87ef101a0074024804f0c55007627a80348033001c010803501ea02cc02881bd01d600c402a802b0a5e0064024804f124e3f2c3798a09200247d43c14019806a02cc02880550a5e00c400380210032007429f80eb1f12025c017405580421a2c01a405180420142008c01109e20122028c0b300ee0314021c0070032007408d4035803200845ea8095000e007408d80b28033006401880670069006600c80310077170400d80071a4d006600c84f3009100c60a189f7036a045c554803b1562008455a803115461a7c55d805a807745d401d4031806200ee55684f313ed00c60038117155245d400e833102362ad2007c005030a07c400787f70131003e0078e42802f005c3999167002f03bc01081310062005c08a80ff000a0c9c0ad80248063005c07f8005278e03bc08a802102620c9c07680d7006207740124031815200ea00bd12f00aa018482e8131000a03bc19380430062005c330843900a2149c1a882d51e3200ea030d05d02620014077832701ae03b421c805122ea05ac01880170a4e198409c853d10461e4c890926301f1010e82e81310d3e04e434e8051008600c402ad17502d5010e1958086802f034c04180170cc2001200bc0fb0e6200c409c869f002e034c38d86c3105a1e6c41292f500a100c6018832d045200341214031802e034c08880d70c0600c40128531008601442268ff280870cb429d8eac8063034c088860301ae03fc10089270049005e0778013864e00160028013225e029a009c017006209f4002905d001a45d40388017006209f4002905d001a004c27980888063001406184f3003345d40084017800a45d40a384f302c50016010800500c6007400b801302aa179c0864017a78e037c0028019002e057a00cc01d04fd005e0028017278e029c0df802102aa018c191869f00b60432002c02100c2) (ReplayFast.packedGroup 4 0x8740f881850422091400e8021004603c4147800f069201043b2401d843a08440088181124607c40068245043a012c1968035007616042bc8589007a007428f40418692188414d8e32807f020411a82ad01462a3c6a44011842e004201ec24b00fd00ee125861e806b092c94f403384960dc200fc769003d00be12580da805b092c06b402b85d6007a014c22b003d009612e801e804708a400f402183c6007a00cc65519724e1401f84b513de15dc0e583a0801700640054017807e0dd4000802f0202022a009c5f7018e0a3a008c1ff0017002c8978007016e00b2005c017002206dc0108007004645d40058013004a0172009c0110026002e0058020804b045c04d84550149008e00b802122ea13cc0954021800a02dc00b8011036e008408b8da90136008c07e8adb0bb601d403e402380220b944198fc30211005e9e3802101da004402280170376281408b8113004a026c22a807c803f4f1c011801f1411008e014801f278e07f200fc01f004606fc22b802b00664de43fa87a7000a0c9c8a69093002d00ce01580230a5e041a015c0230042010a011c0231622008c0198029a2ea00ea011c023026a45d40a784f3002d008e00f827d00a6008c00f845504fa06ec8ba814f00260282011c02100162cba00fc01f004200a200fc0c90092)) (q (ReplayFast.packedGroup 3 0x64073813305de086403588990052195a004c00501ce0aa2002c00901c600240068001000a0bbc10c806b1132077c2de8023004a02f406e89ba80130034000800505e20bbc00481f1030200e40748233002a011c00790b5003e02d401684ed005d003e9b2828f052605642bd8f9a801b147c1548001000a002410981f1030201343a88027030607bc085800d0d1e00fc4fd400d8012004c6db40018002016410e4001801a49fc002800f005600c42d98329043a07c40c2828f000229ba007c00d0b660ca401b8011043a06040258211006609142c085790bae18fc01d400d801e003410e82110491003e002800d0022) (ReplayFast.packedGroup 1 0x1000e002c00d8d00800300040028003241e002428f80e301ca07c465c9175002d002600080050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27392 : (runProg 6 (evenMask 217) (s27392,get4 s27392 0) p27392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,(R Z4933 u76 76),Z977,Z977⟩,⟨Z1938,Z5819,Z1938,Z1938⟩,⟨(R u63 Z2814 63),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4108 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1236,Z5215,Z1236,Z1236⟩,⟨Z2112,(R (R Z6203 u18 18) u82 82),Z2112,Z2112⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7288 u18 18) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4544,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨Z2316,(R (R (R Z6750 u18 18) u82 82) u88 88),Z2316,Z2316⟩,⟨(R u127 Z3251 127),(R Z7657 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z721 78),Z4801,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5620 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6955 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z4974 u76 76) u90 90),Z1038,Z1038⟩,⟨Z2006,Z5854,Z2006,Z2006⟩,⟨Z2872,(R (R (R Z7213 u18 18) u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4328,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1295,Z5244,Z1295,Z1295⟩,⟨Z2146,(R Z6380 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R Z7494 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4634,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1501,Z5491,Z1501,Z1501⟩,⟨Z2350,(R Z6797 u88 88),Z2350,Z2350⟩,⟨(R u63 Z3272 63),(R Z7727 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4822 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),Z5689,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z7000,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3982,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5005 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u36 Z2036 36),Z6000,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R (R Z7235 u18 18) u82 82) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4400 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R Z5282 u102 102),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6579,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3198,(R Z7530 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5528 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u78 Z2384 78),Z6846,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,Z7758,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4856,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5732,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u36 Z2666 36),(R (R Z7045 u18 18) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3682⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4038,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1176 u88 88),(R Z5039 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2065,Z6096,Z2065,Z2065⟩,⟨Z2984,(R (R Z7256 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z380,Z4494,Z380,Z380⟩,⟨Z1402,(R (R Z5422 u90 90) u102 102),Z1402,Z1402⟩,⟨Z2241,Z6659,Z2241,Z2241⟩,⟨Z3224,Z7567,Z3224,Z3224⟩⟩,⟨⟨(R u78 Z705 78),(R Z4746 u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1656 u88 88),(R Z5568 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u44 Z2465 44),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3434,Z7829,Z3434,Z3434⟩⟩,⟨⟨Z941,Z4888,Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z5793 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,(R Z7134 u116 116),Z2753,Z2753⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R Z4955 u76 76),Z987,Z987⟩,⟨Z1942,Z5828,Z1942,Z1942⟩,⟨(R u127 Z2834 127),(R (R Z7193 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,Z5221,Z1274,Z1274⟩,⟨Z2125,(R (R Z6220 u18 18) u82 82),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4593 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z5463,Z1480,Z1480⟩,⟨Z2327,(R (R Z6754 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z7671,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4807,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5647,Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6968 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u86 Z1051 86),(R Z4980 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2015,Z5863,Z2015,Z2015⟩,⟨Z2881,(R (R Z7217 u18 18) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4344,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1307,(R Z5259 u102 102),Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z6512,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3154 127),(R Z7512 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4656,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1528 86),Z5499,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2356,(R Z6804 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3292 127),(R Z7738 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4829 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),Z5704,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7014,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5009 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2040,Z6023,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4422,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨(R Z2188 u108 108),Z6595,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,(R Z7537 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4710,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u78 Z2393 78),(R Z6853 u116 116),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3335,Z7774,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z793 79),(R Z4870 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1837 36),Z5739,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2707 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4062 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1181,(R Z5046 u76 76),Z1181,Z1181⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6170 u18 18) u82 82),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u124 Z2992 124),(R (R Z7263 u18 18) u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z392,(R Z4518 u102 102),Z392,Z392⟩,⟨Z1411,(R Z5430 u90 90),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6691 u116 116),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3228,(R Z7594 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u78 Z709 78),Z4769,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5574 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u108 108),(R (R Z6907 u18 18) u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3464⟩,⟨⟨Z952,Z4897,Z952,Z952⟩,⟨Z1926,(R Z5799 u102 102),Z1926,Z1926⟩,⟨(R Z2778 u22 22),Z7150,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z4962 u76 76),Z995,Z995⟩,⟨Z1948,Z5839,Z1948,Z1948⟩,⟨(R u127 Z2846 127),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4230,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R (R Z5226 u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,(R (R Z6227 u18 18) u82 82),Z2135,Z2135⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R Z7313 u88 88),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨Z459,(R Z4600 u102 102),Z459,Z459⟩,⟨Z1492,(R Z5477 u102 102),Z1492,Z1492⟩,⟨Z2338,(R (R Z6758 u18 18) u82 82),Z2338,Z2338⟩,⟨(R u127 Z3259 127),Z7693,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4813 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1784,Z5660,Z1784,Z1784⟩,⟨(R u113 Z2538 113),Z6988,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R Z4990 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,(R (R Z5962 u18 18) u82 82),Z2028,Z2028⟩,⟨Z2885,(R (R Z7223 u18 18) u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4358,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1345,Z5264,Z1345,Z1345⟩,⟨Z2168,Z6540,Z2168,Z2168⟩,⟨(R u127 Z3165 127),(R Z7520 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4660,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u78 Z1536 78),Z5507,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2365,Z6819,Z2365,Z2365⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7744,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4838,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1825 36),(R Z5719 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2606 49),Z7032,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4014 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R (R Z5023 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2044,Z6063,Z2044,Z2044⟩,⟨(R u113 Z2952 113),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z4446,Z349,Z349⟩,⟨Z1392,Z5299,Z1392,Z1392⟩,⟨Z2209,Z6615,Z2209,Z2209⟩,⟨Z3212,(R (R Z7549 u88 88) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4736 u76 76),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1628,(R (R Z5554 u90 90) u102 102),Z1628,Z1628⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6866 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,Z7799,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,Z5746,Z1892,Z1892⟩,⟨(R u113 Z2732 113),Z7108,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4085 u76 76) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1190,(R Z5051 u76 76),Z1190,Z1190⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6186 u18 18) u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u124 Z3003 124),(R (R Z7270 u18 18) u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4528,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1438 124),Z5443,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u44 Z2255 44),Z6721,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3237 63),Z7633,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4775 u102 102),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5583 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u108 108),(R (R Z6913 u18 18) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3510⟩,⟨⟨Z963,(R Z4922 u76 76),Z963,Z963⟩,⟨Z1930,(R Z5804 u102 102),Z1930,Z1930⟩,⟨Z2790,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2790,Z2790⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4967 u76 76) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2001,Z5847,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z251,(R Z4314 u90 90),Z251,Z251⟩,⟨Z1289,(R Z5234 u90 90),Z1289,Z1289⟩,⟨(R u44 Z2139 44),(R Z6363 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R Z7404 u88 88),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨Z475,Z4622,Z475,Z475⟩,⟨Z1496,Z5485,Z1496,Z1496⟩,⟨Z2345,(R (R Z6763 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3264,Z7710,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4818 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1810,(R Z5676 u102 102),Z1810,Z1810⟩,⟨(R u49 Z2543 49),Z6994,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1110 86),(R Z4999 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2032,Z5992,Z2032,Z2032⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7227 u18 18) u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4374 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R Z5278 u102 102),Z1361,Z1361⟩,⟨Z2179,(R Z6558 u116 116),Z2179,Z2179⟩,⟨Z3185,(R Z7525 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z562 u76 76),Z4678,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5518 u90 90),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2377,Z6839,Z2377,Z2377⟩,⟨(R u127 Z3300 127),Z7750,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4850 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5724 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2634 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨Z1155,(R (R Z5028 u76 76) u102 102),Z1155,Z1155⟩,⟨(R u36 Z2048 36),Z6076,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),(R (R Z7250 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z376,Z4472,Z376,Z376⟩,⟨Z1396,Z5307,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6624,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3220,(R (R Z7561 u88 88) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),(R Z4740 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1645,(R Z5560 u90 90),Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6893,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,Z7819,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4883,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,(R Z5789 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z7128,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4096 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z2105,(R (R Z6196 u18 18) u82 82),Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R (R Z7276 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4536,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1454,Z5451,Z1454,Z1454⟩,⟨Z2295,Z6729,Z2295,Z2295⟩,⟨(R u63 Z3247 63),Z7645,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4781,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u36 Z1725 36),Z5604,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2526 113),(R Z6949 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3525⟩,⟨⟨Z969,(R (R Z4928 u76 76) u102 102),Z969,Z969⟩,⟨Z1934,(R Z5811 u102 102),Z1934,Z1934⟩,⟨(R Z2800 u102 102),(R (R Z7178 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R Z4934 u76 76),Z978,Z978⟩,⟨Z1939,Z5820,Z1939,Z1939⟩,⟨(R u63 Z2815 63),(R (R Z7186 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4110 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,Z5216,Z1241,Z1241⟩,⟨Z2113,(R (R Z6207 u18 18) u82 82),Z2113,Z2113⟩,⟨(R u127 Z3056 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4550,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,Z5458,Z1471,Z1471⟩,⟨Z2318,(R (R Z6751 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7660,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z722 78),Z4802,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5621 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R (R Z4975 u76 76) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,Z5856,Z2007,Z2007⟩,⟨Z2875,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z4334 u102 102),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1298,Z5247,Z1298,Z1298⟩,⟨(R u44 Z2147 44),Z6422,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3151 127),(R Z7501 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4638,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1504,Z5493,Z1504,Z1504⟩,⟨Z2351,(R Z6799 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R Z7730 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4823 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5694,Z1817,Z1817⟩,⟨(R u113 Z2572 113),(R Z7006 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5006 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2037 36),Z6007,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),(R (R Z7236 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4406 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1370,(R Z5284 u102 102),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6587,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3199,(R Z7532 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z4692,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5529 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2386,Z6849,Z2386,Z2386⟩,⟨Z3326,Z7764,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4858,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u36 Z1834 36),Z5734,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2669 u60 60),(R (R Z7046 u18 18) u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,⟨(R Z1177 u88 88),(R Z5041 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,(R (R Z6103 u18 18) u82 82),Z2066,Z2066⟩,⟨(R Z2986 u60 60),(R (R Z7257 u18 18) u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z383,Z4498,Z383,Z383⟩,⟨Z1405,(R Z5424 u90 90),Z1405,Z1405⟩,⟨(R u44 Z2243 44),(R Z6663 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3225,Z7581,Z3225,Z3225⟩⟩,⟨⟨(R u78 Z706 78),(R Z4747 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1657 u88 88),(R Z5569 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2478,(R (R Z6904 u18 18) u82 82),Z2478,Z2478⟩,⟨Z3437,(R Z7830 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z948,Z4890,Z948,Z948⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,Z7135,Z2755,Z2755⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z4957 u76 76) u102 102),Z988,Z988⟩,⟨Z1943,Z5832,Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,(R Z5222 u90 90),Z1277,Z1277⟩,⟨Z2130,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R Z7293 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4594 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R Z5473 u102 102),Z1482,Z1482⟩,⟨Z2328,(R (R Z6755 u18 18) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7685 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4809,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),Z5649,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2535 113),Z6969,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),(R (R Z4982 u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,Z5865,Z2024,Z2024⟩,⟨Z2882,(R (R Z7218 u18 18) u82 82),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z284 78),Z4348,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1311,Z5260,Z1311,Z1311⟩,⟨(R u44 Z2151 44),Z6534,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3162 127),(R Z7515 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4657,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u78 Z1529 78),Z5500,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2359,Z6807,Z2359,Z2359⟩,⟨(R u127 Z3293 127),Z7739,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4831,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),Z5706,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z7018,Z2594,Z2594⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5011 u76 76),Z1129,Z1129⟩,⟨(R u36 Z2041 36),Z6031,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2943 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4426,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,⟨Z3209,(R Z7539 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4718,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1606,(R Z5539 u90 90),Z1606,Z1606⟩,⟨(R Z2395 u102 102),Z6854,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3341,Z7778,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z794 79),(R Z4871 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5740,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2719 49),(R Z7085 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩,⟨⟨⟨Z173,(R (R Z4066 u76 76) u90 90),Z173,Z173⟩,⟨Z1187,(R Z5047 u76 76),Z1187,Z1187⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6175 u18 18) u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u124 Z2994 124),(R (R Z7264 u18 18) u82 82),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z394,(R Z4520 u102 102),Z394,Z394⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R u44 Z2249 44),Z6695,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3229,Z7595,Z3229,Z3229⟩⟩,⟨⟨(R u78 Z710 78),(R Z4770 u90 90),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u108 108),(R (R Z6908 u18 18) u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3465⟩,⟨⟨Z960,Z4898,Z960,Z960⟩,⟨Z1927,(R Z5801 u102 102),Z1927,Z1927⟩,⟨Z2781,Z7162,Z2781,Z2781⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R Z4963 u76 76),Z1004,Z1004⟩,⟨Z1977,Z5840,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4238,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z5229 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,(R (R Z6231 u18 18) u82 82),Z2136,Z2136⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7321,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z462,(R Z4606 u102 102),Z462,Z462⟩,⟨Z1493,(R Z5478 u102 102),Z1493,Z1493⟩,⟨Z2342,(R (R Z6760 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z7695,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4814 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1785,Z5662,Z1785,Z1785⟩,⟨(R u113 Z2540 113),Z6990,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R Z4991 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R (R Z5963 u18 18) u82 82),Z2029,Z2029⟩,⟨Z2888,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z300,Z4360,Z300,Z300⟩,⟨Z1355,Z5265,Z1355,Z1355⟩,⟨Z2170,Z6543,Z2170,Z2170⟩,⟨(R u127 Z3166 127),(R Z7522 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4664,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5510 u90 90),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2369,Z6820,Z2369,Z2369⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7745 u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z758,(R Z4840 u102 102),Z758,Z758⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5720 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2609 49),(R Z7034 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,(R (R Z5024 u76 76) u102 102),Z1151,Z1151⟩,⟨Z2045,Z6064,Z2045,Z2045⟩,⟨(R u113 Z2953 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨Z2229,(R Z6618 u116 116),Z2229,Z2229⟩,⟨Z3214,(R Z7550 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4737 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R (R Z5555 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6871 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,Z7801,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4876,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5747,Z1893,Z1893⟩,⟨(R u113 Z2733 113),Z7112,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3704⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4086 u76 76) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1191,(R Z5053 u76 76),Z1191,Z1191⟩,⟨Z2083,(R (R Z6191 u18 18) u82 82),Z2083,Z2083⟩,⟨(R u124 Z3005 124),(R (R Z7272 u18 18) u82 82),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4530,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5447,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6722,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3238 63),Z7636,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4777,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨Z964,(R (R Z4923 u76 76) u90 90),Z964,Z964⟩,⟨Z1931,(R Z5806 u102 102),Z1931,Z1931⟩,⟨(R u86 Z2792 86),(R (R Z7175 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4968 u76 76) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z5849,Z2002,Z2002⟩,⟨Z2855,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z260,Z4318,Z260,Z260⟩,⟨Z1291,Z5236,Z1291,Z1291⟩,⟨(R u44 Z2140 44),(R Z6371 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,Z7412,Z3124,Z3124⟩⟩,⟨⟨Z479,Z4624,Z479,Z479⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨Z2347,(R Z6794 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7715 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4819 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z5677 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2544 49),Z6997,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1111 86),(R Z5001 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2033,Z5995,Z2033,Z2033⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7228 u18 18) u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4378 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1362,(R Z5279 u102 102),Z1362,Z1362⟩,⟨Z2180,(R Z6559 u116 116),Z2180,Z2180⟩,⟨Z3194,(R Z7527 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z580 44),Z4680,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5520 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u78 Z2378 78),Z6840,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3317,(R Z7751 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4852,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1830 36),Z5728,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3672⟩⟩,⟨⟨⟨Z147,Z4028,Z147,Z147⟩,⟨Z1167,(R Z5032 u76 76),Z1167,Z1167⟩,⟨(R u36 Z2049 36),Z6079,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2965,(R (R Z7253 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z377,(R Z4478 u102 102),Z377,Z377⟩,⟨Z1397,Z5309,Z1397,Z1397⟩,⟨(R Z2237 u108 108),(R Z6642 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3221,(R Z7562 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4742 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),(R Z5562 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6899,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7822,Z3412,Z3412⟩⟩,⟨⟨Z917,Z4884,Z917,Z917⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z7129,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩⟩,⟨⟨⟨Z194,(R Z4098 u76 76),Z194,Z194⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z2107,(R (R Z6198 u18 18) u82 82),Z2107,Z2107⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7277 u18 18) u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4538,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,Z5453,Z1464,Z1464⟩,⟨Z2300,(R (R Z6731 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z718 78),Z4783,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1737,Z5605,Z1737,Z1737⟩,⟨(R u113 Z2527 113),(R Z6950 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨Z970,(R Z4929 u76 76),Z970,Z970⟩,⟨Z1935,(R Z5813 u102 102),Z1935,Z1935⟩,⟨Z2806,(R (R Z7179 u18 18) u82 82),Z2806,Z2806⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z4936 u76 76),Z979,Z979⟩,⟨Z1940,Z5823,Z1940,Z1940⟩,⟨(R u63 Z2820 63),(R (R Z7190 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4118 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,Z5218,Z1259,Z1259⟩,⟨Z2116,(R (R Z6211 u18 18) u82 82),Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z5460,Z1478,Z1478⟩,⟨Z2319,(R (R Z6752 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7665,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4804 u102 102),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1762 u100 100),(R Z5622 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6957 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R (R Z4976 u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,Z5857,Z2009,Z2009⟩,⟨Z2878,(R (R Z7215 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z275 78),Z4338,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1301,(R Z5249 u102 102),Z1301,Z1301⟩,⟨(R u44 Z2148 44),Z6466,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3152 127),(R Z7505 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4646,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1507,Z5495,Z1507,Z1507⟩,⟨Z2353,(R Z6802 u88 88),Z2353,Z2353⟩,⟨(R u63 Z3274 63),Z7733,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4825 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1819 36),Z5699,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2573 113),Z7009,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5007 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2038,Z6015,Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R (R Z7237 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4410 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z5288,Z1371,Z1371⟩,⟨(R Z2185 u108 108),(R Z6590 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3200,(R Z7535 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),Z4694,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5533 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u78 Z2387 78),Z6850,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3327,Z7765,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4868 u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5735,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2700,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2700,Z2700⟩,Z3684⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4046,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1179 u88 88),(R Z5043 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2076,(R Z6115 u88 88),Z2076,Z2076⟩,⟨(R Z2989 u60 60),(R (R Z7258 u18 18) u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z386,Z4502,Z386,Z386⟩,⟨Z1406,(R Z5427 u90 90),Z1406,Z1406⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6667,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3226,Z7587,Z3226,Z3226⟩⟩,⟨⟨(R u78 Z707 78),(R Z4748 u76 76),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1659,(R Z5571 u90 90),Z1659,Z1659⟩,⟨Z2494,(R (R Z6905 u18 18) u82 82),Z2494,Z2494⟩,⟨Z3439,Z7839,Z3439,Z3439⟩⟩,⟨⟨Z949,Z4891,Z949,Z949⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2764,Z7136,Z2764,Z2764⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z4959 u76 76),Z989,Z989⟩,⟨Z1944,Z5834,Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,(R Z5223 u90 90),Z1280,Z1280⟩,⟨Z2133,(R (R (R Z6223 u18 18) u82 82) u116 116),Z2133,Z2133⟩,⟨(R u124 Z3101 124),(R Z7307 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4596 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z5474 u102 102),Z1490,Z1490⟩,⟨Z2329,(R (R Z6756 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z7689,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4810,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1772 36),(R Z5654 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2536 113),Z6982,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1053 86),(R Z4987 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨Z2883,(R (R Z7219 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z285 86),Z4350,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z6535,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3163 127),(R Z7518 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4658,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5503,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2360,Z6811,Z2360,Z2360⟩,⟨(R u127 Z3294 127),Z7741,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5717 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2597 49),(R Z7019 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,(R (R Z5021 u76 76) u102 102),Z1130,Z1130⟩,⟨(R u36 Z2042 36),(R (R Z6035 u18 18) u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2946 113),(R (R Z7241 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4438,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z5295,Z1389,Z1389⟩,⟨(R u44 Z2191 44),Z6607,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3210,(R Z7542 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4726,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1617,(R Z5541 u90 90),Z1617,Z1617⟩,⟨Z2401,Z6861,Z2401,Z2401⟩,⟨Z3372,(R Z7779 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z4872 u102 102),Z811,Z811⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3699⟩⟩,⟨⟨⟨Z179,(R Z4078 u76 76),Z179,Z179⟩,⟨Z1188,(R Z5048 u76 76),Z1188,Z1188⟩,⟨(R Z2080 u102 102),(R (R (R Z6178 u18 18) u82 82) u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2997,(R (R Z7268 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z397,Z4522,Z397,Z397⟩,⟨(R u124 Z1427 124),(R Z5434 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6703 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3234 63),Z7610,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z711 78),Z4772,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z6909 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3467⟩,⟨⟨Z961,Z4900,Z961,Z961⟩,⟨Z1928,(R Z5802 u102 102),Z1928,Z1928⟩,⟨(R u86 Z2783 86),Z7169,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4965 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,Z5843,Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨(R Z1286 u90 90),(R Z5231 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2137 44),Z6328,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),Z7346,(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨Z469,(R Z4610 u102 102),Z469,Z469⟩,⟨Z1494,(R Z5480 u102 102),Z1494,Z1494⟩,⟨Z2343,(R (R (R Z6761 u18 18) u82 82) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7696,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4815 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5673 u102 102),Z1808,Z1808⟩,⟨Z2541,Z6992,Z2541,Z2541⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,(R (R Z4993 u76 76) u102 102),Z1063,Z1063⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨Z2899,(R (R Z7225 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z302 15),Z4366,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,Z5267,Z1356,Z1356⟩,⟨Z2171,Z6544,Z2171,Z2171⟩,⟨Z3175,(R Z7523 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4672,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1541 86),(R (R Z5512 u90 90) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2370 u14 14),(R Z6826 u116 116),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u127 Z3298 127),Z7746,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4846,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5721 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2632 113),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,(R (R Z5025 u76 76) u102 102),Z1153,Z1153⟩,⟨Z2046,Z6067,Z2046,Z2046⟩,⟨(R u113 Z2955 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z365,Z4458,Z365,Z365⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨Z2230,(R Z6619 u116 116),Z2230,Z2230⟩,⟨Z3215,(R Z7553 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z657 79),(R Z4738 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1630,(R (R Z5556 u90 90) u102 102),Z1630,Z1630⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6884 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,Z7813,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4879,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,Z5749,Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z7118,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4087 u76 76) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1192,(R Z5055 u76 76),Z1192,Z1192⟩,⟨Z2084,(R (R Z6194 u18 18) u82 82),Z2084,Z2084⟩,⟨(R Z3016 u90 90),(R (R Z7274 u18 18) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4532,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6723,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3239 63),Z7643,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4778,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1712,(R Z5589 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6915 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩,⟨⟨Z966,(R Z4924 u76 76),Z966,Z966⟩,⟨Z1932,(R Z5807 u102 102),Z1932,Z1932⟩,⟨(R u86 Z2794 86),(R (R Z7176 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z4970 u76 76) u90 90) u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2003,Z5851,Z2003,Z2003⟩,⟨Z2859,(R (R (R Z7211 u18 18) u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z270 u22 22),Z4322,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1292,(R Z5238 u102 102),Z1292,Z1292⟩,⟨Z2144,(R Z6372 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3127 63),Z7437,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z483,Z4628,Z483,Z483⟩,⟨Z1499,Z5489,Z1499,Z1499⟩,⟨Z2348,(R Z6795 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z7716,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4820 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5679 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6998 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1112 86),(R (R Z5003 u76 76) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2034,Z5996,Z2034,Z2034⟩,⟨(R Z2909 u88 88),(R (R Z7229 u18 18) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4380 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R Z5280 u102 102),Z1364,Z1364⟩,⟨Z2181,Z6564,Z2181,Z2181⟩,⟨Z3195,(R (R Z7528 u88 88) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z581 44),Z4682,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2380,Z6841,Z2380,Z2380⟩,⟨Z3321,Z7752,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z767 15),Z4853,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1831 36),Z5729,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4030,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1168,(R Z5033 u76 76),Z1168,Z1168⟩,⟨Z2050,(R Z6090 u116 116),Z2050,Z2050⟩,⟨Z2972,(R (R (R Z7254 u18 18) u82 82) u116 116),Z2972,Z2972⟩⟩,⟨⟨Z378,Z4482,Z378,Z378⟩,⟨Z1399,Z5311,Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R Z6643 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,(R (R Z7564 u88 88) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u78 Z702 78),(R Z4744 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1654 u88 88),(R Z5563 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6901 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z7827 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z922,Z4885,Z922,Z922⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z7131,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4100 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1202,(R Z5213 u102 102),Z1202,Z1202⟩,⟨Z2108,(R (R Z6199 u18 18) u82 82),Z2108,Z2108⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z5455 u102 102),Z1465,Z1465⟩,⟨Z2303,(R (R Z6748 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R Z7649 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4799 u90 90),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1758,Z5607,Z1758,Z1758⟩,⟨(R u113 Z2528 113),(R Z6951 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3538⟩,⟨⟨Z975,(R Z4930 u76 76),Z975,Z975⟩,⟨Z1936,(R Z5815 u102 102),Z1936,Z1936⟩,⟨(R u63 Z2808 63),(R (R Z7180 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z4954 u76 76),Z980,Z980⟩,⟨Z1941,Z5824,Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R (R Z7191 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4194,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z5219,Z1260,Z1260⟩,⟨Z2122,(R (R Z6219 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4590 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z5461,Z1479,Z1479⟩,⟨Z2326,(R (R Z6753 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7670 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4806,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),(R Z5624 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),(R Z6958 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R (R Z4978 u76 76) u90 90),Z1049,Z1049⟩,⟨Z2010,Z5859,Z2010,Z2010⟩,⟨Z2880,(R (R Z7216 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z276 86),Z4342,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1304,Z5255,Z1304,Z1304⟩,⟨(R u44 Z2149 44),Z6504,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3153 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨Z1513,Z5496,Z1513,Z1513⟩,⟨Z2354,(R (R Z6803 u88 88) u116 116),Z2354,Z2354⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7734,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4827,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5702,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2575 113),Z7012,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5008 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2039,(R Z6019 u116 116),Z2039,Z2039⟩,⟨(R u49 Z2927 49),(R (R Z7238 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5289,Z1375,Z1375⟩,⟨(R Z2186 u108 108),(R Z6591 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3201,(R (R Z7536 u88 88) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),Z4698,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5535 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u78 Z2390 78),Z6852,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3328,(R Z7766 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z792 79),(R Z4869 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5737,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2706 49),(R (R Z7051 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4054 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1180 u88 88),(R Z5044 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6155,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2990,(R (R (R Z7262 u18 18) u82 82) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z390,Z4510,Z390,Z390⟩,⟨Z1408,(R Z5428 u90 90),Z1408,Z1408⟩,⟨(R u44 Z2246 44),(R Z6690 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3227,Z7588,Z3227,Z3227⟩⟩,⟨⟨(R u78 Z708 78),(R Z4750 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2495,(R (R Z6906 u18 18) u82 82),Z2495,Z2495⟩,⟨Z3460,(R Z7852 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z950,Z4894,Z950,Z950⟩,⟨Z1925,(R Z5798 u102 102),Z1925,Z1925⟩,⟨Z2767,(R Z7142 u116 116),Z2767,Z2767⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z4961 u76 76),Z990,Z990⟩,⟨Z1945,Z5836,Z1945,Z1945⟩,⟨(R u127 Z2841 127),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4218 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R Z5224 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2134,Z2134⟩,⟨(R u124 Z3110 124),(R Z7309 u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z455,(R Z4598 u102 102),Z455,Z455⟩,⟨Z1491,(R Z5475 u102 102),Z1491,Z1491⟩,⟨Z2330,(R (R Z6757 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3258 127),Z7690,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4812,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1774 36),Z5659,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2537 113),Z6984,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z4988 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,Z5955,Z2027,Z2027⟩,⟨Z2884,(R (R Z7220 u18 18) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4354,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨Z2167,Z6536,Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4659,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),Z5505,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2362,Z6818,Z2362,Z2362⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7742,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4835,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1824 36),(R Z5718 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2598 49),Z7020,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5022 u76 76) u102 102),Z1141,Z1141⟩,⟨(R u36 Z2043 36),Z6062,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2947 113),(R (R Z7244 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4444,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z5297,Z1390,Z1390⟩,⟨(R u44 Z2197 44),Z6614,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3211,(R Z7544 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4734 u76 76),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1627,(R (R Z5552 u90 90) u102 102),Z1627,Z1627⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z7792,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4873 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z7094 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4080 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1189,(R Z5050 u76 76),Z1189,Z1189⟩,⟨(R Z2081 u100 100),(R (R (R Z6179 u18 18) u82 82) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u124 Z3002 124),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4524,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u124 Z1429 124),Z5440,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6714 u18 18) u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3235 63),(R Z7630 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u78 Z712 78),Z4773,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5581 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2504,(R (R Z6910 u18 18) u82 82),Z2504,Z2504⟩,Z3506⟩,⟨⟨Z962,Z4902,Z962,Z962⟩,⟨Z1929,(R Z5803 u102 102),Z1929,Z1929⟩,⟨(R u86 Z2788 86),(R (R Z7173 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4966 u76 76) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1999,Z5844,Z1999,Z1999⟩,⟨(R u127 Z2850 127),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨Z1287,(R Z5232 u90 90),Z1287,Z1287⟩,⟨(R u44 Z2138 44),(R Z6359 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z7400 u88 88),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨Z473,(R Z4618 u102 102),Z473,Z473⟩,⟨Z1495,Z5481,Z1495,Z1495⟩,⟨Z2344,(R (R Z6762 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z7708,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4817 u90 90) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5675 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2542 49),Z6993,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z4998 u76 76),Z1075,Z1075⟩,⟨(R u36 Z2031 36),Z5991,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2906 u116 116),(R (R Z7226 u18 18) u82 82),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4370 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,(R Z5277 u102 102),Z1357,Z1357⟩,⟨Z2172,Z6555,Z2172,Z2172⟩,⟨Z3177,(R Z7524 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u78 Z1542 78),(R Z5517 u90 90),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2375,Z6835,Z2375,Z2375⟩,⟨(R u127 Z3299 127),Z7747,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4848,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),(R Z5722 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2633 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5026 u76 76) u102 102),Z1154,Z1154⟩,⟨(R u36 Z2047 36),Z6072,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4470,Z375,Z375⟩,⟨Z1395,Z5306,Z1395,Z1395⟩,⟨Z2235,Z6623,Z2235,Z2235⟩,⟨Z3218,(R Z7556 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),(R Z4739 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1631,(R (R Z5558 u90 90) u102 102),Z1631,Z1631⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6891,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R Z7815 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4882,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,Z5751,Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z7127,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4088 u76 76) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1199,(R Z5208 u90 90),Z1199,Z1199⟩,⟨Z2104,(R (R Z6195 u18 18) u82 82),Z2104,Z2104⟩,⟨Z3018,(R (R (R Z7275 u18 18) u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z405 u88 88),Z4534,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6728 u116 116),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u63 Z3244 63),Z7644,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z716 78),Z4780,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u36 Z1723 36),(R Z5599 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2525 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3524⟩,⟨⟨Z967,(R Z4926 u76 76),Z967,Z967⟩,⟨Z1933,(R Z5808 u102 102),Z1933,Z1933⟩,⟨(R u86 Z2797 86),(R (R Z7177 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4972 u76 76) u90 90),Z1023,Z1023⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨Z2871,(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4326,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1294,Z5239,Z1294,Z1294⟩,⟨Z2145,(R Z6379 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z7490 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u14 14),Z4630,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1500,Z5490,Z1500,Z1500⟩,⟨Z2349,(R Z6796 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3268 63),Z7717,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4821 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z5683,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),Z6999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1122 86),(R Z5004 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2035 36),Z5999,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7231 u18 18) u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4396 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R Z5281 u102 102),Z1366,Z1366⟩,⟨Z2182,Z6574,Z2182,Z2182⟩,⟨Z3197,(R Z7529 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5523 u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u78 Z2381 78),(R Z6845 u116 116),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),Z4855,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5731,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2645 u116 116),(R (R Z7044 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3680⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,⟨Z1174,(R Z5038 u76 76),Z1174,Z1174⟩,⟨Z2064,(R Z6091 u116 116),Z2064,Z2064⟩,⟨Z2983,(R (R Z7255 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨Z379,Z4488,Z379,Z379⟩,⟨Z1400,(R Z5420 u90 90),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6648,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3223,(R (R Z7565 u88 88) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u78 Z703 78),(R Z4745 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1655,(R Z5566 u90 90),Z1655,Z1655⟩,⟨Z2454,(R (R Z6902 u18 18) u82 82),Z2454,Z2454⟩,⟨Z3420,Z7828,Z3420,Z3420⟩⟩,⟨⟨Z936,Z4886,Z936,Z936⟩,⟨(R Z1918 u102 102),(R Z5792 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z7133,Z2750,Z2750⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4106 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨Z2110,(R (R Z6200 u18 18) u82 82),Z2110,Z2110⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4542,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,Z5456,Z1469,Z1469⟩,⟨Z2304,(R (R Z6749 u18 18) u82 82),Z2304,Z2304⟩,⟨(R u127 Z3250 127),Z7650,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z720 78),Z4800,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5618 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),(R Z6952 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3540⟩,⟨⟨Z976,(R Z4931 u76 76),Z976,Z976⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨(R u63 Z2811 63),(R (R Z7181 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27392 ok27392)
