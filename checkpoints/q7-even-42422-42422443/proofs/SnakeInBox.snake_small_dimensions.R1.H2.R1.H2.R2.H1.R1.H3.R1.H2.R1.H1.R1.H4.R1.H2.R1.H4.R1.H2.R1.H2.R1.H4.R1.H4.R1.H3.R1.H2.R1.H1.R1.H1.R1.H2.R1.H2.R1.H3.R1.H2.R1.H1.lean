import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7453250299084138692628) (lf 57349)) (node (lf 417827) (lf 116553870016536) (lf 945863681135755332) (lf 417827)) (node (lf 8781650092566125265038) (lf 927843783054721082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501035) (lf 122609103093808) (lf 8389501035) (lf 8389501035))) (node (node (lf 1138699) (lf 3178869) (lf 7453250308979743342630) (lf 1138699)) (node (lf 32439284441139) (lf 1117015860944044056) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 123159932829786) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 1044942878508122180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 116553870213155) (lf 846777889042399280) (lf 3422724115)) (node (lf 16644513974) (lf 95661001654312) (lf 16644513974) (lf 16644513974)) (node (lf 53332555817045) (lf 1004396184519131144) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 7748299118475156291592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 9297942718657935556624) (lf 990889781804892210) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 119858445107246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 942187) (lf 828743701672427540) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 666609713886167052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3260743) (lf 6936777493816350752788) (lf 1597587)) (node (lf 31339370061863) (lf 426008) (lf 990902975944425546) (lf 31339370061863)) (node (lf 132505178595473) (lf 9298239979323086733370) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 882810542271004722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 954870333050617872) (lf 7453313359374526644262) (lf 86321394720907)) (node (lf 64324987412501) (lf 837755296490618908) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 8265105228598277226574) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 1098987168514957382) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 1008922871206674467) (lf 103361341259824) (lf 46732801187861)) (node (lf 1548349) (lf 1116992771199516712) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 990896930509520904) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 7453250292487068925960) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 927820693310537744) (lf 9002893914660080746552) (lf 103914386137229)) (node (lf 120410416439435) (lf 9298239972726016966702) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047258181) (lf 122605479493652) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 909804095509233676) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1220741) (lf 3211609) (lf 7674692292762348781588) (lf 1220741)) (node (lf 11745452171) (lf 524312) (lf 11745452171) (lf 11745452171)) (node (lf 120410953392339) (lf 1080980466318344256) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 105015709368376) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892722831) (lf 113262784528408) (lf 9003056034351061729318) (lf 13892722831)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167513) (lf 9298140914424935563348) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 114356457824336) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 79168327057424) (lf 945870276460675120) (lf 3691175955)) (node (lf 138551150198940) (lf 15033172008) (lf 138551150198940) (lf 138551150198940)) (node (lf 1008927827197329564) (lf 801717705861644300) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056415) (lf 8560090965708674318344) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 7822347307946563190800) (lf 7748515319844572790844) (lf 188431)) (node (lf 7315480589) (lf 123151745286196) (lf 7315480589) (lf 7315480589)) (node (lf 15638257863) (lf 1004417077253636134) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 7453331359479384997900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8560199058696801173524) (lf 11208417415)) (node (lf 855780147877691534) (lf 16912449560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 119860592590926) (lf 5704933397) (lf 5704933397)) (node (lf 16309182643) (lf 103361341546556) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 131954482479144) (lf 7674728333653995716650) (lf 82209907429036952849072136)) (node (lf 66524279136297) (lf 8043708243428550230044) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 9150666047623862812768) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 127556167499880) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 8855139796094808195088) (lf 846774593728774194) (lf 6107144219)) (node (lf 614467) (lf 11677368366) (lf 614467) (lf 614467)) (node (lf 8657838173) (lf 990868890211549196) (lf 8657838173) (lf 8657838173)) (node (lf 8657969217) (lf 8560172030501967134728) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 9298239956233342550032) (lf 1098981670956924988) (lf 8191210140627507527822)) (node (lf 100949364644900102929465414) (lf 1080980466318344244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117024664621465828) (lf 1004410480452206634) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 8560199054298754662412) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 828743699055116308) (lf 155659)) (node (lf 30239724216359) (lf 136347495235608) (lf 9003002007648207601732) (lf 30239724216359)) (node (lf 7583965263) (lf 1080966172667019322) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 120959097602096) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3449251) (lf 828753594659766310) (lf 5033517067)) (node (lf 133603213631667) (lf 85765396955164) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 131956428636256) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 107759388057668) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10403094675) (lf 13826023502) (lf 936849882931986480) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 963865983540641832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 860288693024784392) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 6272640657369000624136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 954842291477315600) (lf 7231970454783723536440) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 8265096203806836424750) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 6936804515414115024916) (lf 1409359877)) (node (lf 57728185999399) (lf 119852807651352) (lf 8117513262709334491216) (lf 57728185999399)) (node (lf 131955422773392) (lf 14630469696) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129722695729) (lf 1004418177570586674) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940485) (lf 107212852920344) (lf 8560136018197622521894) (lf 9731940485)) (node (lf 64325524299797) (lf 954848888547082268) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839052823) (lf 8855419053356566134862) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 1008923977362178134) (lf 945863679390810160) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 1008908577555300392) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983196) (lf 105012488142856) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007735) (lf 828737101985349640) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 1008885487811166224) (lf 909828287046959160) (lf 6936696433977169445004)) (node (lf 1053955576127045770) (lf 1116992771199516724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443580645) (lf 105014500917286) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 76973062094860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 9002857866071852417044) (lf 1006706695)) (node (lf 1053944579064422538) (lf 119852807749656) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361377491) (lf 1008923970718318656) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 882810542942093372) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 123158389325848) (lf 909820588183650346) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 1080949679992602652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 9298239993616737894484) (lf 8120967253) (lf 8120967253)) (node (lf 9445854497302812360888) (lf 1044950569250971730) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 954842291477086224) (lf 1098992666072973360) (lf 12282159239)) (node (lf 516143) (lf 1117005965339246632) (lf 516143) (lf 516143)) (node (lf 1135030266232471708) (lf 846753702135431180) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023615) (lf 7231952413996934955016) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 8265096187314162008080) (lf 7453376421863937851452) (lf 1319055)) (node (lf 7315628113) (lf 13825065012) (lf 7315628113) (lf 7315628113)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7453367388276404027404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3342691) (lf 936830093601931284) (lf 1122313)) (node (lf 35737416622121) (lf 1008919572671741976) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158341) (lf 138552290541646) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 891820491177246788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 1080971124630487086) (lf 8560199070791429079082) (lf 114908697059465)) (node (lf 66524816023605) (lf 8043735265026314502172) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 105013293342740) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 134153237332076) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 9664004112) (lf 7674728338052042227762) (lf 12550643867)) (node (lf 1663171) (lf 819750793988456494) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 1044957718492545036) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 7674755336560062316552) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 837755296490422296) (lf 7674755369545411149892) (lf 6509830173)) (node (lf 131405666967755) (lf 1008926169741606964) (lf 131405666967755) (lf 131405666967755)) (node (lf 136355549880548) (lf 1098971775352168490) (lf 136355549880548) (lf 136355549880548)) (node (lf 3309875) (lf 936825695555420172) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 909808493555744788) (lf 1138821)) (node (lf 100617059360903) (lf 11677319192) (lf 8560199086184591867974) (lf 100617059360903)) (node (lf 62127843434513) (lf 136351925076026) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 12818677808) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3391869) (lf 936839987327270950) (lf 13624254603)) (node (lf 133053122240658) (lf 954848888546983964) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510330671253) (lf 138554572243056) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 14631329882) (lf 101162317971504) (lf 14161207443)) (node (lf 102816351084699) (lf 102258474123304) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 882780300131205128) (lf 6241869853) (lf 6241869853)) (node (lf 141304224522429) (lf 7231871349203642138632) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 819734301314039824) (lf 846777892263657528) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 8855401021365870575662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892547) (lf 1004413777510744084) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 9002677717688710758412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 7674674278363839266836) (lf 4630683653)) (node (lf 57727649128457) (lf 138546787024920) (lf 9003056058540317540434) (lf 57727649128457)) (node (lf 50033618231379) (lf 16912449600) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 1098983324385181746) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3154255887) (lf 13086654488) (lf 882796793678037030) (lf 3154255887)) (node (lf 1499191) (lf 1134992876326256668) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9150593980134220103758) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131065) (lf 1044957722653294666) (lf 8121131065) (lf 8121131065))) (node (node (lf 85771907383428) (lf 1008926169741606947) (lf 1098986069003108400) (lf 85771907383428)) (node (lf 68723839311925) (lf 123151745286184) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 666609717040283660) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 909801896485978120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 113259361976336) (lf 8560280143281303289912) (lf 8117414155484147122316)) (node (lf 6241787979) (lf 1008908577555300404) (lf 6241787979) (lf 6241787979)) (node (lf 2007269) (lf 860288695038050342) (lf 2007269) (lf 2007269)) (node (lf 3490073) (lf 6936804511016068513804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 8117450179329202356244) (lf 4764917767)) (node (lf 12617859212) (lf 138546787123224) (lf 12617859212) (lf 12617859212)) (node (lf 8043744303020015894674) (lf 1135026961187029056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 909832140706365500) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 963877533110681628) (lf 1098971775351783466) (lf 44531361898509)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956272724) (lf 9298167937122211463254) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410180968632) (lf 1099000918718709842) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677910037) (lf 6420169578360718196752) (lf 120953527566384) (lf 1677910037)) (node (lf 35738222010417) (lf 1117009263874179112) (lf 35738222010417) (lf 35738222010417)) (node (lf 778327) (lf 1004410478438940684) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 828737105475076104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 8265105194513416765456) (lf 8560199080687033729084) (lf 1269903)) (node (lf 6241689613) (lf 15033172020) (lf 6241689613) (lf 6241689613)) (node (lf 66527500754985) (lf 1098969576328912934) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326247) (lf 8560172032700990390284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 945837292856688660) (lf 9740061023700435124228)) (node (lf 62126769446959) (lf 1117009263874179096) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852499029) (lf 131955623329876) (lf 7852499029) (lf 7852499029)) (node (lf 112434528969722038816768052) (lf 909834883244310596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 114909770817673) (lf 13087719478) (lf 1098971775352274986) (lf 114909770817673)) (node (lf 35737953443865) (lf 9298113862040845713436) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 122609640030271) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 630578717843881992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 783705503489703952) (lf 882803390747803698) (lf 12550627467)) (node (lf 125358554259650) (lf 11677466670) (lf 125358554259650) (lf 125358554259650)) (node (lf 9445746397716005126304) (lf 1099000914021089292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1157563659344281824) (lf 936823496532164616) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 4362346513) (lf 1008892084880637976) (lf 909834884116725828) (lf 4362346513)) (node (lf 131405666967695) (lf 12214337590) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 105015708942384) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 990868891083964428) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1044916484390125588) (lf 1204359)) (node (lf 126456052433063) (lf 1116988373152940056) (lf 936859780415881290) (lf 126456052433063)) (node (lf 62128917192721) (lf 9298113878533520130106) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 134155384815664) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 3383707) (lf 7231925408891845099558) (lf 1155085)) (node (lf 31339638579221) (lf 783712101364776988) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 8265096221399022469198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 1004423676470984774) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 16913031292) (lf 936852081955274800) (lf 1220629)) (node (lf 9224227824150620029098) (lf 131948911951912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 909801897895477256) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345000124) (lf 8560036922513145774088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223348365) (lf 102264245534736) (lf 7748515317645549535288) (lf 88521223348365)) (node (lf 6107553867) (lf 8855446057362144362542) (lf 6107553867) (lf 6107553867)) (node (lf 1089999768121016514) (lf 1004423673115541524) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3375377) (lf 7453250294686092181516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 828743702544842772) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 1116992771199516696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102157552558725185994768402) (lf 1008919572671742016) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 1004410481391730744) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301985295) (lf 4496818200) (lf 8560226090190170095654) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 102265050841116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 8265105231896812109908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 1099000918181838922) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954848892909928580) (lf 1135030264486920288) (lf 990902974870536240) (lf 954848892909928580)) (node (lf 12685107357) (lf 13825065000) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 765688908842614796) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105567) (lf 1044909887320358920) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 123154966773776) (lf 1098979471933669432) (lf 778273)) (node (lf 7315480645) (lf 113254932676660) (lf 7315480645) (lf 7315480645)) (node (lf 7047274535) (lf 882796792805621798) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 8117396131735627300876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 891794097328144404) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 14630469656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1117024657037197376) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 990896933999181884) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 1116999920441557020) (lf 801734199408476202) (lf 44533509398537)) (node (lf 35737953558569) (lf 136349911810076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 8855446081551400173658) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 122610311331932) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825410057) (lf 85771570872336) (lf 134148204101680) (lf 3825410057)) (node (lf 96718788228421268288176160) (lf 1117024657037197352) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 846751503984590856) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 8855446040869469945872) (lf 936852083834486844) (lf 1564823)) (node (lf 1695823) (lf 954876376337989684) (lf 1695823) (lf 1695823)) (node (lf 13282196222757368004648) (lf 1004400584847409194) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 891789699281633292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 1044916484659019796) (lf 79174032212100)) (node (lf 62125695639569) (lf 1080981565829988376) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433429) (lf 123159664394326) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320661) (lf 945863680263340100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936836693155233932) (lf 963877535123947578) (lf 936846584397054000) (lf 936836693155233932)) (node (lf 1515702) (lf 8855419025868775440412) (lf 1515702) (lf 1515702)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 666607514862911496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 7822203192758487072784) (lf 9002920932959310135346) (lf 1286173)) (node (lf 1026937276495052932) (lf 1116988373153087534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 105013292957716) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9003001974662858768392) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 3489988632) (lf 936856481880997956) (lf 15100813469)) (node (lf 131405532684431) (lf 123157516910646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 107764957872176) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 6936723450620822208532) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 765693307761541140) (lf 155653)) (node (lf 1876101) (lf 117653515862040) (lf 9002956971651933814852) (lf 1876101)) (node (lf 8781650092016033906830) (lf 954865381221597242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 114355585286192) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3277173) (lf 8560054953404329705510) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 1117024657037197336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785989) (lf 131956025983066) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 1044942872669577284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570207763) (lf 116553870237760) (lf 882806686598234160) (lf 5570207763)) (node (lf 2031801) (lf 837765192095219752) (lf 2031801) (lf 2031801)) (node (lf 6510321755) (lf 105012487651336) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 8559955857719852957704) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 837748699420852240) (lf 9003001997752602951730) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 123156980039726) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 106994141370981130044981282) (lf 1004403881905946644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 6789068428839538032652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 873778601320824964) (lf 3293511) (lf 7231925398996240449556) (lf 873778601320824964)) (node (lf 26940786663433) (lf 113254932578328) (lf 1044946171472969802) (lf 26940786663433)) (node (lf 132506252353681) (lf 13825065024) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 882803389875388466) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 8117396146029278461990) (lf 9731940491)) (node (lf 33538930286613) (lf 85766202359836) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1099000917913403462) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 1008922877850550356) (lf 1098981670956531760) (lf 83418980732527781374738436)) (node (lf 35738222026805) (lf 102258876825640) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241820701) (lf 990866691188293640) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 8560054936911655288840) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 954842291477413904) (lf 7674755362948341383224) (lf 121506572181645)) (node (lf 129207314768011) (lf 837769590141796404) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 936825693676109836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 8117414150532183326740) (lf 13221666949)) (node (lf 15772016811) (lf 113254932676632) (lf 15772016811) (lf 15772016811)) (node (lf 133605092925651) (lf 1117009263874179136) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663492304) (lf 101162318291000) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 11745222795) (lf 116561319460888) (lf 1098969576329019430) (lf 11745222795)) (node (lf 135802102669479) (lf 10469507100) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967255) (lf 8855446078252865290324) (lf 8120967255) (lf 8120967255)) (node (lf 136905641238713) (lf 122609506025552) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 819734300642705424) (lf 990906273405468720) (lf 5838921751)) (node (lf 532543) (lf 16107044904) (lf 532543) (lf 532543)) (node (lf 9298167940976811344028) (lf 1004400582834143244) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056383) (lf 801715507710803976) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 8043708236831480463376) (lf 8117450201319434911804) (lf 86441664369572614215221262)) (node (lf 6241787973) (lf 131948912050228) (lf 6241787973) (lf 6241787973)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 7748479264659274694668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 909808495837659156) (lf 13355901063)) (node (lf 1071961176664260774) (lf 954876376337989656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 123159127523406) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 122608163848252) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 107214061174830) (lf 8560172049193664806954) (lf 82209907429036952849055752)) (node (lf 66524279136281) (lf 8265069172313467502620) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 9298240000213807661152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 127550597431391) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 9297861653864642740240) (lf 9002857882564526833714) (lf 6107389979)) (node (lf 680003) (lf 954858784151732270) (lf 680003) (lf 680003)) (node (lf 6510321697) (lf 1004423672578670604) (lf 6510321697) (lf 6510321697)) (node (lf 8657838145) (lf 882780301003620360) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830105) (lf 85764591550488) (lf 7453376426261984362564) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 1135023662652096564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957033582820) (lf 990896932791222314) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211569) (lf 909804097791148044) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 846758097833033748) (lf 286739)) (node (lf 88858040197222780681601030) (lf 138546786926616) (lf 1044942872938086468) (lf 88858040197222780681601030)) (node (lf 5436465169) (lf 116560715481146) (lf 5436465169) (lf 5436465169)) (node (lf 7584210991) (lf 122610311200816) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3539321) (lf 846767993437683750) (lf 9597722763)) (node (lf 133602945163411) (lf 837755296490520604) (lf 133602945163411) (lf 133602945163411)) (node (lf 117112149942421) (lf 136354475212896) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 122608700719172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013707411) (lf 14228676692) (lf 945857082320945200) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1008901980485435432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1004403881100640264) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067049149) (lf 747672308155727880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280076) (lf 963849490866274320) (lf 7453331383668640809016) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 8855392014166615818286) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876163) (lf 891794096455729172) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 57727112241161) (lf 123151745187864) (lf 990906274479308880) (lf 57727112241161)) (node (lf 1080987069898670224) (lf 15033172032) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722499121) (lf 990896933328093234) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537279629) (lf 107214061027352) (lf 846767996659007526) (lf 10537279629)) (node (lf 11363716799950966136882) (lf 981870486713958428) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 9150566958536455831630) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 990902975072010314) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371656237060) (lf 1117010363385823267) (lf 990899676335603760) (lf 83418980840616371656237060)) (node (lf 68723570860085) (lf 1080966172666970152) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 74774039224328) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007727) (lf 846751500763267080) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 1080943082922835984) (lf 8117504242315940200504) (lf 8117288054694580748428)) (node (lf 1053962173196812426) (lf 12482723892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638241477) (lf 122606686961702) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 1098955282677366796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 7453367392674450538516) (lf 1543577607)) (node (lf 1548459) (lf 123151745286168) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 1080981565829988416) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896979) (lf 882808887433527356) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892968591) (lf 136352529055768) (lf 936842186350526506) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 1134992876326354972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 8265123247394833252438) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315284664) (lf 115455969452114) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 963849490866044944) (lf 115455969345584) (lf 14429642887)) (node (lf 1564859) (lf 963886874261880872) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 1004406080392364044) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 7453313342881852227592) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 8855391997673941401616) (lf 7674755365147364638780) (lf 1564833)) (node (lf 6241787917) (lf 14227767348) (lf 6241787917) (lf 6241787917)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 7674728317161321299980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 9002947938064399990804) (lf 22541666230281)) (node (lf 26941189333009) (lf 963886874261880856) (lf 26941189333009) (lf 26941189333009)) (node (lf 46734814781461) (lf 117661971955796) (lf 46734814781461) (lf 46734814781461)) (node (lf 64328208916533) (lf 891820484734795844) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88520417976457) (lf 117660831105076) (lf 909820590465564714) (lf 88520417976457)) (node (lf 31339638497305) (lf 8265096193911231774748) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439131) (lf 122606687084582) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 134148204101727) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 954842291477217296) (lf 7748515314347014651954) (lf 14698127515)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 76973062479884) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018097) (lf 8560199052099731406856) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214797329) (lf 85766202163224) (lf 7748542345840383574084) (lf 2214797329)) (node (lf 114912858300559) (lf 1080983764853276724) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 9002947933666353479692) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 936830091722620948) (lf 1204357)) (node (lf 127005875364007) (lf 963865983540641816) (lf 909835983628353606) (lf 127005875364007)) (node (lf 7584096337) (lf 138550948364346) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 14966161456) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3416479) (lf 91266713255974) (lf 13624270987)) (node (lf 133053390676114) (lf 1008892084880736284) (lf 133053390676114) (lf 133053390676114)) (node (lf 134705007206549) (lf 138555109113976) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 945864779774967878) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 15033983072) (lf 1098979471933243440) (lf 12013756563)) (node (lf 138001260109995) (lf 4295393320) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 1004410478170505224) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 7453232278088559411208) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 7822239221555506102288) (lf 9002857885863061717048) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 9150548926545760272430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 936830092729516052) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 747674507178983436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 7748461254658811691028) (lf 9463472261)) (node (lf 57728185999369) (lf 100059853537304) (lf 1098993765584830546) (lf 57728185999369)) (node (lf 63227757764691) (lf 954876376337989696) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991730552880) (lf 1099000916571226162) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301739535) (lf 107214597963800) (lf 891803992932794406) (lf 5301739535)) (node (lf 31339772796967) (lf 7822239228152575868956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 9298167932724164952142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 111057922941002) (lf 8658034793) (lf 8658034793))) (node (node (lf 954848892909928580) (lf 1008926176385433690) (lf 936857579513495600) (lf 954848892909928580)) (node (lf 68723839311901) (lf 131948912050216) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 1004384090159480844) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 936823494652854280) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 116557896908816) (lf 990893080339775544) (lf 8117414157133615890572)) (node (lf 7315529803) (lf 1080966172666970164) (lf 7315529803) (lf 7315529803)) (node (lf 1876165) (lf 1004403883113906214) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 7231952416195958210572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8560172037099036901396) (lf 4765048839)) (node (lf 1433647) (lf 13825064984) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 1080987063388209216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 1004413780195098684) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 1008913529384468508) (lf 6789203553321033809962) (lf 26939175837705)) (node (lf 31339772813353) (lf 119857237147676) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054145634328) (lf 9150666042126304673878) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056315) (lf 1044956072647655516) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 702640710196887568) (lf 1098999263142838320) (lf 31337759285257)) (node (lf 96716463925156082222497824) (lf 1135023662652096552) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778319) (lf 891789698409218060) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7674692286165279014920) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 8855401004873196158992) (lf 909830486070214716) (lf 1564827)) (node (lf 7315431437) (lf 16107044916) (lf 7315431437) (lf 7315431437)) (node (lf 66528037642281) (lf 1099000915765919782) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 882782500026875916) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 9002956945263654748180) (lf 9740061028098481635332)) (node (lf 62125695688721) (lf 1135023662652096536) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820693) (lf 136353669906516) (lf 6241820693) (lf 6241820693)) (node (lf 112434676543674628493180980) (lf 1004413780731969604) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 720655664502898824) (lf 1008913531129298998) (lf 828760191729549360) (lf 720655664502898824)) (node (lf 66524816023593) (lf 8265105201110486532124) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 12818677855) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 8559919828922833928200) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 6715398548333900709904) (lf 9002893911361545863218) (lf 14698111115)) (node (lf 116561454579844) (lf 954858784151830574) (lf 116561454579844) (lf 116561454579844)) (node (lf 1153045214564843680) (lf 860278798225293332) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 945830695786921992) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 1080949679992307736) (lf 9002920942854914785348) (lf 6509830161)) (node (lf 131405532717255) (lf 1080963973643763766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 122607894986800) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 1098955282677858316) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 81371108605972) (lf 1597575)) (node (lf 126455515504774) (lf 100059182432280) (lf 8560235117180634153034) (lf 126455515504774)) (node (lf 12396716473473078771728) (lf 8265123232001670463546) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911055) (lf 860288695843356722) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957195) (lf 3506559) (lf 8560090982201348735014) (lf 1140957195)) (node (lf 64325255864371) (lf 95667980976156) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 8855392031758801862734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 1008919579315667022) (lf 945859281344233520) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 138546787024936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402717) (lf 936823495659749384) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606779068) (lf 747672312182259720) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682645) (lf 7822257235954015617040) (lf 8117450199120411656248) (lf 121506840682645)) (node (lf 50033081278475) (lf 9150593962542034059310) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 828739301008605196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 9002839851673342902292) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 102258876825624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 963886874261880896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 1004411580903374904) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956875) (lf 13086752792) (lf 936839989206581286) (lf 9731956875)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8855401042256591503444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 945870277333106768) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702747780) (lf 1135043458626453624) (lf 1044946171204288560) (lf 116558702747780)) (node (lf 16980091067) (lf 14227767336) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 1004396184787566604) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 74774038839304) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 131951059927056) (lf 7305793462074738245692) (lf 221207)) (node (lf 5033730061) (lf 116553870213172) (lf 5033730061) (lf 5033730061)) (node (lf 6912794663) (lf 1004410480183771174) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 828739304498331660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 96218744414351) (lf 15033171992) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 1135039055815114816) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 990895278490615868) (lf 16577880243) (lf 16577880243))) (node (node (lf 82208726765350394861289480) (lf 107214061027368) (lf 7453313361573549899818) (lf 82208726765350394861289480)) (node (lf 35737953558553) (lf 138548935098396) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 1098999268176199772) (lf 8255332443) (lf 8255332443))) (node (node (lf 84626873552489231146975240) (lf 7600761199080276983824) (lf 6936804531906789441586) (lf 84626873552489231146975240)) (node (lf 96718788228421268019740704) (lf 1135039055815114792) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1827023) (lf 936825694683004940) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7674728314962298044424) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 9150593946049359642640) (lf 990895279363031100) (lf 1826967)) (node (lf 61028331806791) (lf 963883575726948404) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905372803303) (lf 1004406082405629994) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 7674755338759085572108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9195012228) (lf 3457393) (lf 9003056024455457079316) (lf 9195012228)) (node (lf 62126769446929) (lf 1117010363385823256) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045637) (lf 131955757547606) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 1004418178778546244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936836693155233928) (lf 1008913531397734458) (lf 1044932977064558640) (lf 936836693155233928)) (node (lf 16644513974) (lf 9298140883638609985564) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 6789068426640514777096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 7895990169053459496976) (lf 8117504239017405317170) (lf 33537051025429)) (node (lf 1630279) (lf 1135002771931004974) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 122605479002132) (lf 827427) (lf 827427)) (node (lf 3260675) (lf 1044909887589253128) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 100059182333976) (lf 9002947964452679057476) (lf 15100813457)) (node (lf 8781650092566125297862) (lf 8265105215404137693238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 122608700391472) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 8560036929110215540756) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 9002776801278559600660) (lf 90119)) (node (lf 1867908) (lf 123151745089560) (lf 8560280149878373056580) (lf 1867908)) (node (lf 1712209) (lf 981886979388473402) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 122609505796144) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3309941) (lf 765703203366191142) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 1135043453861691416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206611) (lf 136354072559706) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 1044957722250641476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570453523) (lf 131954482479168) (lf 891813885987192880) (lf 5570453523)) (node (lf 1531963) (lf 11677319208) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 122604673695752) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 666607518889443336) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 79169132593168) (lf 9003056040948131495986) (lf 85835946946058649289785356)) (node (lf 12027736550504384708614) (lf 131953073193006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 1004406080929234964) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 6936642381429482881036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7748434233061047418900) (lf 1089541)) (node (lf 57727649128487) (lf 116553870114840) (lf 9003056054142271029322) (lf 57727649128487)) (node (lf 131956429430990) (lf 14227767360) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946225) (lf 1004410480989077554) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537246859) (lf 85764256006168) (lf 8560118003799113007142) (lf 10537246859)) (node (lf 64325524332597) (lf 10469408796) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 9150548944137946316878) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 936859779543466058) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237074) (lf 1117009268907638868) (lf 909834881834975280) (lf 83418980840616371656237074)) (node (lf 35738222026781) (lf 12482723880) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 1004423672310235144) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 765686710691774472) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 963849490866372624) (lf 8117477220718175928376) (lf 121508719730837)) (node (lf 1053962173398212802) (lf 100059853537332) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 990868890009862156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3359067) (lf 8560136008302017871892) (lf 1613957)) (node (lf 12550758539) (lf 116553870213144) (lf 12550758539) (lf 12550758539)) (node (lf 118211795902611) (lf 1135023662652096576) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 122607895412792) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 117660831105048) (lf 828755793683021866) (lf 13892706443)) (node (lf 135801968320663) (lf 954848888547180572) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 9150593983432754987092) (lf 6510272537) (lf 6510272537)) (node (lf 141303956185273) (lf 1098992666073096272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 79169132363792) (lf 1044949469739221040) (lf 12282159251)) (node (lf 516155) (lf 16643981352) (lf 516155) (lf 516155)) (node (lf 1135030266232520860) (lf 860288693293219852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 9002812823478508863496) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 9150512881256066826256) (lf 8560172059089269456956) (lf 1319067)) (node (lf 7315529797) (lf 136347495432244) (lf 7315529797) (lf 7315529797)) (node (lf 16040911047) (lf 990883183862710310) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 846753703007846412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 9002920916466635718676) (lf 13356032135)) (node (lf 1071961176664260750) (lf 963883575726948376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 131955220676686) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1098983325056270396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 13087653934) (lf 882798992701292586) (lf 79724190736521)) (node (lf 35737953542185) (lf 8855364982673246896156) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 9298276037806919712880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 127558314983528) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 783705503087001616) (lf 7305793456577180106802) (lf 10537361555)) (node (lf 1614019) (lf 1080959575597154350) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095471648) (lf 1044940126306500620) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 9002893888271801679880) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 783712100156669976) (lf 7674737355146901635140) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 981902372551442484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355080093924) (lf 122606955888682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162419) (lf 9002920912068589207564) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 882786895388868628) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 95661001654296) (lf 9003056050843736145988) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 123157785346106) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 127550328922160) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3187075) (lf 882796790993518630) (lf 10403029131)) (node (lf 102266796662930) (lf 85766202261532) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470319253) (lf 138553498501216) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 1098986069003329604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161191059) (lf 14362001443) (lf 990893079265738800) (lf 14161191059)) (node (lf 103916399648939) (lf 1116988373152940072) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 1004406080123928584) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 6789149491433807593480) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 1080943082922737680) (lf 8117414170323392626744) (lf 85837127663780156267462668)) (node (lf 1035945575865442498) (lf 9298113871936450363438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 8117234002149041668108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 7305739396888977145876) (lf 1409392645)) (node (lf 31339370061833) (lf 131948911951896) (lf 1098992666073202768) (lf 31339370061833)) (node (lf 131956429430928) (lf 16107044928) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129454063665) (lf 97863783407666) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246853) (lf 3489947672) (lf 7674728331454972461094) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 1008892084880834588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298140911126400680014) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 1004423676739420234) (lf 8121131113) (lf 8121131113))) (node (node (lf 117108525670547) (lf 1117010368419266646) (lf 1044942872669356080) (lf 117108525670547)) (node (lf 68723570860061) (lf 524328) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1098953083654496264) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 882780298319101960) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 1116971880478670864) (lf 936849884811231288) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 927843783054671924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908965) (lf 860285396503117862) (lf 1908965) (lf 1908965)) (node (lf 3326229) (lf 801717706734059532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 7674728321559367811092) (lf 2617319431)) (node (lf 1400973) (lf 131948912050200) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 1117010363385823296) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332435) (lf 1004410481660166204) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 138551552344088) (lf 1044928579018031146) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 113260167282716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 8855446079352376918102) (lf 8120868889) (lf 8120868889)) (node (lf 1121531563521933496) (lf 122609640243282) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429905047) (lf 1008885487810838544) (lf 1098993765584617520) (lf 14429905047)) (node (lf 1564855) (lf 1008922871206674472) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 882810539720867852) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 8117396129536604045320) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 9150539902853831098384) (lf 7748542341442337062972) (lf 1826977)) (node (lf 7315529741) (lf 14362001460) (lf 7315529741) (lf 7315529741)) (node (lf 15503777959) (lf 122606687453222) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 7748515293456293724172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 8117513229723985657876) (lf 79790579942186610048679940)) (node (lf 62125695688745) (lf 1008922871206674456) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 119860995244116) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 1004411581708681284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697043081) (lf 123158389325876) (lf 9002920928561263624234) (lf 114908697043081)) (node (lf 66524279119913) (lf 8855392004271011168284) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139083) (lf 105015977697340) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 134155384815724) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1116971880478474256) (lf 8117450195821876772914) (lf 12550627475)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 122604942622732) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018081) (lf 909801898767892488) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346521) (lf 10469212184) (lf 8117477227315245695044) (lf 4362346521)) (node (lf 131405666967751) (lf 1080987063388209204) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742795) (lf 105015306240048) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 945832894810177548) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 945837291111579668) (lf 1597573)) (node (lf 127005338427527) (lf 1008901980485435416) (lf 8117504252211544850506) (lf 127005338427527)) (node (lf 6510223377) (lf 8265096210403906191418) (lf 6510223377) (lf 6510223377)) (node (lf 16175194287) (lf 134153237332016) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 3539325) (lf 1098969576328527910) (lf 13624369291)) (node (lf 1089973376620322962) (lf 1080949679992406044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470204565) (lf 7896161339924160348238) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 1004418178912763974) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 16107724912) (lf 882808885621522480) (lf 14161240211)) (node (lf 138001260109979) (lf 426024) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321749) (lf 891787499385962504) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975708) (lf 7748380183268449107976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230797) (lf 8855256889685120040976) (lf 7453367412465659838520) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 8265123225404600696878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 945837291984273428) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 8560036924712169029644) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 8117396136133673811988) (lf 10000343173)) (node (lf 89464347826477860678582280) (lf 12214255640) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 63228026200147) (lf 963883575726948416) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192074449) (lf 860290895269298232) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301723147) (lf 107214866432024) (lf 8560199068592405823526) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 9150666037728258162766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 122609103372362) (lf 8121032761) (lf 8121032761))) (node (node (lf 116558702747794) (lf 1117012567442522202) (lf 108858899480624) (lf 116558702747794)) (node (lf 68723570810909) (lf 136347495432232) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 747674510333100044) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 945830694041813000) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 117657408552976) (lf 9003002001051137835064) (lf 270363)) (node (lf 5436432397) (lf 1135009369000722484) (lf 5436432397) (lf 5436432397)) (node (lf 1892455) (lf 1004406082137194534) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7453313345080875483148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 882786898073387028) (lf 9597689991)) (node (lf 26941189349415) (lf 14227767320) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206032956583854226) (lf 1117015860944044096) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 936852082962071612) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 1080949679992365084) (lf 7231925411090868355114) (lf 44531361882121)) (node (lf 31339772813337) (lf 123155772080156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248285167640) (lf 9298239994716249522262) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389615731) (lf 1044956066809110620) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893641) (lf 6862891436130552741904) (lf 127550597431344) (lf 1677893641)) (node (lf 96718788228421268288241712) (lf 1008923970718318632) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843423) (lf 1004411577950584844) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 8117414143935113560072) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 9150548910053085855760) (lf 8117504244514963456060) (lf 1826971)) (node (lf 7315628045) (lf 16643981364) (lf 7315628045) (lf 7315628045)) (node (lf 13282196226605860044900) (lf 105014769352746) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 9002893890470824935436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 990873289130475540) (lf 79174032212100)) (node (lf 35737416572945) (lf 981902372551442456) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433477) (lf 138552693194836) (lf 7852433477) (lf 7852433477)) (node (lf 112434676557187076642734132) (lf 936856487451033668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7674566190327676371080) (lf 1116999922186387510) (lf 846774590507466800) (lf 7674566190327676371080)) (node (lf 66524816023577) (lf 8855401011470265925660) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 630578720997998600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 630578721870413832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 783705504295010320) (lf 891810590002561074) (lf 14698373275)) (node (lf 125357547602052) (lf 963865983540789294) (lf 125357547602052) (lf 125357547602052)) (node (lf 843877) (lf 1004393986301149204) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8560280116893024223240) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 1134992876326060056) (lf 8117504248913009967172) (lf 6510092321)) (node (lf 113813078204559) (lf 1116992771199598646) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 105015977410608) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 747678905225494548) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1098959680723877908) (lf 1204363)) (node (lf 126456052375686) (lf 102258474123288) (lf 945866979670638666) (lf 126456052375686)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 1004403883919212594) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946296333) (lf 79168327147536) (lf 6936804525309719674918) (lf 1946296333)) (node (lf 33538661834773) (lf 8264925057125391384604) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 9298113889528636407886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 108858899685446) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 1117005970372755534) (lf 990895278289027120) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 100059853537320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321693) (lf 945830694914506760) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 9002758780282980319240) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506840682637) (lf 9297996761853464100880) (lf 8560172056890246201400) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 9298167915131978907694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726437) (lf 105013293449236) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 846753699786522636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155205) (lf 3342675) (lf 7231970434992514236436) (lf 1155205)) (node (lf 10994736881380117200906) (lf 12482723864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 981901273039798336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124957392) (lf 1004413779926663224) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9731956871) (lf 286744) (lf 8560280133385698639910) (lf 9731956871)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 9150548947436481200212) (lf 6510272597) (lf 6510272597)) (node (lf 136905775456441) (lf 990906273606893648) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 702640708586242064) (lf 111057922768944) (lf 1237015)) (node (lf 139100906021021) (lf 14362001448) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 105012756086796) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 1098953083654111240) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 136349106503696) (lf 7453367414664683094076) (lf 221199)) (node (lf 7315628107) (lf 117653516058676) (lf 7315628107) (lf 7315628107)) (node (lf 16040927463) (lf 1004411579695415334) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 7231970430594467725324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 7748542319452104507412) (lf 11208351879)) (node (lf 131403384971431) (lf 16107044888) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 116562057658446) (lf 5704933445) (lf 5704933445)) (node (lf 16846315731) (lf 1004423675799896124) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429028706310520840) (lf 13086752808) (lf 7453331375972059414570) (lf 82209907429028706310520840)) (node (lf 66524816023607) (lf 7822347314543632957468) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978123) (lf 9298239996915272777818) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 1098999263142862940) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 7822122127965194256400) (lf 7231952437086679138354) (lf 1269787)) (node (lf 565315) (lf 819750793317351470) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 945832893937762316) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7748515291257270468616) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 9298167898639304491024) (lf 9003002003250161090620) (lf 1564815)) (node (lf 61028197556295) (lf 981901273039798324) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803301) (lf 882810541734133802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 7748542315054057996300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9664798854) (lf 3482023) (lf 1098959680724369428) (lf 9664798854)) (node (lf 11216124826914795094032) (lf 1008926169741606936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995510293) (lf 136353804124246) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 990899676537126980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155217544) (lf 1116999922454822970) (lf 97863783039024) (lf 936836693155217544)) (node (lf 16644513974) (lf 8855446047466539712540) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 747672311309844488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 6936642379230459625480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 8264925050528321617936) (lf 9002947954557074407474) (lf 33537050976269)) (node (lf 47834057990151) (lf 113261375242286) (lf 47834057990151) (lf 47834057990151)) (node (lf 876647) (lf 801722103908155412) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 9003056017858387312648) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 4295295000) (lf 8117513256112264724548) (lf 319523)) (node (lf 8191291231262545068174) (lf 9298167919530025418806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126030764498567338) (lf 122608834625584) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440955) (lf 747678909252026388) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 801722100888240148) (lf 155655)) (node (lf 1368103) (lf 131948911853592) (lf 990899677409542212) (lf 1368103)) (node (lf 6510223439) (lf 1008908577555349562) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 122609640030256) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3252619) (lf 801731996492890150) (lf 2885804043)) (node (lf 102816619585683) (lf 783712100156768284) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 138553095848026) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 107764958199876) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 136352529055808) (lf 909828284765110320) (lf 10134659219)) (node (lf 33539064487979) (lf 954858784151683112) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1004400582565707784) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 9002677715489687502856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 9664102416) (lf 1098976173398786098) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 138550143057966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 882786897200971796) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3195211) (lf 9002812830075578630164) (lf 872488965)) (node (lf 31338833174537) (lf 117653515960344) (lf 1098989367538319434) (lf 31338833174537)) (node (lf 123159329751184) (lf 14362001472) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722695761) (lf 1004411580500721714) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720901) (lf 85766403489816) (lf 828753598149492774) (lf 86321394720901)) (node (lf 64325255864341) (lf 927827290380206108) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 9298122896727891165262) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 1004417079669555274) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 981902379597906006) (lf 936856480001851440) (lf 83418980840614172431630340)) (node (lf 68723839311931) (lf 954865381221548072) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369885) (lf 1044909887320743944) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 801715503818473480) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 981863889644290064) (lf 8560199078488010473528) (lf 121508719730829)) (node (lf 981897982089117834) (lf 954863182198259764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 1044912086343614476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3391835) (lf 846758101054357524) (lf 1105927)) (node (lf 15772115115) (lf 117653516058648) (lf 15772115115) (lf 15772115115)) (node (lf 133605361361107) (lf 981902372551442496) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1099000916973879352) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 119859854393368) (lf 882798990016774186) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1008892084880932892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 9298167936022699835476) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284712) (lf 990907373118521426) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 9663873040) (lf 114356457701424) (lf 14429642899)) (node (lf 516151) (lf 16912449576) (lf 516151) (lf 516151)) (node (lf 1135028616763703452) (lf 1004403881369075724) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023647) (lf 6936804508817045258248) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 7896161305839299887120) (lf 882808888305942588) (lf 1319063)) (node (lf 5436383245) (lf 138546787123252) (lf 5436383245) (lf 5436383245)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 8560226080294565445652) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 981897974504865816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 136353267253326) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867061) (lf 1099000917242314812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 1008913530592428078) (lf 7674755355251759988778) (lf 114908697059469)) (node (lf 35737953542169) (lf 7896161312436369653788) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 122604673818632) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1099005860212703327) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 79168327188496) (lf 7453367409167124955186) (lf 10537361547)) (node (lf 1630403) (lf 1135002771930906670) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 1044912086343999500) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050865) (lf 891787500258377736) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 85765396856856) (lf 891820485607211076) (lf 4362346525)) (node (lf 114912858300615) (lf 1008923970718318644) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355549880550) (lf 1098983323848310826) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227955) (lf 8117504218126684389388) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 891794094777827348) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 95661806960664) (lf 1098986069003436100) (lf 88859811120682653817520134)) (node (lf 53331750412305) (lf 131953878499386) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 7248273456) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3219847) (lf 891803990382477350) (lf 11476770955)) (node (lf 133053390700723) (lf 10469310492) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206597) (lf 136355548954736) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748884) (lf 1099000917779185732) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013723795) (lf 14362894422) (lf 1044936275599491120) (lf 12013723795)) (node (lf 103916399648923) (lf 100059182432296) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 882810539452432392) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719037) (lf 6936723444023752441864) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 1134986279256490000) (lf 8560136028093227171896) (lf 85837127663781805736230924)) (node (lf 963883583311200390) (lf 8265105211006091182126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 666609717912698892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 7453313349478921994260) (lf 4630618117)) (node (lf 57728186064937) (lf 136347495333912) (lf 9003002015344788996178) (lf 57728186064937)) (node (lf 1728595) (lf 16643981376) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 122607492759602) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 702640716170477700) (lf 4496719896) (lf 8560172046994641551398) (lf 702640716170477700)) (node (lf 11363716799950966136852) (lf 1080949679992504348) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116164759) (lf 8855446074954330406990) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 1044946177043005514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670533) (lf 1135024766928781398) (lf 107759387836464) (lf 117108525670533)) (node (lf 35738221977629) (lf 116553870213160) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890977949) (lf 1099000913752653832) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 891787497708060680) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 1134986279256588304) (lf 9002956965054864048184) (lf 8117414157133615939724)) (node (lf 5436432453) (lf 954865381221548084) (lf 5436432453) (lf 5436432453)) (node (lf 16443547845) (lf 1004400584578973734) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 9002812825677532119052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 1548429) (lf 136347495432216) (lf 1548429) (lf 1548429)) (node (lf 8929206034056162730178) (lf 1008926169741606976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 13087506460) (lf 93465736511530) (lf 1187857)) (node (lf 1515577) (lf 116558702215196) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 9150593984532266614870) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410315186360) (lf 1098993765584724050) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 1044956066809086000) (lf 963870385950048390)) (node (lf 1564847) (lf 1080980466318344232) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 8560117987306438590472) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 9298113855443775946768) (lf 8117477222917199183932) (lf 1269911)) (node (lf 7315628101) (lf 14630469684) (lf 7315628101) (lf 7315628101)) (node (lf 1908841) (lf 1098983323579875366) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 8117450174931155845132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 8560235087493820203028) (lf 9739988966106397196292)) (node (lf 35737416622097) (lf 1080980466318344216) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820741) (lf 123159530176596) (lf 6241820741) (lf 6241820741)) (node (lf 112434676557187077582258228) (lf 909834889686761540) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 114909770817677) (lf 107214598045750) (lf 8117504234619358806058) (lf 114909770817677)) (node (lf 66524279119897) (lf 9150539909450900865052) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733373595) (lf 107764958093380) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 6124949611188743929864) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1134986279256391696) (lf 8560172053591711318066) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 9297996778346138517550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214564941984) (lf 1098955282677751820) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 8117504215927661133832) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830169) (lf 954848888546885656) (lf 8560199085085080240196) (lf 6509830169)) (node (lf 114912858267791) (lf 1135039055815114804) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 122607492284464) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 9002956940865608237068) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 990873288056373268) (lf 1138823)) (node (lf 100067236438150) (lf 1080959575597105176) (lf 8560226109981379395658) (lf 100067236438150)) (node (lf 7583965201) (lf 9150539925943575281722) (lf 7583965201) (lf 7583965201)) (node (lf 16040943823) (lf 134148203995184) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3359103) (lf 6789203551122010554406) (lf 13624500363)) (node (lf 33538930286643) (lf 783712100559470620) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364932) (lf 8043735292514105196622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 16644595832) (lf 909830483788398640) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 116553870114856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057749) (lf 1004411577682149384) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 8117315064743311228936) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121508719730843) (lf 837748699823554576) (lf 7674728341350577111096) (lf 121508719730843)) (node (lf 1663051) (lf 9298140893534214635566) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 747674511205515276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122437) (lf 3162451) (lf 8560117993903508357140) (lf 1122437)) (node (lf 1400875) (lf 954863182198259736) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 981897974504865856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419314385) (lf 1004406083345154104) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301723143) (lf 4295254040) (lf 909818391442309158) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 837755296893321244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 9298276019115222040654) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 1098989367538212938) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116558232961156) (lf 1117015865977405536) (lf 936859778536783920) (lf 116558232961156)) (node (lf 11658900734477227950108) (lf 138546787123240) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103322218709) (lf 1004393985764278284) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105583) (lf 990866690986606600) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 119856431841296) (lf 1044936275868319800) (lf 270351)) (node (lf 6241738821) (lf 524340) (lf 6241738821) (lf 6241738821)) (node (lf 7047274567) (lf 882810541465698342) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 7674674273965792755724) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 14362001432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1135030259721961536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1004418178241675324) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 1080949679992627228) (lf 7453286339975785627690) (lf 44533509398541)) (node (lf 66524279136309) (lf 131951865233436) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956256280) (lf 9298276023513268551766) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389615707) (lf 120953527591004) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410069) (lf 702640711002193936) (lf 1099005860212703280) (lf 3825410069)) (node (lf 96718788228421268288241696) (lf 1135030259721961512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 8560136001704948105224) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 9298122862643030704144) (lf 8560226102284798001212) (lf 1237135)) (node (lf 12249124504285399777292) (lf 16912449588) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 13282160193960349040680) (lf 122606955397162) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 7453376395475658784780) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79174032212100) (lf 3260781) (lf 9003001981259928535060) (lf 79174032212100)) (node (lf 62126769446953) (lf 1008923970718318616) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704818709) (lf 119861129461846) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028083) (lf 936856481008582724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936828446616682632) (lf 13087752250) (lf 882803388063301680) (lf 936828446616682632)) (node (lf 66524279021593) (lf 8265123215508996046876) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 6124985639985762959368) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 95667175669776) (lf 8560199075189475590194) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 1008901980485582894) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 990866692060708872) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 95660598951960) (lf 8560226106682844512324) (lf 10805813393)) (node (lf 131405532717199) (lf 116560447045686) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 122608163455024) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 6789149498030877360148) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 6789203541226405904404) (lf 1597579)) (node (lf 1035927981531652230) (lf 4295393304) (lf 8560280153176907939914) (lf 1035927981531652230)) (node (lf 123709085573265) (lf 9298167921729048674362) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 1004406082942500914) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 7231952430489609371686) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 8855220867485170778140) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 8043744299713359953998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 122608834936902) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 963886881576763476) (lf 1044938474622779440) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 12214255656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 1004418174752014344) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609204125884) (lf 765686706665242632) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719763613) (lf 9664200720) (lf 882806689282687032) (lf 121508719763613)) (node (lf 129207314800843) (lf 9150666020136072118318) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852597349) (lf 81371108990996) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 882782497342357516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 7453331363877431509012) (lf 13221601413)) (node (lf 12550791339) (lf 954865381221548056) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222074355730) (lf 1008922871206674496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541456) (lf 1004418177973239864) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745239183) (lf 1597464) (lf 1044926380263669798) (lf 11745239183)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 8265123246295321624660) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 1004423677142073424) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 79167521751056) (lf 1098989367538040880) (lf 3691192343)) (node (lf 16980091037) (lf 14630469672) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 122604942131212) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 7231925392399170682888) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 138548129792016) (lf 7674728343549600366652) (lf 778267)) (node (lf 6241738765) (lf 119852807749684) (lf 6241738765) (lf 6241738765)) (node (lf 16577798375) (lf 1004413778718703654) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 7305757406889440149516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8117477200926966628372) (lf 13355835527)) (node (lf 131403384938639) (lf 16643981336) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 117661569302606) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 105015977803836) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 1597480) (lf 7453367404769078444074) (lf 82209907429036952849072140)) (node (lf 31339772715033) (lf 7896134290838605381660) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398212635) (lf 9298276025712291807322) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 1099000919389798492) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 7895909104260166680592) (lf 9002839868166017318962) (lf 3959660571)) (node (lf 581699) (lf 95661807009838) (lf 581699) (lf 581699)) (node (lf 6510321745) (lf 1004418175020449804) (lf 6510321745) (lf 6510321745)) (node (lf 8657969249) (lf 8117450172732132589576) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 9150666003643397701648) (lf 1044938474891575356) (lf 1826959)) (node (lf 43435743043599) (lf 1008922871206674484) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465828) (lf 882798991828877354) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 8117477196528920117260) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9664798852) (lf 3539313) (lf 765703199339659302) (lf 9664798852)) (node (lf 1466419) (lf 1080987063388209176) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 138552827412566) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028053) (lf 1004423676336767044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 1597504) (lf 1098976173398310960) (lf 1204243)) (node (lf 16644513974) (lf 9298167905236374257692) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7231790284410349322248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 9150368766067990708240) (lf 9002956961756329164850) (lf 51129237020685)) (node (lf 12027736550504854511682) (lf 116559910174766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 942183) (lf 1004400583371014164) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 1098953083654602760) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 327704) (lf 8560235113882099269700) (lf 352291)) (node (lf 8781650092566125297806) (lf 12482773050) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 111063492804656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178813) (lf 6936741465019331723284) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p30868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22243fa534d8c2a18ea9a5c06b1e514d260be8ef4a68f085c10c800f0b0a08129a2c67126870dbc40c8884a683040498e533f8f56221212fc75104be078299ec0650b9a0e52061c0c70186008a1b7c35d06dd4cee29b856ea673405c88e817d1f494cde22f847908ea413a5f8cbf1146b28d44ff82db163d28d61788a3497e329045f882df1659114e1b58452a66b079c192815f03114cce23691fca663120423691fea65f07a442e81890f77203c3dd532d899212fc5aa437780720dda995c5c30bc94ca626684c9097e29da993c6110c1e1662992c5c30bc13f961dc83d31fc94c8e82b846124054c8683b920908d648ba98fc7350e7a1c5298ec35d0062049c3ec836e88a71984229531b86d60d9424e53198ece1c5a98bcda71da211ac747514da2624074235914c88a7045c22949cd96a229c403589cca62b297c03589bc86370d2c18d4075806e016403a53138bde020c2c1823b10d21f7640087dca623043422a530f80b20872986c5570ab2113a985c5cb0b8e1d4260bc23f06310a0e100828296f309cc5bc4aef95de305c1928c42a6130dac0868452a60f1b9418d529f8ece4a7a982c36b08a528d651a82d914811e36437884f0f194c0e2e18218a60302c412c431d86960c7297fc34b0dca0c72133c34f04cd4bf62d085d8a5f7098c97cc61d0c32166297bc4a509a94bd60ff808304793f7e26384c519152f165e28fdf1f9e0ee47f84fdf978a3f7c1db8fd2a5e716841b74fdf877a2f167f18fdf079e3f225d4d00902aa3ca2517ca39145e2f145d282f517512f1616d82e3178928be51c8a2f14360b7450f52f1808204c2977c73d0e661b3a7cac23104463e52976cf1b1e7608947bd52eba11a08ac89652e98696194c32b831ea5cf0efc1dd9206a5cb0d2c329865706314b8e0ff808904792066427881897eb16cc022c0450409218e2d886868f57213c3d547df85ee19c23ecc81b0f5b20043d647cd879e0f4477a479f8b9a2fd234ac12103110ffe2aa841f01820ffa0a0c41903e61d7c2a6860b069202c4182885110ae226443e87bd0fbe225c3cf887b25c6096406f80e10c6218cc11b85b9009a020c01385ef0b3a08f43ed87d9109e221c3bf88630f9a00342c1820f02821a540e1873102ba1b4c18e52e38c160d2413980b104ad4b863ab8356a5bf15343af84190ac91c7e05580a50e3e017401152dd8c9211e4080812705064b6e07e87a4a5b34ae43b28750a5af0d9c2ad855907294ade0fd92b6a5ab1af43628750a5a7055423c81268fcb022411d40fd911a1f9207bc0fd039203da968c04104094b3e06080f4a59b045c22b42b5868e0ad2965c78710254b261b3805f01960e52963c2bb17e94b1604883a6a5871564929802302ca0782960c803257f22643ef52bd90a64aee44987b4a5731b8436f8598a56f02fc07d52ab8be6188290cc091075147a68a383b9226d3f6e7ed91f9255647a27edcfdb07760ee47f44fdba4320f4c7ed52b58bee0e9437385989ed33d6c7b883b91ed14ace2d486c30bc14ac60de80dea55f1b8c29a871aa55b058427252ab87820ee47e552a98c1609b431952a781220eaa223c6e7088e13e2915c535067e1c728fad1f523f20f447f451f5879e0f547e54fe79fce48ac1e991f4a54715340fa92a30aca4a96405885990b62162951c1f506b54a861a586ed253f183c3a8529d8aaa14e42b7529b8aae0d2c377875086eb010c1ba5299840a011402084a08367198408b8290836306c40e281b2a52f0a84240810102514a562dd805307091e1e4478786a527185431f5291807604c2368c6e50ea11b3636887350d994a3e3ba8810a51b162c2c2839090eb221c43a528b8dee19ca944c6a9029a0b22943c62308514a1600b801100ed4a0e00f801106e94a06354814d096d1ea643c87a88f7f070c42388930f7d49fe35c86bf0ea149f601f8374a4f7184c31f413b8c2a099a09ac6e309f101fe09d8013026901f603f800f00f915ce2aa8572a4e70da493952798b8649de160927580c20872321d271026118f631e87370c8549ce2fd8097075149c6084810703c149ae2ec87c9a4d61f22937c34f0c3e099a91ec34f04c9208e2ad861f08051c7e0c88199014a078408388228e3b1c74399871e904702bc0118191033248f23e8c55b07fd1e0e3c187d0903b213c41147758eea2072936c81d24d72234435526386ca498a3eac88d0fa920ee1de912a8efb1df441d486d8bb21de63bc886ca4d317642bf866c903f1de440f526786ca16cc1ba4fab8d5a3eaa3e5c88f0f95498e2d79262a4cb0d942d58374a4c712541bb4261869e0982930c36506e9497e3e5888f0fad497644687c88fcf1f9c44387d8a4b716e42ec525990ae495e43e879ea4ab07dc05381aaa4a7051c0a58022a4a305240a28022a49f1b8c0b584f8a49b02c413780e097eb019410e435986860d62347c10b05211a2634785890d1128e651c8bf505de0b5c5194bf594722fd416a8a4e94730ba416882e7147129ee26584c9097a29ea7b7c3cf1edd492e08592498cae0a420b3c16702d60eaa923d24723520f4c8ca524787820eec8cf524587a646f28efd1df0c56189c88f51dfa24218b48ef5243991210544dd524188261024631523f80ba48f603081e092ff09c413d897ea47700fc1bc5239807604e291bc45d08de41b291ac1f506ad) (ReplayFast.packedGroup 6 0x4fd60b5852f035d4dee0fa937aa7e7042c09b51e9a3d2449a9f8c1fb0ed215ca9f7c5870b261a2a9f6c84710a54fae1ac93e983164f9e3dc880aa7cb02cc06f52e5a5ca16c434553e38c064f3a9f0c76f0ae50a1e39f93a0842308441438022a7bf16b42f2453b8ed214ea961c0a725854f160af832d27891f0e92b87c282cb059409681aca7bb1cd439e871aa7b70eec89753d98d421d429ebc39927ab18341f1465b8cb61d4212bc60d04ad4f4e2fc8248a7a31b8c296871aa79f02c430587a2a79b194434553cb82be0c940c553c986661d5c1ac53c7816209bc06f52a98a3e1d542b2488790ae21e492b8851257e09e4058860b2552221c11580e0828309cc0a053c58db20c2a9e1c76f0ae14f063ab93bf86b24ef638093bb90d220129dcc03f06e522563b08894a76f14b42b746dd8dba0e6427253b5815203da9d9d25105954ec6202856aa75f1bbc27e53ad8152028c01153ab883209ec9bd53798c124de29d4c26f01624e929d3c03b015d4e961ac938301bd4e8e05f93a1847e48f244ad38710fe18c23ddc7bb11294e7e0b186dd06151ede0c587b701bd4e76125923ca737016410d539984360b32958d2b103154e5e2e1821aa72b07e42b953938b9a0e4a9c8c1610a261b5c272538f82ea1bbc27d538d823a06229c5c74509714e260f48564a70f079c9c2c76106b14e0e3d0880aa70302fc91e453b8a764db29bfc03704094df605f9360a6f71d8c1ac92a5a54a15929bcc0b307c54dde43c8632a6eb0f147cf487f901a21fa9b9c1fb0add4dc601b92e6a6df07ec2b947b18f62202a9b6c1f90add4dae96e8078a6d300dc03d53678c1218ca9b2c82f0f314d8e05f823f26c3185491e535f8c3e48f29aec60d04b14d6e2e085e4a29b4cdc8a653459e5a11d479e533b8b560dc23dbd2570f6d4c8e2d6932aa6271df440b530190d2214a3e2c8190f894bee3ee87c6a5e70104973c5ad04094b86888910307a63e6a96ec05500ae0782969c77f0f894ad60e187308f47037c31887a310fd4ab63098400a547169c9a2529f8c2618e294bc0b301c149a630a8262a49b045c3308292a46b003c00c8138a3eb026407b41418696050238fc03b0e3d097e1a7825e9fcf07fc9894c178b3e49a244dc34f25f5080610092dc91334cdc991489780524b4a1a1c3432545224e8fa8fe69123155499d488f87824b9a446c02b25e52226370929e910f0d249804883869e305a43ec34325c11f962f887e490f7153c956485b86d24ad2427c031252d0d6e1a1835a84af0d2412b423d83fe08f211dc1ff04750e761b0839c909307c492645658a9a15921bfc35f06fd0e161af8384856f0d1c15b420f83fa083a106c1fd0419082e0fe820a84b30d2412c42b9868e0ae211cc1ff04710a161008284901f0d0c91a435786860d5a1aac34306a90d4e1a1835288770d8c21d438186be0e021c1c35f07050e1e1af8386886f0d8c21b443f86c610fa21cc363087113862a784e089cb153c27243e38aa60f8a3e0c80f0f812036407880c8f47203c3d141c390b6070a3dcc85b0f7120b642d882c9063216c418480190b621223d0c85b0f411ec642d87b0801b2004006478f90021e3a3bfc84f0efd2136427884c8f2f213c3cb487990fa21ea3f7c8890fdd21a64498890908f224c42347fb91261fea3f6c8930fd9219644c88648f0322643c0484591322112417c899105d1fe644c87f88fe322643f8486790f2220a421c87910851e4e44387929083223c4204835911e20d23f1c88f0fc5217e446885e8ee722343b94837911a20da398c89b0e61219644b87308b0721942c1486190c2160a42fc85f0b051f1e43485828f8b219c2c141c38f8a070a3e1c7c303851f063e381c28f7b1f040e147818f7a070a006c78100191dfe3bf800c8ef71dec00647778eee00323b9c77300191ed60f4854d0aca214c44987b502be062444886d90dfe214444c87f905420c221a2c04309220de2184c34506110c2e1a2830a89c7153c27143e18aa60f821f2c55307c910f61b1843ca46f11dc91b437786ca0dda09ac557026948ee1b2923aa60f0d2c983531186d64c42963c5cd258d4b7e0f992dea5c717c497152c586d24b12966c66125994a9e1b492a6a53b07e494e528d80b64a3290cc36924314a561af929486eb0d941ba527d86ca49f2223c557088d04ee1a7813aa49f14d49274263869e098a201c55b08054d661b4923a89eb155c27a437386ca0dca1bcc36506f10dc61b28370875b0da41d643a786d20e9a1d2c36907490ff62ad83fc87f7156c1fd44018ab61002163c34d058d0b2e1a682ca859b0d34166444f86d6113a18fc34b063d0c661a58318862f0d2c18b445786d6115a228c36b08a10e4e1b383928977156425d44b98ab212e225bc559096d0b261a682c8872b0d9c1ca439186ce0e421c6c36707190e3e1b3838e87530da41d443ab86d20eaa22ac36b08a912ce2ac84b2896b156425a456f8aaa15ba27ec55709f913e62ab84f889ef155c27b44fb8aae13ea0b3c36902cd15b62aa856c8ad715542b545718aaa15c299ec36726794c361b5930ca6af16c496852818ab24a02944c34d2511499601f9264a4c7010c93152db82020a0c96d8128a6ab03ec02e821a8f5f22243d74265842e08742e38264a6a7043409c535180620dba9a7c7d906dd1f4e44487d28feb)) (q (ReplayFast.packedGroup 6 0x155c2ad92c51ad20f4c772537786b64ddc4044a13942609c45235537a7761bfaa1ec6ab0aaa1564267943caa6b095410655338ab2155c32286471abe54c60868456aa5f131c5f355298ab2155ca94552d82164bc2986c655261954ae0d48540aa53043422854ef8c9204041b788111036205c07e87ad29dd549e1b592ccaa4b0ac414154eb8bae53ac03855239aaa4cf469b552195e21414574551f8dde05d418e551d8aea0dba9dfc7570dae4efa9c9c0652725510ea218acc86ef12241bb551b8ed61b3a368c7670da152ee11894baaa33014c10655178bc6179430992d4aa2b170ca7f5513898a2f42a88c5c107211e563d48794aa1f10ec0038384aa1b1ab4268550b8cda180c2ea55098b1a086aa83c5fb0755541629f816b0a91540e9408290aa0316dc0278382a9ff0aec10e54fd8b72507aa7dc5b70bb11dde3e58776a9f30aec14854f78c0631c2a1dc6a9287553d62c3858507ce0e4400b83a8a9e709140b88316a9e3139c98854ef90ce0a14427832d0ce54fae0f393eaa9db002414254eb84e60832445c80d11151ffe07e87fea9d31d741ad54e787ce539604884e7074d538e2c385930d0953863c1881aa94f00cca5354df80260074057528b88da191c94554dd87ce10a2a6dc5b70bad5366139827b141d535e32a9304a9ab033c05754d3a5960dbaa68c1a3015d5336015836f259601c2587d4cd161d4bee2f892fb25c5533e119802b1036204c3c7877900e60b8c97e54cd869a0d3c9a347bd8fea1ef2a65c1a50265532613d827316e5531e273844ea68312049a04b6196c22edaa62c6af17a9530e32a810d091a4c12a60c00f003204da17dc34d05f552fe0478248a97b17ec04b8248a97718a42eb5403a8061762a5cc5ef10bd52de2c683a8a67f4cfc44b54a98b3e0a84a5454b5870a15fc21d54b38efa2082a58c32526f552be3b185030685373e6e785d8a95b1b3c51754ab82aa01caa54c64929355096a128c63081626e2338c6ad0ce1529e03b94a5802e02baa51c15900e552861f39272a93f16dc1bf549d89ce4a9aa4dc6ad08f219c2a4cc5af091e48eaa4bc15313f91f7e3248101292e0a0c3f480fd0f5622043ef8126a92f0b7c1708127267e19c2a4ac6cf1471524e1a88153143d2d965e1826f16c9524632b828ea91b0c945da5487860e2ed2a40c493034601faa3fc01d026d51f62d4868a95432a8c5508327156151ee36386ad17a9373e35582fc9b9316dc02783849b6f17041c94db18d622f526d6c64f020a10ea5b0cb6104e22f4a6d4c48d1ae7043409b4b5d8e761d243654b0fa8fe0d341a78b0f28ea36b45fa8db716ba51fc1a68dcf1b5235cca438031090236c45d2864905061fa407e87ab1102049c33882f528f536c6a3a82a11b5936a66e7834b069a504c0208dc91b5a081414d85ad1b620beea4082fa96bb2d746e785a729192d76a3f834d069e2c3ea3e8ba5161e36a45ae548f80724982a46cbf51b6d51fe1a682f928fd522e2d78376a9131924338548786960d3407f8101051a36b2a42c655262151fea3f8db1290a0b6416f8a1ea90b27e416d8b12a9070d3417c4dc99b9e0d3402082050b5a3724a408bd505f61abc6d854818e761d24363547f8e760d343a494751b5a51f46e782a1053635cc6d892d105f616b4363547da8ea36b41a693571ae60a64a3dc2f91b6136a61348da8a8f300dca3bc5b1040951d61a5834d051e0a342c4947380260812a38c34d069e51be02c8216a7c310749f052ad88424ab2a36c33110f951aea358bb7064e2eaaa35c32b06622ffa9d2c76103e209ec9d2465b8cbe196aa34c6d90e01519e04e81e5031551962d7927ca8c719ec34192f8884707ec21193e0a8c3073c27e53d581724f52a2fc7350e8a18eaa2ec859100215940da84e4a603141436b875503d24aa419a9300a8b705d437784f8a8b31d9433f86caa8af1db43655455817602f401154538a7251463b6936ca7074e0c1ad544f82be1b64184544d86764bfaa25c6a7059951263aa85050ac9511e92984b8a88b144c2868cc6a887103456b5441899e130c2598a56a87f296ca1ecfdf18f150bea178a5ea6cf174c9b3543b829a12eaa1cd22118fa133c52b52218986131452f51ed978a223c8f683d3244150de08a811103c150d628d851d0a062beaa19c441096550c62658c72a85f132452a542d8a36147428a8af0a85307b4a14542b83f214e42b6542986621d5c1738356a84f0d2c0b481e0996b14bc2b849db82d20c724e2c9c519c2277c2078cb4938b271420c8411196127164ed840d13891a5e30f80cb0801050e0a186968ff71fec4025425880e10544d8542382d24c1a9f1c6570d151d4e0b0850d0d2917a60f28753013a4f8a2f3c5e70b0a17a2958c1e50f421ee49585259a4b2037a3e1c7c301bd508622084b6a82f505c0b7828ca83f0134107540d8c3e5032a0ec1d70599505e0d99417051d0d162d98344a83706ec0ad54198236078c0c454178cbe13e2a0ac2810611504e085828ca823053425c5301a6021bfaa07c36b06d213daa06c0cb04cd1a5e34b82b4906721442b247c18f8220caa05c1d10fa150263dd818aa80f086c16554058f761bfa3dac51f0f69500e3bc8860a8031104940535f81964d7a9ffc77910254f0e0fc93c2a7fb091c18e53fb806a4b7401153f983a203ea9fbc03906e5) (ReplayFast.packedGroup 6 0x129c1b7881b0f1e273496b8dfc939b137408c802917ea1ce42ac87470aae003c0238019040a01bc2c485b1019e115c363849d139937862e784dd02aa27fa6c8c03d040935563a581df1b7a393c15d8291051e0064186923d043d345e2e784dc99bf15642ad8d908f4f3a8c9868d688bdb0ac415d8e2702020a0a2c0cdbd00b253fa094c5b90b6e04a46aa8ea2825315842db85b90aea15fc2da85590aae04a46b4836b259a17b498684890caa16042538457006203fc00c836f263a4b5c40881551b7a345c71380fd19bd04a609485af00891e1e3c387a699bf549498741298ac215d42bf84a719be37842498581020600c498e836f1022206c41b87ad087604a426381790aaa155c5ea867f0a89378666f842f0b9e12646ccc11909b9337e25385610b9e13742ba857f0aaa040c018931d06de204441b843b098a2f7a2b0c5b70b72116466f8ea3261a15846b4845d094d337e2e7847909b9158622c85b70b72173c9868d6908c2116c2b08e992932337a6c8ce27267a36ba6b4c5590ab6370c99e8e949abf15642ad8d17267a33fa6aac6630e721d1c2e7947a9a7715642ad8e3b267a36ca66fc5590ab6548a66ed25d0f0932de0ff82550fc92e5e3c78824944f289ca978a2a944f130c2678a268bdb1234a9444dd8bda2e5c26e8cb71b4252646c485570ab64b141dc8d90996f17b42ad84dd0aae369c9628d91016e1ce43a386c70d5a093c6d08da70e821ce42ab855b1b0a1c5c37b8cb70732337a2f6cb9709ba068c2aa85570a822e5c26e84930e72068c3a085550aae093c38b854489bb2e5c2b080b70e721d1c6998d6d0b3a17b46aa93571ae254cc66e86c70d5a13743148d3e99bb4d5c6b880b70bda355495a8d5f0e7215643a386c70d5a129465ec45f197917b66b680b71b32156c2ac933d1a6e33742ce92b51abe0d8ca99845f0bda220469d86ad0cd934ee2aa85570de61bdc2a181a51a9533762dc859d256a357c1b18459092635c435695330bda21ac495c8812a1517b62dc81fd0b3a217c62885ed1a7655146ac44dd8b6e4ad46af83630ab2116425285d5125621ac3ba883709ba217a628c1ff0b3a52e25cbc7410e7235a45cb93570e292e5e6b48561172e37841278c5126ae33726f0cd631ada1bd46ccd3571ae133767768edf0df6399a628cc510dea1be46b6824f1cc531466b18ed90dee093c72e4b979ad2158405b874b0e821ce40ea863b1c162e5c6cc8d631db2093c12686291cba0c7462d8c2106462fba5cbc74b03be155c66e86291ada093491e8b9718a1366670585590aae37843148d6d2aba093c12695551cc6379475a8d9903fe0d841b592cd2a9a54c47178e8b0c8a0c1c2d092fa9bc315546f04e0b8aae156c69f8e131c160ef49628e009bc3140c6714d999d6a136c7664d699b3236842b08d330aae156c96283bd1b2115862b092f517ea0f4c6c449c5890a4c322b0c0b725ea16742b095450aae156c4e28d69256a4bf49ff8de1094e39ec0ff85ef06c621847f3881f04a60e9c1d280170b1a4b5c73684a5252a086c6dd45ff8bfe17529ffc3d325e94bf6aa283d3256a1d040ea8e7b0c8e193c7478e251dca0c74aac4ebfa7fe4bf2702c6f50cd935a64e283d507a639fa4e2d54b1ad212444e283d51dbd27166b48099016e1ab43a3954b0e721b1c3a084910e2a16cc05b874b0c76077c2aa81cd0ab62714a479564938b077c2aa81cd0ab603e44e28ebf1c0a1bd43148ce4aa9712546b452f5816e4bd42d08bf51d154bd605b85611b42552c76695451bca557404c85570ab60e942f58bf51d1600bc97a881106de0f442348ed91dda3b9412852f583fe4bd2aafc01d027155762ac855b0b7216dc74f5553803a04c297ac3630faa217c97a864f0c8e0c1471795591dd954ae08581308f8316cc1b845618ac21f04a958eb500820eec745849106e554ae3e09553078201041b9952aaaa715843e08491078254ae1e98e72aa1f16e4026822b04193a7e74f933d1b993b960d285550aae124c77252b5890e54a26c6c5550aae123caa9952a8f831f045fa8d888f830eec6c845818ab2156c2dc85b71aea4cf46c6456395b2141c6454561aabe55741df80b71d72158c35685608ac71ce43a386c68ac315542ac8c8b244231f226fc7c107c513762c0857d2a1d129e2ac855b0b7216dc1efcdbb267a39b21eec5550ab2152c2ab855b18ce322c6428c7d07be0f742b1856109be137425484a72569558e01a956180b201ea751c5590ab6374c99e8ea2aa6315642ab9530aabf3ab41e08ed89d3315642ad85b90b6e371c99e8e98aabb5584931955d2ac6557aab2c0f30855558e1df955daaba3ab2ab0cd99077e3642aafc3bb1cfd55761e88e72aab70c1c97155598cae555e0858292aaab155c2ad92c4aa5752642aa81cd03aa155c931952aaaa71c4c29f438380a616ec1c1555198d61314637554f80b64b5aaa6c48b2a51552e2ac85570ab60e9c1d2801d2a93164c22b55478de61a1a5cbc271172d2e366228cc904e22e32aa2c5570ab6025c2fd83ac9dcb1c4c2a14eb18cae0a4a742c0470ee502de77280b717ea3a126b4c5570ab60e9c1d280110b0e0de205bcd6907723ac205ac0b5016e1dca37ed3bb0df9550e2ac85572a4d550608583390525095e05c8256aa7f1f64091553d89a654ee4208812aa731d2c39c863a9ad3))) (q (q (ReplayFast.packedGroup 6 0x4b5e02688111036204c92e878f0ef253aa966c5890b0a0aeca7f801905291f7e15387dea56b09cc9e74e058b463812945c2a925154ab62ce94ba8bd3105c2f452a983e24ea23dac32b0f6908061508200a4b311d46fe47bfa6521efa326c1f30c99493e2d093508da30d2c36852218a0e51128e7c4cf28611b7605c93d682c7058c36e4fe783e24f1a7efc1f327553b7e11594fc9d9b0cb4a274cb583f232d2751c1e727913a7e0fc93f49d3307a49544e958ed22242446c35d11191f960ff87e4901f1d8c4074e6d891a521272ec0c12559372e2ab924e80a301446e54e298106389e2f7823a9c1711dc1b74dfd8b4e0dba6f2c4e70755378602094ca827349c409c4dc78d5250426e1c5bd0b7e1d426dac5331b691a4e34982b49b830ce46dfc23f2a3d36f629793c29b6b11046b44daf803a004c077819d015d35a60b584f89abf07e42b64d558b22162c2ef4d3b80c60e3a692c1cf038e06aa68fc5f30759345e2e2839099ff017c0f04cf1991a31d42658a6099d707dc05e81e099cf16e410642fba6ae4b442d682fa99bf196c1494ccf8ab603040f048c5918a1662540c1e703e207b449e4a7b8d5650fa486c90d079e0ee48e7490da3860ef48de48bd8a9a1544667486590ca22f45dd811b148922f6090811d143d21964f58aa3023e2b12419c323064a2ab23dfca7b150229ec2608cce8f4f0a0415647818bf6025c29a83aa8db7185c2cc46b38e7e1f42326c2730162106492c92de86871d8c1a1464b8166104430483e48bab025427783aa8ac71cdc39f87148ac31d9436344e183d2062226dc1e9031512a60f393ca8507192414140b597ea02d21cdcebf06dd02d62e780b509b90df65a584c3169902d6a3c8561023215542ac80b506fa13fc1cd84992aa10e6e2ab86550ab2115c009947686fb02d41be89c502aa34921bec0b507be136c2b085a100620dbc4098779102220dc3ba85550ab2055468f84a5020631e40f7837b0252152c3a3944102aa13142ea8d1f19ce0dfc21d8609081a1d7c325864d10ca20ca05ac3df0b9e136c2b085a100620dbc40d87ad1022014439c85550ab21d1c2ab855b14ae295452c8a5314b622f41be85630d6602d407f8103020238a4910865729f21b3a05ac37d06be048c05a877303d205841cd854b0952129467887bf09c11ace2aa8a5b0ab6294c2ab8a5914aa156452b803106de206c3c787ad0cc6271432a84571a4a03fc910806f263a048c33f840f260229822b1c1190ab2155c27f85070932048c32a80ff08ad136e1ef85550ab2155c68b856128f2344c0aa8a5714aa296452d84a5244239ec33f89c514c2141473f43dd8cae1a1a1edd52115d50dde2d88d908387326c661840f139501461ef87390aaa15643a385cf00a236ec26e856106ee33fc0aa8a5b14aa295c25292211b86122436340518b9e13742e785630b420f7c675835f025215542ac854b0ab615841b788111036205c4098775106e1eb443388430ef20f746e38cdf09b6370c252843b0872243462f8c79070a192c36d80b500a21e9c09192f70d6605840f481c30f021cc442883db0ac9136e2ac855706d64b344e284da99bf15642ab81030202370ca938dae8f4f0f7c09485550ab2156c2e7943d0baa188c3d38c5f18f210342128dc08f4f1ce42aa8747094a3f7c6e189c50d8d0f762aa85590aae0f7463b850318f10f7627f85cf0ac60f7c2d0856106de205c433881b0f5a04641b685590aae12946e1836b259a0f746d784a10202195422b801300321e9c66f8181049e36d266fc1010246055403d8cfe8f4f13fc08c8555039a075469b81ab02fe2b5426281228ac700c426e43dd8ab2155c2e7836b259a4c346d783dd09b9136e6d783dda952374a1bbc0390ac2046439c85550ab207340ea87470aae173c1ee8dc706ee36fcaaa8d37035605fc5678ad115aa2b4c26185050ac62b6c33f86c687bb0f7c39c85590e8e173c1ee86c70f4e31cc63e8483094a370a1eec5af091e0de21bbc3df19d604642ac81cd03aa371c1ee8dd30b5e136c1bb8d370356370c0bf84a515a10f7639c87470b9e198c35686c707b9136eaaa8dbf0ab2155ca4c85af1b8e0ddc6e184a509b51e9e3568dd28bdb08fca2644db89b631da2b0c4a70ac211dc23c8e8e8ac311842538459261a11dc73d44a78b6611641b843df87be16743d343df97ea0f7c1ae85ed08b2129c6af888d102e219c2e784dd02321584751849d0b9e13742ac855706d64b34a548cde8ac3198c1ef835d0bda11642538d5f111a204c3bc881b0f5a173c26e8561005204a42aa85590aae156c0aa8a5714a6296c52c931d02464884261867f0baa298420693008bdb173c69d85ed09b934ee2e784dd094e357c4e6c15514a91e9e2ac855b1d3d0f7e2ac855b07bd158608181010ac235a43308cde8bdb116423c84610f4d15862ac855701fe040c22b8d68894f129c2c2937e894f1ce43a385cf094e337c2b08d3b09ba51e475186c90b030a9ca6244a7aa9e36f402c81db0e8e09fc25382c90439129eaa78dbd261e345ca3c8ea3054251e4751859f1b7a19242f680fd1102526a094c5cf0b6a16e42db84a71abe553c09484dc8ac3553c2c041298b7216dc2538d5f025216d49bf94790b123a8c15382a9054234ec6aa8cde894f16dc2ba85b50b9e15846f082310ba213745fa802902aa) (ReplayFast.packedGroup 6 0x2b2aa87c033015d532608d95b698af149c62b52a5849e312e126951e831f078c08d83350a4e063ca144955864e0ccc4aa4bf38a6e1c6a5ccd4c9173231025d0c1ed03c6255a5cfc99504de2e825ccc26f171525e64d189cb04e225e25c8c16906720c6a4c0c981135d2dee39f8737049e1c5a5b5c4cf128d263e4c7827b16d52de63b192a496ef537c948497b898e25ea5bac11708a92da62968714931f263c5f9499598b609cc5bd499180a6543a03bc03300ed25ce4c889731329263e1398b6892c7258c198833312a5258e4b1832f131d2dae1378b6a92e709c44b949df93be25c25b2cb6504f609cc5af49df931a09c44c24981930209c44f049d9abc257724d6c99f135a26ea4bdc9d916f225ea4bec9df12f927664ec827304de312a4efc9df04f62dda4eccb7504f62e424bec97d13b12de64d2827113a5277e629826f173126b6138897692ff26b44bf8c5904de2e7a4bfc97f16f126b64d689de96ef09cc5bb54d9928e536452e497d92fa09c44d449ad92fe26b2af0c27b04e62dc2aefc10d092d529600794a4abbb2e141378c2cab1b1cfc39b958cabb70cfc29f549b91760b744594907920e0b6c47a50a586522ffa5cdc1fb0182107c07c4b93a32218a48c74b8f8ec20d5a5c4c75d06ad28665638c07065a315a50ac271171123bea4d8a1511de29fa50ac4cf098e3332509ca1314322e3c4778a149433284c5cd90a51431284e5c98b8f142a130c5094b8f899e131c5c74b93973628642628b92a3af476431491d6abb30eec82a4c0981820ff255fcabf178630241948ac8aa835504a9655d78b6e4ab2aeac51d0a062be2ae9c1f503d207bc4f5518ba31646441dc9188aba313342638c6aab9f295452b84bf14bd57366458c8d0cce2f42ae5c1f7015603caae4cdc71899571e24e8540ab8b4dcc21255c38b8a0e329e4c1c72791570605e814900cd286650c8a82ab5f1614ad755bf853a457a8add19320520a848ad4a19949e09c450c55bdab7a287aadcd5b9158556f651682711419285653f8a4b04e22852addcc4d288f5614a23428b8b320a2c9d64ac186460cbc1988ac0ab27071cac955a99066307c55e8335176150fe52581e3158d50e625c8c4da87250fa53dca41185e133c61547bf8f7e473c53d4b93972609c462655a7ab5230aa5c7d5a7171d56a6ad48c88ab732b5c1388a9aab6f0cbcacc818fa7ce063aadac25106360922ad9cc2d2b63104c61555af8b0e1882ad6c6830ac52ece0f3832f2b324f9c0c24abf957e2abc1928bb2957f0cbc1918abeab570c7c1a055898be60ea2670c1e72b11315606084249737338462a8271173556a61388b82ab4f33341388c48811b195c431408b811a022c0f040cd801e0044066405f80be0e420a1c2810285569626188c4ab4727c40908a2aa7f307149fc55a18be64862448c1fb112156460e39590ab3f49341644ab38236047c559559d823a2c5a477c4c314f122ee45d82e311dd1d4e1978752ab3716f42f1559983ce0cbc1ab55978b1e164c31047ff838e12da19bc7ff066d565616482c70292086aac9c1d701f556460eb80f88887110c25b558f839e04d234ac15f06521a52ac6c67b0e29562e92692808db7186c36d5329a3a64ca48e35071a0e2117482a55898a461d64332860306661c149dd8356ab0f12dc259814b072156161b583670965560e1b586610b315606019807aaaff4a0417c557d80c60b32abdc42f093d55e606681e0a54b07d419792a4aa9b12e4aa684b2aaef047c5485575a39e31bc2668c8aaae71b5c0b086ff0f771eec0c455718fea0ad29aad39b26a955be08e818ca57b046c95e556d803a0064066556b829a0b3295ec335257955a6ab59569155d55ae08d811d17c155a608f8aeca65f4cbc2b24777810a1dda3e7c7cf29d5559e0e284f8aacb323caaec4cd18e1333e0fb8cceaa9b051c22a554b827e1a4aa99c4fb09ea05bc98252a58a3a4a92a98c763254b4a94407552f8a5a13eaa94c4c5197554969e394daaa4749c40a75521883e4dba7dad2471f763ecc1dc8fb4aa331bec37b91b4aa1f16ec1c3550b82ea05b422a54fd829a0b2aa75c5bb2a310c3e089830e90fb079c199887ca87b03cca1e80f6908f211c40254cba86e1152a62c11b02b506d68d680ed1ea106360c681b5031d52ee2028572a57b147c74c92bd031d1ed63aa87b4a9734cf49648260a9530e440638260a937338454190a5898a334a7a7c2f714993c368528f4f044a3c32852c23104464292a42d24d059951ee63d8c89098a2972a27c4c518f551360ba831ea85f019410d47c98b72543c3e485d6861f0c3c14951cfa39e50baa22cc8f1912133c52e50798882125a833c62923f1331683c906694f729ec662544197a2133c51050798c5a18ac83c5067a0d218a4833543d83f61092a18c7370e8a1b3aa08c011002e01ea9ffc05900ae0b329fad4e1249d4f5e74a807e841b497c10647cf8f9e207494a53cf859a0be29e5c3c107c54f260eb80f2a78f1e3403853c3a86e115a9d5c7370e8a1b1a976c23125d9430602d95109efb43041118f7ca75302fc1304fc196662d6417a8a0684bb09743104fbd9f820ee47de532987763f12987c1c503a203ca913d20f244e0eec7f9530d80560134a878cdd00e14c060fb81a8a5fb0fa490c52fb80b60e4297ac64902020a12141c1010505)) (q (ReplayFast.packedGroup 6 0xdbab53c5ad1dc55a961b793132d395a8e76b8d6b1d665274765569d8a9e15443238436ad1f00cc95383f5012213bc0f080eb015d5a360d181a71b0e4a2c7254da58c8e153c2a88da4ad1702440114da588be10da01cc0392d163a3201cc03924ca5a3a01cd68d1b4a00e469696a11d9e5a7493e968fad1e35bab50c5510a9a055423084d32d2a5a7e41b883ead3b161c77583cd07920ecc6b78edd293a3ada01cd48f00723b9c2a685871dd60f341e483b30c4e35bc76e8eb701224a9c9fb85330a5602bcb0c8c88ad37210c41052678072499ab4cc15509a55a5e014804d2955527e2a98551293d5a562a78551020610e2b49c1c709695a460278380ad1b5a34b4583451d195a3e1e68eeaad1b3b741e48eeaad170f147755689804e01c2a67c5b9009a2044a67925d283d5a1e3af8564ad0b1bdc2d186048fc302e43f05683a6fe4e6e2c2939aaa6307d4a9856818cee19f436d567f869a1a7c3a842b78d221d1415b820704cd541e04b9506acf30194b3c567d8bba176c2cc45718ede184c2b881c9080148fe91f821eacf728840358986acf317341c8567780d62982b3ac6a5097159ce2c685870bc959c632d828eacdf2a3c03589ecacdb41d482a83b720c559ae32e86590ea159a635087510cba12eab33d5110b82017c032813aaccb170c10e56638ca619443a856618b621a32b2fc6e5063d59763b59292a6bb02e49ae469b8d361a642cc565583e25952a42c6a92909596e29b856aacb31a74363565783e201ac13a9655a7060382b29c27b2935594620e86130ede1902b27c67f0ac159361d08402ac971d9438a56498cee1582b21c69d09712e662c6859308aa00641c84979973225e25b2c5c90ea12766a359642935b27644d649df96ca277aae1d39304ce187cae156478eda15bab22c02301860164133564398620c8c60947e18c1a4f543f08258ac834e0c06f5231a4624832b1fc58f00bd5826b04912b22a6120480b407980f2015402d8400ac7b10449d2563b80860dcaa14c3310eae54dca1456398bee0e92b1bc67f2c6b14f438e56338e7e1ccc31d558bab164a22a42c14d1b8e4a04a119484ac63440c88683cf222158be399873d0d8d58b68ef9118ac571cfc399863eac5317742ed92b8ac4f095c9ea87e190621f8205ac0b5016d58963b6857282571dac32041258256000c09256238b82178aa92c04f0c5216741189524ac43040c080916aac3f05fc0c1900a9f930d9c7e455a9951a2cdc1968b22943356a450c55eb8ebe1d5462d55d5991a30ac1998ad49c1700a4705528b8b464a2a2f4c2730bd109762fa825c91d3068c474554b8ed257aa5d0c1eb1741110e3508442aa5f1b8ca9754fd85c6552a92cc02b24b150be35494fca8471734a1752fd8be64bf219ec33d2845137e2a984deaa2f156ca8b43ed87da345a7edd5d519113f262e28598876b3f6c1da83c5079a0ecc7e4561dac3a3ede7db83c5079a3eca7dbcfb707a6465ab0ed1ad233e0f1c7dd561b8766465235ac6b10d6a455ab0cc0ed0c79585e009801900f5569626795a4ac2b0f0c1d891248b7b16f42d585e282ef13ac0bb5613920a11d423b901c9fc717cc1d243b59fc60ed41e391f09fc73f4c1d78fe2ac231ab49a1489991324cdc23b845d20e554a6a948cc2abe757ccb088b8504d230b2b08c26d04ee2dc23d8c7b106a5583e0e784f8ac1b144428e8cbeac1702542798176a46348c4235907aa687169c0188481268619d2b04d609203a11ec806560988fe11f48984b8b84d209dc5c55607a21e3ca4844822b2bd9581631a80f6ac072b342048ad6ac0307ec20f92ceabff02fc07955fd8b8e0862317c62f293554a6a948a6f14f312f453c5529899654a2afdc5f504a12d5650389fd04e227da318c63129352cce2608b5491bb2374599425d8b8e0972afccf29221e08ac84455f78b7a21fe2d685e28c5f21fc3175385a70a18c643f8630a5a7014c96955f5960e2cbc1388b4ea6a740ac81d846920653da67b483af078a3db2986c5c7043546be115930c96572cac240846b235d2cae8d0846d233124168988479201923a601d848726a5238e323867291c309b450748dd96560c9454a48db91b62374482826d11c5237613b826911d1236e47088db04e22372af9cb05165a09c45a155f198f2130452d55d1864a5742604c617254e3022af7c40718c957b65a28b41099e27faaf5c5370ae14aae1f992aaa46748cc907845f240148ce22e8475246542ce027804d2165578601884812545423e027804d211d2dd63308b74aabb323caae8a5caba70ecc1e29124a87f5784a1f55d182be4faaae7c4090db950feae9943e98fb573cae88c73098231f2af4c7450b8a561cae15241a4823222483c1ed03ce27b245dc8bb120d41b6836846920a1579e0b0850709c155d68e7957514b5526e3b0835a9177526c17a88ba8c631d84318462f8ec218baaf2c1552051578e43f938481eb071c0eb80f4abc3574c0f681e713e11eee36c815f0e01138e36b81610a26138a380c7bb0e0157761b5801506ca0084957c1310931241e48388ca92c70cfc957495592c625544d751ed8be60fa41d24b9f8d2606ec1844995973e09ec4ca4bc58a621c52447cbc523da223c1ea83d123e14e36297936c931f014c10749578a4a4e324aac95512ae0cb44cb4973931e25caadbc3290656) (q (ReplayFast.packedGroup 6 0x3d40b3841b13a60dd41b8852b0882126a4e9c66501ea059c4e9852b20f1274e202841b02ce199439a958513ae03d43b7876d0bbe274a4ebc58f071212c24e9c41b01ea1dbc0b38769080a00e4a8686650e6e1db44e98ee313ab53dc63a49d388b2010c1fd838906e2177cb69466581ea059c01c85530aa2101433289d30e6e1db43b78769194a335c66984170c0627540fd83ff0ada139c2958cbd1d95274e07a8167080a15ac295855118d603d4202895f82ce15ac295841b00720dc4aa996cb2d9a39c2332c0f502ce106c01c85530aa2101465d895f0cca274c2b585730a5a072465380430fa1274e01c895f0cca32ec07a81670836154c2a8876f0ed2329c66a83ff0087010caa9495f81ea059c202969f0a56596c2b58d5f0ada1dbc0fd855112be105c63d495f8aa2275c4e9895f0c06149c76b569f8aa231aa65dc6ab01ea059c01c8551080a1cdc2b5936f0a5a14acb6186131976335635586652d7a105c66a568f88f2366a021c45906f2010c23896a309ce11e422f8d94996305bc0114a6989661a746588a68ab9b11c4b51555388ea11c422f8e7d09ce39e2a30c0112aa532c62668cb081eb154c2a680f518c51ace22486a12b0d03d60b3841b0072152c2a6840501ea0dacb5f8441089231bc36d84b109560e24b638599073e1f440ee80c10ea226e43598bf9882e3222359c54b0a9a22243b58c8d0cca322a258c6db07f610041cf81d72cea166207ac5510a9a03d463c438b839e075c35984fc81eb059c20296b901ea1d1439f83f328c212da07ac4052d720e241b3816708365b1c0b384052dc2075c3e883a1028e5ae41c583672a1a106c01c84b11d925a7cb4e877d102e03d4a8680391d06169c1b78025004512c620296b92dc212c42a581d90ea20e241b39281083600e42a68a5b17f257342ef8c8925b21b14ad88c8d05b65a3aae6c76b0ece573207ac54d14b60dc41ba927d291e36d407a8ad513720274698815519e95b8620296b907120d9c0b3841b096e1cf435096db0fa25b761cf8598adb707441fa84fc82cf153c2a6816719015ae625a84b303ae1d14200416782ce5b5a3ffd6250d3a1ffa0b3d6dd080a059c01c872d0aa6153c0dc87272db612dc0e3856d2c4a15cc27f876f2d7214e4b708c3715c2299c6558cad19520bd41998603277b4ef41ab56e1adb610140b384b7038e15cc3b796250966543420d854f07125ad42ef8ee32dc249f4a479600adc354341e28e82ad73153cb5c56db880a1cd49b787450a9e5b6ab6fd3e706ad5b7620281670a9e1da49b78573038e5b5c25b87452db718fcb5a56d78a9e154463b565b8ed2596ab47c6031c85059eb6a96d72a1a106c2a9854f0aa210140b387370eda1dbc3b48c7718c2320c64384010c060e242ef8ee282cf059cb6a96d7080a153c2b5936f272a596c27f8b81ad6a154c2a781bf0e4e31846148c8715a626dc3098333013a1f449f5950704de4d7c5c04167adaa00e42a784052db64e540b385470ad5059e2a7840500725b54b6b81672d6a5b6c2b981cb06d6154c2a5855118ee3184b6c869d2d1e184cb148750adb3153c6368c85099a2962b5ad6d91905059e2a5936f03f61cdc39d876d0ed215b4a1b96b50a8e114422a83ff0802164c256816703c15b6e3b687692d715b5e20281c90ae61dbcb6b56b58aa6153cb5a8c96adaf154c2a796d718c20304b6cc417136d5b5e2a78c82adab153c2a68c80ada711d4741569f88b25a7ab68c1d709755b3e0e884fca81713d427b873f28154ebe0ba93aead87154c2a896c29977271c20b8cbaad6b154c2a796b4ad9b0ecc74456cb878611a41e383af09023aac6ab8d8f1d5323a475456c998ce199463456c78dce1bac2cc56c581821002b61cc95194a199465356c1a9660e02b52c5a72d495afe2a8854d18f15af64eb866513a95aee3a283f309755ae66368c870cca3212aafc0112abd5ade2df86a10b315ad6655866519595a7e764837108d23a0a01fc3c9079a0de401f8d60aa1b00e4a8683c52d6a2fd42a8854d1cf21ab422f969f09a15ad6a8683c508360f34b5a8d911a9d5ad6a8683cd0792106cb5a8d6109060dc2b5ac41b24f95ace2388e7cad630dd424d4ca18aa615442a68ca519425abe3b6856aaa1b543420d8044ad3f5a7cb4e56a388f2365aa9dc3cb1ad5543674483c71d1200e46b5953b08d25a7441c88412a1954eea9d83af1d6554ee1e183971d96167c76b96a309ce164c9888d9f006254ea6d2c4692d3a20e44208da48be3154c2a780890be20e72004c009013d5ab63b4856a8257154c2a8854d194222f4309812aad1f1dacb2c568d8eda5962a86cda508e2117c23c8ed729ab3b2c4748d9e9b4b15442a6950c883716cc20d48358a5e357a20dd68f083616b4741441b80725a3cb568e89079a353c2c383b31ce2527473c80911b4a20dc440968d107220d42a9854d0c4e106c01e94d4ad5b5a3c73e96ab87923a22b47d68f07865a9e1e28ed6aa7715442a684750d5a54ec1b7568f878e5a9c01c858b0b0e166c2a596ad2d5e11a4b52969d004a00ac0188839103e527c1e283af1b3e3a746798d2b1d66068cb5580912432008c083968ead5f13fc2c383c5075e5a8aa9dd53b09a15ab61e28d6aad4f0f14b535311890e4c42a78c48729e15aae2a98551008e016c1c08e9cad4b11a4b5256a9a626) (ReplayFast.packedGroup 6 0x126c2a5852b0d0a1ffc64a8c35194e29942588ade8a9713e4399856a893714b409a43fd8ae615b4b12870d0a561a121c5c38b07fa3a220b9c17319610fde019968a87e715342a9803f18c50e2e1e683c51a9d04aea0486fe807f00e4202812b0b5218f409580390b5216bc01f88a10e5e126c399854d1912152c31c83f3071631bc6da849307ed152e0b3812b807e1cd44509585080a1cbc24d812b0e6e15344eb854b0b320e7c3e880c112bd152e202803f0e6a2284ac2849b13ae04ac39b8733007222f422096dd0a9522f63b587670d09228639796be9117199437e8b888e5f126c01f873300721014397852b0ada071427c84890c711cbe01f87690eda255a35bd28916ea4a0224dc54f0a9a320401c85b10935199601c86630e5e06e439386270c561ada24dc039025600fc3b4849b0d561a1a24dd6d5007e153c3b68c84880307ec2b6412b82565b5c01f84010eda04ac01c86550e6e1cd420284b72502071c0eb856d0fa25b642c98039080a123c17e8a2f254e3edc72144018a9a04ac2a78c80825700e432a803f0e661cd42a8854d0256516c27c8d69038a073c200849b096e32e457985231d8e118422e8d9724c639f224dc03f080a1ccc01c86550256110e27c81c50ad91006202856d007219ec2a8854d088633445798be70a4e0cd41a08e5a825700e4095852b092614cc1fbc54d07ed04ae01f80390e1a1ccc095849b08021dac344461ba7760d622a5c3fb2db61f42200c5510a9a33346688cb90caa5414301840109f9126e01f80390e1a1db4344440187163b2c93184611b3d04ae01f80390e1a13fc32a85890b1e1cdc39987350e5a06e4202812b2db61f4422484010eda1dbc29785df093631c45678c75184a0fcc1998ee30c5a4f0224dc03908920e2c1f9955c880300e4224870d0a9a1a243b58c6f1912222c646412bada21002021c11b17bd00fe01c849b0256010c01f854d18de124c29983f7917a0fd656a8bd10236296a095c0432daa04ac021803f0a9a10141fa940b088231ba1fac12b0072152c30d81dd07ee0fd4b3189d28c370e7c0958039080a186c450873d0e7e194c1b480390b3216bc33248a18a9600e40958b81080a186c1cf8369114216625c0c65509f2073c0e996bb2cc529d6b638599073e13ea095d6bf0087010c06793b109fe153c2028573272a0724095852b2cb62e02095c405008600fc6524043a762153c20280430a564dbc4db4043807e10149b789b2807f04ac2028043007e2ef42a78551099a15ac2968a7497f3194c32a8d68807f00fc5dec12b0d5611644abc6890071222e301838a807f15442a680430a9e332c22c803f111614d45798be7024201fc45ec0391b3e0f341e28d312932361a445c54f0a9a154466586e30e3500fe2a7854d0aa2332c3718039080a1c4c44586390b5e4d6401f953b1dad222ea998655281512ee2a4945a87f305d4377831a82570fe402185510a9a29dc02183f9117a153c2a68551199600e425d8af317ce047c0958cd11b96530c674888a825715441fc854d00862f9c0958331189104ae379855107f215340218039117a2f9c08f84bb15e6153c665845902561a34329865512ae35a43098ccd0c06367c0d28e60825700e42a8854d080a16bc2d4812b199a2ef47448d9f1cc2530c0d28ecb08c63b5a5dec62b0c4e38324abc54b0ca61954b318d6919d2069467644bb8aa2153425d8c48911715442a689290a9e332c2a586e32d0259fc3a88bfb0d760b546c044bb823a05e42a8854d1252153c66584590e5a152c0df81b90e4e12ec66886e32d022f9c03f82e719d2360435d87508ca30b9ca6444bb8cc6194419a833317790fe602183f9080a32d401c86630e5a06fc0dc87270aa215ac2968c2715a2295c63f84b1866619421fcd6d700870fe42a7854d1902010c0e494ba87fb0f1c6b543f9808607742a5803907f2598c20284bb12ae0fec1b483fd09611ade1ad888b0d6d274e1b48039080a2284258495f97f226e24abc73d09565b6a25dc1dd03ae152c202875109760d9c1c483f502ce5b1a25dc4bb09e20fea1fcc04303ae1d141fc84b8914316bc31cc639114119962a586390cca1d4427688a1ad4e39f2332ccef078a33ca328c525280a255a31cc3c32d55186e30d83890801010e021849b8a9e1014b6a936f24f65ad2224c5af06e1106eb3186550891010e02184050fa20ff4202840107121f441cf83690072152c20d8599197a112632881d9096d106e1b486550b310ff622c80390a9a10142d785a90c720e2c1fe8e830c4e32242b584e714ba1ffcab243fd807216bc1e2838b9d1211742378ecb09ce3b5a021c38b00850fce1e286271d05010e01c8405008619543a295850db50e2e2d8803882cf00e42d780f593a63acc1d78e8880871d14b5c84b707e60e2a01cc4050072106c0b380f50cca126c2b981c70392257c45080430fa20ff43a2861b0c2e0d9c25b84490b3122864af80f5080a126c2b981cb0392071c0b3856b0a564dbc332841b0a9632ec45089d7197a1d1436d8449096d32f6b6387510fa21a84b6e4cbb92be03d4202849b02ce15ac2958ca5882e49ec638495f81ea059c202849b0ad614ac2a98c5d01ea101424d895e93a70ecc1e28e70893710140b380f50cca1cd44e9849b0ed21db401c85532d9231724e9c52b2842071c2b6449b8cca))))) (q (q (q (ReplayFast.packedGroup 6 0x13b42e192732b1210a4213923d0c6e15a491f8751058a0782049d02303ae01741f58cad2a22139c8b2916b0126109c295852f096a12942308ae7013a271a049c05d0b8602fc10d405f97ea0f4c2ff9023005a0f348b483d522da0f048b381fd01fe024c1f58cad075249cc273858d21aa58848b5805f01060d8c8b280530efe1f6c65540ff87a62fd4103890501fe43541e0916707aa45b42fd950709da1dee2ea926f297a092c18d40ff87a60f345fa91690782459c48283e907b21dec8b280530b760d7c0fe85ff204600b48b780d71c4a0f548b68083196a18dc87b8ab70fb620743bf838701fe588425184e7196132d604183d3079a2fd48b483c122ce24141f483d90ef6459402985bb06be07f42ff9023005a45bc06b8e2507aa45b487b8ab704aa1f6c3eb881d0efe1f2c1c380ff2c4253ac25184e70442115c2f3915d0d8a59aa658d66b08ad24161e983cd17ea45a43bd9165120a0f048b3927321aa020c029835f03fa17fc811802d22de035c71283d522da43dc55b82550fb61f5c2f3877f0f965884a7584e7044247b4b1c92d522b924165fa83d30782459c93990d50106014c1af81fd0bfe408c016916f079a45a406b8e2507aa45b431a90f7156e09543ed87d70efe1f2cb1094eb09ce08841d2963922ba4b54b39477b83fa2fd41e985ff204600b48b783cd22d2035c71283d522da0f048b394a129ea0f9c2e0838d2a22435442d84a3008e005c04183a72b121364273962122d60d8c3bf877b27be1f6c3be927f156e241421c4cad81260fac1d34cab956e43da654c52f00fd218631a83e90849177e2c785890bbd17fe1e98bf525e645ba21dc4ed2c710e1610e930300ba48f2005c4a50b6e0d7c356845f0c8e10ec0058007070a20843ba881f10ce21ac43085ff0cd924aea7a83e724c2003c00894b7072110ee32385b70b461294356843b107220dc3bc892a994f16bc9304ca587ce0e42651c04f094a5b0421c437380260dca650c655192b139c22a4c59a3ba12048e147bd827e1ef4a7e49af84f626224b7c9af12de09ec59b49af84ee09e44d74ab784aa38a2550caa1158256dc55b4c378b72500a5fdc4e71cd92f9e2ac93d8977b163c2c485e4973f10849394b8988b201fcb0446958a461a525c0c27b08224e12595cbd5145e51b2570c4a11bca12720dbc3032511038e86290f3060e440206ec0dd036e038a56fc75702c2144c9f54a95816658f2541c5030732139241dc303059513962b293ed09c91ca61dc883a86131ca41844a65acf2371a4ebc5a129990cae2c2858f0d190aae19582aa93a7032cb3594ca93871a7c367497396564d4a4afc58d0b260a4caca495792ae3fcc7ea83c51fd50f2e1e583c91fa5255e4ab83c707a648b24abd20f079a47ea37ec2690df922f6a9181e08e5b0f1439648a188ba11d47f7488b85e63d3a3ffca8305e231623f8d50704a117862c685870bc11fae6e39423285d1f8e1a7876f0c2a1d423c3c69f05911cbe2d5935a84fb4c9c31d40d7961e0d2c1a78df90fe2377439780d71a9a51d4710827d1a1e088c3c3427d84fa035ca3a8e211a9a37e43f8872f1bba0d2c1a78787849e39241838b0284fb37e458782250f0d035e6fc8b0f0fd61fc46ee8e871bf21cbc71487d70fc61f2c04c8b0f03ba072ca758e690ffe39bc1e68e7507ce035c68780f301a64a1c13e40d78fe237747438df90e5e38a43eb87cb161e53ac73487ff1cde0f3473a83e70fc61d3439d90c11d0218ec31480d704f91ffe1e08e868fe33a1c1a5834f297a39bc12683c11a991fae11182251a1e1e1e9b88e808baf16e42eb40d7819e035ca6e8e748e5f2c3c12a8ddc8e5b0db444983c707863fc2393d07108ee118490046fd85b2082484446b3ac3e3e040c08f9c8d0b07fc340c0830ee5199676c86651d5a2fd41dc8e7e8cf30b544b9466597ea39fcaaa8d6307a63b6231cc1270f0e01ca30ec1fd25a5152e0699524896315642ad803e888712946e4443d88265a1a1fec10308da191c21e43f387e6409c234902487e71204235917e841b083411d42d7940e2a5408d8b1885570b5c14086d90cce0fcc3f582aa87e71fc43fc8b9e8717508c0659678837f1a7425941b98d0219e42cc41af869e18743a8416783ee02ac0d7403f8b820e3201cc3f30072101401f816703721ffc2d7856d0ad607143b6854b0caa122434241b9807e00e41f981670a5611220b3c03f0072059c07ac48f089100fe01f85530a9e03d463041678aa600fc2a7840507e630dc01c86630e5a06e4393856d1abe15ac0fd8a6715c21db43b78769138632ac6548cad04f60bd4199844306b503d607a8587007e059c90c838a81eb10141f98835007e00e43968553037e06e4393855101ea163c1fe8acd080a0fcc3ff803f0072198c3968553037e06e43938639088231746348c230962294a31cc40507e61ffc01f80390cc61cb42a981bf03721c9c2a88c35194e299419984b1192a14ac2b58ca10ede0bd44458ca28887199437e40f5880a0fcc41a87ff007e00e43968553037e06e4393855101ea194c32a8639186a2b7c359852b08851ace6538c950cc61cba31cc03f0d6503d620283f30ffe03d429586388fff1da4296856a81eb10142a88727037206fc2a9872d007200fc1f983fd0d0a1db42b584e701e91cbe2588a6487fb0ff40fc81c50cc6) (ReplayFast.packedGroup 6 0x3fbca9088e50bd2227a36ec36706d20dac7eb84a51fb9183626388be868f244c267891685bb3cfc49141ef8992232a0d2c3672b0a1d141b4836b096a075c20181cf0e7a13f41708347027a1a447db84ff034a232445488c31196231c46090710eb614f42038399119a1b5ca2e87f70e62183445588ff05ba0ada0d2c36706d612d40e795850e7a0b847db827f0b2e162c1b281ef099e234c491853d0d0e23b424e8281034a0c6c47d41ef86ce56143a2836906d612d40eb8403039e1cf427e8fb72876249449b88d9126a24740f7853d0dba24ec42e880d165623fa467d17f0f77242c29c88ce8f6b07bc3aa84ff06d20dac08d9573124e4ebc47c815f0db21ed43dd83cd0255470619888fea04b409446948f191e222fa473c36706d20dac47348f18982242a473d21d094a484a3dec7bd11e2239a450c8a11f9a117c7ea51a3a346248c8ddcf3f1185468e25e84c111913f0e26588c49f7f47ac25291e295071ef4478c3bb06ca0d9c1b591c1094a46ea473c36706d63efc2528fc29147243c42ac4c5117d1f3e04e864c8f7b0d9c1b4836b239212948e646dd899607bc79f853d1276101ca2442b989fe05e415c42e186ce0daca1d88f085730ae41b3836b096a075c1b495850e8a100c0e7873d09fa50ec26788d311e624cc48d81e302c20d1ca7e854f0f7a1fdc05980b91002228c4738163274623ea15cc36706d612d40eb83692b0a1d1420181cf0e7a13f409e86911f6e50ec25188c71166232c46088a91192101c0f481610eb60e642b28a8310aa214439587f5105e1a4c15c86dd07c20b843e7517f917e3edc2668916a2db079c0b081888dff1b5c3ab86fea2d7165c2c585950b222314493892f22cf1b5ca145165834a4592766c69f28ad1fee3fd8ecc858f1a7c16347e7820a0a1618382850fce4b8a560c169062d10fe2a8854f087d2a865508ac0a2cb008400a8130910f050420c8886a2bb007c00a94d0a1ab12743898498a18b4a3c1b750c18e7a1ccc365498f8b76263a84cc73d0e2d0fee1b383690c2610741fd50798cc64c6a161c2c3043941c62a988c0a0cf165c2c5836506d61a1c24b5025898a22a2811c23f04a13d3e2978f4e9fdf187c1b383690196100a7f5c69f2a353ede34e95849e9f05aca074f3f899e131479f89250d3a247a79fc4c52b0a247a411c0cb10453b86758924d022604d276cc5850b1e176c13e4aa186662a82560caa115825232528c2f705e62942756c7fb10f93a1ea068d1704cd3a06a208bd49cff59ac22a4e75965a09bc5824e6f884218f2736c1e90a0e4cba734cee107a63592730c32728d12ba6281851d0a2a2ba272dd41107512c7602d9368963307ecb124b0185ce0b5458e408b811655e249fcb1312ce09bc580427393ee09cc49f498d9cb62f0c58c898c9cb7396c4c282791625396e13b827b12cd316e4f0827518b5392613b89a29c4355a44f981211459383634f94589bf31a7c6eec7650d9d358ea0695891ac536d61dc91a29ac749cc1314d5f8996333255bc147156d353632a84549a1f19dc33e85988c5b343c31690669a1f47dc315920a92ff1cd425b40f983f603e24bdc97f12f6536258cc275163131064e58b4f04ea3102679c27904f62cba677d1df23ad33b61a0825099d3415c238905099cf1c4cb304cd788ee11d483e4cd584aa17bc673800504752e2e1e28b8a8cf319e4a6c4b8b876647ba5b9cb8b16e609b462045ff8b2617fa669c0c101760ea2320c7670c8132f6052955e99770c1ca76823c996b1db434e86ce8ac31d9438b873d0ac132c68a48475224d328605f82668fa3030430984210fa12ade34e84b690c34d3c092481d8d5255aa3edc4e716e91f5e123877b8dda0c7a2ffc2431135152e02682c5844e528a02fcbf507a60f048b385ff012e435402f877b1e7e0b1484c804d0a951f2e2428ca08ef750442ff454b8a9643da2ffcbf507a60b1484c805f079a45a41e0916721ee17fc79f804d004e152c8b294a121a917fe02f82c5006e01ec5fa83d321ee42641e0916707aa45b4655804700aa152c86a85fb0ef649ca2a5c225156e09543eb87cb19cd0b1602f83c107a62fd48b383cd22d20b148b290f7004e3cfc07fc0372ac1024e1d589052a11009e013854a80bf2fd41e983c122ce0f348b4805f21320f548b6916f0bfe024c2e180ff002e025c10d923d0c6a57da07fc3d317ea45bc2ff805f21320f048b383cd22d20f548b6809301ae389404c87db00b2018407f80f30ad2218440e8cab25aa45743c38bf0995717dc27683aa903b59cc2f3842107511f6e1e98bf522de17fc02f90990782459c1e69169058a0f548b680930b86035c71280990436087448284e709da13bc3ed943b103a49e40f0856910c216b496a932a903b0da406b8e25103a03c40f0803724a1207607993c90ad21e1c62642c587ce59e207fc81d17ea0f4c02f90990782459c1ea916d079a45a48b785ff0126170c1b480d71c4a086448284ed09de03fc1f4839f058a10b431b875127be271e2ee869a920b541c9af83a6903b2fd41e9805f213201841e0916722de170c06b87db074e0eac2c385f72ce6545c3c347db87a62fd41e0916707aa45b41e6916922de17fc02f90990126170c06b8e2509da13bc07f83e9058a10b431b967f27bd0b162e180d71c4a159c2b4875103c20b1493a40ff89de)) (q (ReplayFast.packedGroup 6 0x23363718bc4919707c4b2947e38aaa1f8a2b8c41d0ae1232634c9648918f1d8caf540398072364a462c0391c05230e01c8e76918300e468d48bf80723af245dc0391ab522d601c8ec0916700e475248b180723aea455c0391d89030e00a80c2915307a499748a386da3da242acc092d8919460f68650900b078c95e48018a4658323a9c1e70ea51ff69af94b88fef01ac06d426f84de0d6a1b4c75f06d11fce3b493d08fdb1dbc94e47e7807239523efc0b32ca91f1630486308f7b514c181412b83e204aa3ddc2f12cad1ed695d880506a50c260f5806b02b50ad618482b48f4f07ec74a47058e0a1174230902a8e0b40cc23b91988e071c1439087028eb7187cac446dd8062169c3ef46b3834602449d3437da65a0df2349cc8d0a4e2b5230ec0310c391a4601881030c3b54fc1b743558eae54dc1aa45e98bd2585489c83af225517a689b9143076e449a2cbc0150dd21bb4b3e45958b7618722c8c47508be47f222dc47108de116c901450d8a1a149428c8cda8b171acc99c44bf897e0cc41978af0897f2f8c1998aa889533e8489283d3227910c66208cf31c9225aa1fdca8106a50dae3b0937686d307cc20c92b486cf1dac9a643658d3e0b2a1a3d1510e5244e219ed2271fca47cc1e08fd485c724348e991c7076e476a170c11b2bcd0b762d0924f0b6e1f1215cc6130c7507be41b888111c500860fb80ab2bfd007e17582f717a9006e103935c802b00841b2801506d6006c15c81ef2376126408c813106d6006c1b282b9003e07bc8dd84991f6e0b7483341ef8572007c7db81ee85bb007c7db836706d650ec00d859700420d9400a81370522125c19e8663145e0d9c1b5801f096a561409e86911f6e50ec16e88f517aa23f414082e105690b7615c836706d6007c25a813d2876133c45988b1068e22d215cc36706d6007c25a81c70036561439a856f027a3edca1d802106ca0054464893711e6133417182dd092e1264331811924960ae449c813111da0cf447d834785021a4c170c7f30fda1e9c19188fe8573006c1b58365003e0d9c25a81c72b0a1cd42b788c91f6e24dc26682dd092e165c2c59546855755c43fe413384ee0d0a095c6091701007e00d85970b1616542c888a3003e2314494812b0a765144833892d099a247a095c01b00420d9400a836b255e228c00f88d10b2a16442c58597118a006c0108365002a0dac48f8133023a48dc828845b209d007e00d801f2bba23c200fc01b003e244c29d90670571007e00d94511225006e00d890f10aa244c09582e108460fec00d890f003e00548ae80af02f23d3c48887bb05562422170c01b0bd2243a15cc917097e242a155c36906d610c41cc875b08ee417200dc01b02f2233c15542b7a206441c1dc9110843f0ebc883401b855604acac28735003e005405788ff06ce0dac25a81c728763edc45d81d7027a1d1417080990ae6108c076917f00364e8415b87f70f7213fc3dd84a911ed006e1b3836b2876006c2c8821f1f6e355418088db221e3ca4844822b11bd0aae7db8347117d069632787e68257165c2c585950b22069415595a511561b740d2855d02560ae42629025116214f43de91c111990ae6155890e8257245c09582ab11561b740d282b90f6a24bc26288cc8f6b069445582ab100205e40108335117e131497890790f69200647584c511610ae63b2867f0dca1c5a095c1a503d205e415588ab0dba13fc2cb80210b1616542c882b925e24c6c331867f1002231445888b5119a0ca40af87550db22a0c09548018556069426288eb11f224bc19487b485730aac36e892d17aa23f419487bc85571b740d284ff0b2e00841b3836906d650ecac284b51f6e0b84348873d0e8a04f40e781d709fa22ec20182ab099e242449a829117aa0c6c47e8281056a1fdc400816285573edc46586dd06ce0daca1d9585096a073c39e82e1115606942ae859700420a44458831b116a0a0415582b9119a14f445448ab834a22ac8dd81ef899607ba455c1a51f6e15742cb858b0b2a16448d18fc3123d1b760d286dd118246ea44fc425085a030420146dd913e3edc0d291652636198c33f86dd064213fc2cb858b0b2a164447588c5125e1ed4468853322d623fa44fc59722ca4c6c38988628c1b13642a241a5913e18340d286dd1251069644f860d06ce0da41b5943b2b0a12d47db82e10e7a1d140e781d7126e232417184fd080624cc48d81a5073224e429e88d31192008400a836911da04c408d82fd205d0696379889f0c1a0d9cac2874506d20dac25a81d70806246c39e81cf09fa24cc7db8937287611642cb80210b1615141cc8179034a23b414886870cce45e2306c60d0a5614dc29c84ff0b2e00842c585950b220054098931b0cc6218c7db88c5125e249c475916711fd227e44f860d115523062cb802106ca0dac6f08ce7113122ae4558fb7121d22ae48588ab22fe24b2455c4cd117d227e49191a312523edc49b84cd11911cc63ab96548c671d8413886328dbb0d941b3836b0e621b743ad83c1113e3f32398c36706d61cc447383bb1fda12947ec489f894a3f1a3adc36506ce0da41b58fbe8dbb0f4c1dc86dc8e630d941b3836b240212948f3460d8bd223c4295845908460fec48887bb1212227c1cc809d0db917a630689170eda23c422c85370a56244448c89150f76180c47383991212) (ReplayFast.packedGroup 6 0x4dc468589231286093c73d49438e82077c0e681d5063a250c126823f11fa37cc07994d8924716a449149438e8207549fe493b858a155c2ac84a51c3a549c71f874f1b0611849b88d0b14a91d3e2d482c5094a387432b83b10cca1d3c3a081db0e7207543a38ee52496556424982cb063a4f8c346893b048e0052252c2c5094a0a7c14e8a3912864d5c6c14a399b32369a4a1c4b109b9129613f82c5076219943a081d512860a842528e370636399c4e294791cae343401484b1016e02d4094822b009a392423080730f0a1e3c92e881b283e22341408e4d091e28fa258c6c3060512964a182a104fe0b141d8866503b61d1c51c82c91c8e27142d88e3f19f602dc23084a51b6659940078204894b0b141d88665138a38fc25884a51c7533ee2e787390aaa15643a386cf189928e64a18a3904fe076c3a38cfb016a081c9e7494b929616842ce8e8a9297013409485550ab236146a880d302aa247c4a6894b0f1e130c43885d89b0b04a496b8e0a9af702dc6828dfb009a16847058d77a596247a6bac3b11b1a199267dc2a104fe2fd41278cfa94730a8413f874b03be16b4125824f17ea081491e800f147233ee6b88d1b07a63a3a51cc3b10cca076c3a387130d861a1c17f858f2731250e4a18d99135313743a581df039a4dc41258cfb049e35d491e8d771a6635ec07982550446034c4b248ef8c5223ba4a1cd850d034bcc26e42c58762199451c89c51d7616b49b8874f0e961d040ef8739128634147038363135237bc32b8eb51af60a8c01481031db237dc69f82c512763b02162c2cf03b61d1c1658dab051e07f402682c5061a1e143408dd69d6b010424993f29353250c51c83b10cca0a6414b8d7b1dca37da4a1c1cd059e3aec9b881df03b61d1c75e8ec31db203cc79f82c91d6a33ec69989a902b2034c16889429d6b076c167874705923aec9b882991d6a341c069815312860b444a24f3f94723aec2d6874f0e961d040ef87391e7e24ec102800f0026086c9d08eb09e7f28e432b8ebb03b60b3c2d68747059651cc1484ed99d763b162d68d909d873af475d85ad26e20a8c1a88d91135333ec0e681df0aaa156469980f301a626a44d284c512893af69ab8a3983b60b3c3a38ebd040e0b2c39c86cb14713af675d8ebd054e0a949798d758b5a1d2c0ef8d751b0a170c760c24b040a48f4007821a9d7b3aec2d6874b03be374c97985c31b4e0814151800f1cce4e7410d4ebb8e96077c05b84dd054e0a8c75d80b500a20f7c733824f049635c470c923d1dda009cb418d2e9d770b3c3a381db040e0b2c39c94949d6b387c1278d429d4f0a849a04ea59d4a00c40158cfa9d4b36240148d129b5b15642ad8dac9cf7351c1e98e449b5b17041ca44a5894a3954a598dac9cef39dc17582e5148139de4ff82e7165939ce01a81309cc3170c2f14e03991a380c5304d99a5e63662430c03110c1395625292949b27364c7474e4982aa3432701c4c518fd373e7478eed1b270ee475c4d5baa8a38f2685c15502ae342a207c40f19310df62aa855906fa2d426aac2712709346e71782a11dd90ec61d885570ab6346c1d243b19aaa15542ad8425076135563a587391aaa18ea6acc04d009e0f7a6aacd930ab6155c6ac83a51aaa49946ad8eb49b27156c2ab8d59074a0ef41db95391aaa49947454d6d9cf6550c7124d598e72346c6aa8d591ab63ad41db8e8a9ab70f3c1de8e7287630ec41e483bd1d4d0ec675a83b11d8535662c3859324ca09f26aacd551ada0efc75a4d5587aa0ef46ac4d1b8b0e155c2ad92c5074e4a0c68d8e8b07aa354268dc3cf07a235b2687c51b0685274e30f855b069e274a207c40f0822330a67fc03326d533ce28d953099cf508c6e3483f894a055408184d3107e1dd441b94b4997719242d186f70bde19cc44087d501fa32ea093c127028e12d2620c5a90d860f7260bc8171026219c3bc8c1698130f548974bc5882a146c9bd4b818d3a1b2a5b2d25d0ef23b7c1588dce9657180c31847cf8a3a1f3a56fc44109691b9e373844d1ad12a0e2d4868c80c7018c67f4a758ebe4e22513c09d2561271e28d843c92d70eac2fb871a9277081c98585c30169032606480229273104c5bc49378e261954a8593068d431104a1085312b1d13960b081e909c9049e2598dc70d420a42000c001000e049a49ac6e30e2d24ce3a287370d9124be9668204925b14ac2b781c7284124a619f81b0924f170c2d486bf24fe598c2fc8598924b16c4491d4731d61247e01494aa923b17145b2491b85ca2de200ac0151a1d246600a8ed8922f00544e345ff802a17fa0dcc01503710fde00a83f6922b005453a4913802a5b1a488c0152d6d09f600a827c82e700540b9490f802a5912486c0152585242e00a96288d37005434d4909802a4eca47fc0152d0123f600a967c8517005414546db802a1b6a47dc01528c523e600a945491ef005497c4211802a084247ac01527f523ce00a93ac91e30054993489b802a226a38fc0150e3d23b600a92d891d7005495c48e7802a4942472c01524a5008e00a80228b3300542cc4703866621f49dd8702856b201c40187f50ff20ad2471ca2717a9237e32e84e908ad236e00a927f0bf206e246cc135068109be0f8826e8b2311c42c848d38eae3982319c60b0c6523461998ade8e5b101439648cf844e533a20dc5590835))) (q (q (ReplayFast.packedGroup 6 0x2504090893c9a37047408f89529a2725244c4811b12b934364898cea89eb244c27a4d0b8e6a1d1431f4b5f84d609d45af4d0791ca12d2682d69b09a1340642184d099ff1a74ac344a58372129267dc977133e09a44b44cf78cb60a42675c5f70759165e1a585970ab5337e5e98bc9081a2f42628c17102da008a5e6c48908912d468f48b4baba644f41d7912e9667108493d4079ad8a01e2585c39f0dd65b3c2014b098ed24eda52bc4ab09d213ac2ad800d07d9291e1f3933c9473018402e81e0940b045c33094f893ef013c11989f69407167c92d49f782a600a403949c58b4e4d42427c2310b724b5a141c2a105051f66240884f0fb237f2232c4b92c864f32231c9c508c641cc23d904e88c7118c2329056938b41b483b49a983ce0b9ca62498f87520e9c2fb84f880c703ac072848f03c1003600680629297003467f4927801a249a48ec00d1239236e00688da92870034b38408b801a022a49dc00d1cfd22f600688bc835f00340d7492f801a59a2491c00d19bd23d6006966a91df0034b3148ed801a48fa444c00d26d51f1e006967e8273003409c47b5801a33aa3bbc00d1b851b4600686d08cb7003432d4753801a509a3a8c00d286d1d3e00688f48e97003496e425f801a097a3a3c00d11111d06006930a8e3f003438f4739801a4b52342c00d11d91a06006927e8ccb00349504643801a190a322c00d24e1156e006875083c300340f0455983ce0c94b6f93348aaf079c19787b50ea51556006966b278512f652584bd148d137626e8555169a13145a5455589962cca26eca01140612f450244a58d361b2a247c00d0322190a217c0332ac10f7e126923c876308243f0439b866654c2005c59f00150df62c785890bc50b165228a73064e28fa0efc1611cd90756af884bd0996295a006c00d03aa28820edcc27098a29020eac00d0aaa1564a898bcc839b169c75340b78b4e4c7205ac78f123d01463238c50804f163c345400d801a2fd4013400d839a00343a581df26e2092c9bf8051247a4e6a013c1cd001a1d2c0ef8027049616b4127923d040a003c9cb8dcd1b760f4c69b402783b6073405a800d0e721d1c05b86c700a20f7c12782ff0576009a0e6c00d039a2fd41278dfb1a7e0f4c70941cd840e077c3a5826703aa2fd46cc8223001a0c844d48155039a366405a800d094a092c50089f7093a0954aa18dd883ab2fd40e68bf5040e077c3a58267016a003439c85550ab21d1c0ea837d26e2092c05b86c7058a089412a8b0d1616130c584437d9b3202d425283b10cca15542ac85571a0e549cae341d597ea00341d88665034e366405a84a50e7215643a3855703aa33dc6b88d4326e2549c05b86c7093a1ab41128b50858b366405a84a50e7215643a385571bb23404a939371093a02dc363822506f9075600683211b3226a405a84a503aa127421795431ada0f4c68d41d5876219942aa85572bb507366cc80b5094a15642ab81cd1c66549c98b41cd801a0c846cc89a9094a11b42408d6c804f00341908d99135202d42528d071a36350c0138dee82534fd44c740b583b600341d886650e260b1462080b7025202d432b8d7503aa3b94a3c824f011a598475286ab08b207346898d050b4208941cd41cd839a077c07980b70456252c6bd43dd891e522a0eac00d076219943898ee503b6129426e8c411afd003625283b10cca00340ea89c52a8638ca0eac00d094a075471982c58b6212945fa82051c4a00f46a183d31c5d0756006874103aa155c2ad82c5063a0f742d68bf5040a0044009803d05263ac42c98d711d1e0eb41dd8eb887bb0b141ee809904a10f76006855b07ba51e45fa937f1ae2161c77692191b250f763a081d5058a0c7400683b10cca0f74322949904a1191605b874b0e7215542ac87471c323bb431d86c711dd0f7605b812903b636644928ed11ae237ac6978e8f262e0d8c01e888d125e3bb44088dd324ba3144115941f0c8a0ac414742c5801a366412682c507ba195ca3c85b1016a07f410384dd016e55143a581df0e7207345fa82051d4a004c148863b01e6099c15889ad1a0a381c69f8e011ab23b7c1b181030eed0f76aa28bf51b9d0b161269545001a2fd419e84b103b500366cc85590aae0f74a9382c509ba0aa43428d4b049a376c0ff85570ab236641ee9527058a137415486851a96395c081864706c602dc2cf81290d021f1c3a78d0d0052356400680892aaa394a3a7c5570ab236641ee9527058a13741548e5708da191c1b180b717ea4dfc726858505ba553c72746858aae15646cc83dd2a4e0b1426e82a917ea39341e98e628d0317bc73143dd894a387c1548d7e858b16b4102800f1b5a00f49b88d9917ea3a9416282a91cae34347268d4b1c9e0d8c081846d0b4e013c1b788111cc61a146ed95450782394a162c5ad040a00f46cc8bf51b1234cc1e98da083b70b140ed8e4707ba38dc15486811b050f7616283dd049e351c72282c507a6011471c43dd858a39142c385b31c72155c2ad83a5077238f20edc2c5094a387432b874703b60f7405a820705960a3c1d886650e721d3c38986cf01191d3e3a081d5063a55141268e3d1c8a0f046a343dd858a129470e83b10cca1d042aa855903aa16a43a783dd0f7e1c4c2478e451c72248c1dc8d5b06391d3e16283b10cca24ec2478e39094a38743a78d830cae) (ReplayFast.packedGroup 6 0x59e4ae44c438676493486a42ef85de310a72dc2e905ce29c2686d1ad232e0f3c8d54ab5a2220f14881471591ea12da18fc24b2b550916122831e87630ec457f852115d508265f88ab50e2a082405480a30b5a17942e085bf2b751c5610480a9156a17741024209956a396c6868bf505f2082472d80f7156a3764b02890b0bb617743b38b330d0a1a74340931906421c5427f84051f6a08149688011074e23342738899187654c46374e5ba6e22ad61048767269a18ecafe945f05f2377455a8b56889b0ee48d2420984121134727c0a925cd340e8d9919b078a46aa113c11303c1088658782270442340a724c0a9040934265878df104463422697d1011e8e088c84e4a9d9d7a2d04a988b2c889b082454e844d1a1b4f242d68e8a8ccb3d348868223214511365f882f9089a09445fa8664889b2fd419082f904122a7407b96050c6e376474785dd0bb61084202930f040a4b4466d80110fae0d040fb81ab1f6a34341d386810a66139c4b9844c973f090c9be4b319cb60ed2571ce1107a634f254ed371041124663b586ca8ccb58745cf8fb48b2b19242ca420985f22b8c9b186650156586448c8a9d0c7a39bc202824d17ea547c9628a2f0a8a08245989435236646941dc919a82db05b46e74919849e199657182f9156a4c3c07b84212c661994128831b17ea091c9398919145e3ed248cd45f0ed6246436481b918af195cb304665956a4c3c571936305f2092c9a38665145e2d5a332d45f0ed62464364866503723fb2104c545196634bca1a820918ad34be7a6910d046246c266dcd2f04092ff65478b4706662cb25cec76b0d912b8e17c8a9d173a02ac5fe8a2f049a18f49be840515c532ce8c7910104623d1a5fed619173b2a7417c8a2f156a03dc2108bf5173a09445d8d2731f692e7655a82f9153a28bc1a08021268e2d5e55e95ec95c74d1c5714ab5953a517c01b8ab495c72af47e18e4e957b3c34afc4ab580f6016c75a4a9d85f23922419ca9d10662f041948c06906720cc1978bb0953b2b1c4198abc8763148c2938cc684130ec41998bfd16ae32cc5ce8cdb041209a473143b1956a2a4c5718a9d1fde0ec457b502583ce4092827c331204b1d5c9de4fef953a09a45494fe5a7ce0632756cc8d15aa30ac7568fe49fdb4ba4b304fe595aa4f1460649358e3a24d42a04b3196ae2a4c598833305c53f76a2f8fbc9fb3239425b4fd7954254c271bc8f11c6d3f5648586c32631391e3b389190c76183c7234f6d87a60eec7b64da7a642369c99984629f9b15743df4fc7954a2edc1998bd69f872a84ad44fbf8ea224ea7dece7f04093ede34e8ddc9f4303c407481e097cf2f9c2ad4f8992161ce27bcc76b12313da63b3871a9ecb02541d34f5f83ce0d6a7a7c8ef28f93cfe39f871a9ddb195c4784ed9ab5a3b62772c20704321d0658787409db356344784ec39a763b0a768d4230b8255f41c94ec3a846512c1c64ce799ce2072760c28905f13af65a38b410a3e2a3a679c31d02da33dc18c4a4f869a239c01181e102260b32497c4230a8911366378c7519e6309217bc75d2ba10bce49796750b310bb600f82f305ca0bb452742f397aa0bdc1798a1e826b113409a4ebb8696078257dc0150e2d14062808afa9d7319143a8849c9d6b5044add4ea7812213bc1d34ea5ab82008a747c91711fa23bc3654e8b989a384c2f2459586be165273fc5b10d8d0ec61cc83b09cdb39b47de4e7b968227fc2628b3c839b07348f04e6d878249120e6d1c7208e07348b04e67a3223ec41e991889cc70e643f04a6594ca207272bcc4d2b9259e440e4e53a23e3cac115908a9c9f28bc5968b4719e62d02726c5b324f9053e34e814e9c93517ca8d4e47802a4eaa349d4350d2539162d0859d225d315e62b8ac69c7f055c0ac8ef88d471a8c1644e3d83ae49e413348a982be22a271dd41d027538e60a9848108fe3d7a23ec1531ef211f47b24dfb9bf62fb271bc5fd0b3138ce47382f89c5f1ddc9594e258e9656026ccc31f0dd23662710c91d20ed387e0b08c049c3b23bc47a849c9c33195467f4e138b8259d2703c74903b212e2700c6e9063d2436050890c9bf729fc08d8afc9bef50bc6264df3821e33da6f7c6ef289937ae2d886cc9bb71d9c31d4dd9839607740794dd7aad238845374dd391de218a388c70b0e21373e07780e703c1087602e821c9a8f005c6a34dcd93fe2d042658b3a9b871d943e34dbb8c2a0d3c3b5869b0ab536ce57095749b5b1d0410e41278366049a6d5c47d08c5369e23184812641351e0078d469b4332346d08c9297cf2f9c35285989b43133c5304c49897a30ee61d8c3f098a291225ec4bd099613046244d998dda1662206c9c1081a27226c9c75126091c46388855a9b1b57648314d899f0e3e3c1dc8f889b0b361423e847f234136168cd84812369360e23d9034923b11dc23c847324111a9e48e83908d471a9c35185989aff17dc2ad4d7ba8ca1b326bacbd5144a133c5ef4d718d761b042ad41db83b630aa6acc1591ab135b698793009ab749cc1da42c38b960b0a6acc1571df93546af28f469a971d9438b4d478032243a6a1c7630ca106b60e881c9035934fe0ce819503c102d623b81551c16187440d8007016934de2ae84d0982f1ab423a8c1724b134ce477859896d72dac4de4d2f802633da68dc6f50df6448a689cd131a36)) (q (ReplayFast.packedGroup 6 0x282424c86cc89531d2439d86c8861f585ca088b31006e4dfcab088e70b120c3a24cd6172822007c58e82f91b8e0d345048b3100fa03a449795f3084a187c2128499080635c42544a09a8220c0c176937f28f23ed42c38ae08fa3572417f42eb85d62c023a9cd890e9f36341e083d32095007ea08801e8d6b13c41d2401f8d6a37ac35a801f2c2e39cc598807d01e200d403d82ed1be23e6c3a58193221a0f5488846b5803e585c7398b3100fa03a4078803500f6015c3a9813706060be434f93ff0e9e5564aab924d03261624a478496803f2fd4a3c801e862337942c98c94803f007c6f582f9003e37ac00f8b31125e0c4461d86c50d6a0b946048cab07d21f1a35ac3a905c90c46b09801f0d3e1ad4363876d163a371c68f405980b24ea2187c0f101d20d3434f87d11f420c3c149831104a11ad69b894792c2e007c598807d01e2128424e86cd29064dfc9b4858900b6015c3a596431209175624e84a115c2139caa4401f803e4fdc00f8b3100fa03c4aba8c7d083e00dc9bf807b11ca161c94684b90baa1d243a5401fa8f2007a114d2490cae044e089810f1d760a3a00fcbf5125e179c59082ff093a1ad40d98bd51f3e00dc00f9561045228222eac2e50baa3022590c34d166201f407880e9094212743a8803726fe01ec2c4805b0e96371c482c4eb08ad126641189051956126216ac4f10755007e00f82d516413e7e8049113054243ca6b4d00d1f020f4c80d4c099ad23e7c604912a9ad335a41e783d11f5135a68a883d31f49357e93982e4946735a41a044a995c212742c9839f08ad0b966af84a885a70bac17282d31465459e2378477202d44de23b845d20292cc65fa8b30a14723fc9d545e18be617dc39c85e096632ccc9bf85b10b0e00dc9738f4d163a428c497961d060644dc9d58b30a26f4a1489b83a8a2cb1d94364427384e6281a8aeca551796046c5674deb806e4b9c6f5937ea29b440c23b9008a27310546615137963a1a5c4d64d7fab2e23ba278c5f31afd126627884989d6b0aa48ab4e779cee582268fd55114a9216eac4885a99d733ac68f87c68e9f0d343a74e7789ce4532132c265006200bc7c04b339d6a39dc5998bb68e9f558c3a782cc84bf06bc93b825e9b5b1f1c6d650d59cf6076c13b947a8e9f00d43a7952aa1472fd41da43098f5e0c222fac5f90bea35c27f7cfef20190bce9c582f296635b145984b03964609c4581509d8a3a2b6a846c72b278141e61f394b725f541c60e48402a0db381c5f34d5b8d2e356a7f6cd631fd9357e6af93db1f51216e42d855a9abf0ee46af5067ab120ea41d386eb1ae13fbe23091289f834c1444c4e5d8a8e549c24e4d5f87823e7a36ec535036108a6114912d22ae406436e90fa9117090c72e47ff9f82222c3ff42298452421c8468ff50dba425261dc58d0b0e178a25ec4bd187529e69399380897b116425e84dd04ee357c53c8a7e9abf13046af4c3baa5230ec13b84dc96e72dccafa490fa822585c48795f29fdb541c1fc94bc9f8712e425981470f951bf637e8b3a8e9f07dc3a74fbd964e2cbc1938b529e1b510c56a4ebd95762bc41938ac49cff2bac57384c513dd39be0e581a88d6b1ad488786ad2225398e47b826684cb3e7c016900c80b351c402c946f017e099272ec2130b313926250849d0a56115a3fed4230b9a1ff26f9c7570fbd165e3b5859689cb141c2724cbb853e32ea348c46b0d2134260ec8df28fb300c43ec4937890a24da36ec4810db917fe2c385fe88430104210422184423422585c6171615388620893789bef139c2418587075600742c484548e83081c3a04db5841250f26d9c75926cd1f2611587c89a1b34341e28db49a1b46a41d791ac99d311bc6d9491d923a33a2681cd0d1a0536ce23a8e2099f7117423b9032949f1274250853308ad24be104807c8dfb2dfc61286fd17ed108e67d826b04ea2dc2104c42304111f469ff8a4e84131f4449782091c8d0a260af941884131f442ee82891c921f442ee85db125e082434f834d2c0a1a12144c7d104121a7c1448df6925f24bc10487d105121dac9a6863b1b6605240a293691c4b23cc9e44db38d3e0b34986800f1f7924be104892f029205144798209125e05249b493c896670bc4510492f9c9e1f443b58b3304121a7c14482cd0bba176c6d986350f8e244c42d834d1bee4c3c712892f1caf2fd44474e2580421ed49cb4df7a7fe4da26d9c209069a36cc0e781c72b263894ac84db38fa2082434f82892cba0b34550d397001e4b9a145caa105151f4614482091cae3c3410480a901460a2468587d09b570f3c8a147d18606119e47382c8851751ac618428984120a2c233876b0d3e1f441448e7f04f92e7e520811b15851f4634f87d100263ef23e8c69f1d621b1a233c46704120a2c34f876b069a18d42cb8ebc88cf18f4973937127691086aab858904090e4e2338dab24050a2e6fb8e5d041239bc2108d0b0fa2398c1c9942326be09045cf80650e5e170478688f30516042c2d48db29e9b3d347d493751f453d367a6912707a6451a7a6c3cd078e44ba786cdf7084239bc9b880f687271704165942f02920e4a731c2bb057a20ea55acab52211343668683c30792467a6fbc2090606398c6fb4ebd9246004c97342ed85da3ad673b8b149d1f311419a8ac49d1715242a284eb0939395e2108e569cc7) (q (ReplayFast.packedGroup 6 0x441c96286bf0d664534273844e8847108c71b4391883a18d42ed85dd0ede082434e8cff28ae195447e846317320e44489856f03961a02231c69d2c8655340ec846287230e445cc800f002e139c29780af1f6918fe104863f0cca38dcb1846bf879e443231fc2210ae6107420d82090c7e00fc3b7929d08b218d42ae85370d7e515c2cb8493090a0d04396844f1a5e38da35fc2210a5615cc2b48209083618fc2ee85db0ede12942c9841d0c6a1d2435c869f192a22f4580824d1f6918fe110876f253a15cc20e86350836176c34e8cff28ae165ca2c848d090a0d0439686651aa227fa2b9c2210836176c2ee876f041259742b993951a1618fc0e394570596183c47884a50caa1bf403f8cfb229a347c71b441b97ea106a227cf29220a442c804908f107d106e17685ad0442106c5de96730c6a1dbc2f2844f18fa17042df8e132a9a12cc83681c709d215ba227c221083618d4b398bbd0bca4cac2df89050ede4a7420e82090d7e113a482c76f24d206bc133823f039215bc74a852b0de1113e22786650e2b2d144ff84c71679199668f86651a75113e2958537074a491c2278b3f151e2cb45a38e3711a11afe110876f253a106c2f285bf265659cc20e892d1c260e940e38e95089e3ed41278bfd2315113e68f8deb1a75106e2d682210ede15cc0e5962b0eee179216cce130b32244438a42d391ea113a147c88b26c108866d38f79120a0a3c6d3876b083618d411090c10f8e2fc2110c28f044239ec58a942f05b108866d3841b0c6a1ae42cb828f0bba3de43b5822111b61afc9739269094a004c4af82d28837369c2ee8f790ed6342c31f86cb0c1e106c25281d4851f369c7bc828f120b2c7c31a8905122d2c7e2ee8f790ed65974685863f2606565477686ca922f1dac86086cb0f8e245c6c68218920b18d41038b0f04121dac35c892711de165c1c288fd123a4d7c213441b9ef21dac31f927b1c3223c2147cda70ed6241473d869d0d9650bc58a85dd1ef2345c31a841b0b2e23f414785ff163e2c1459282811c3643cc84b88db04aa434a68bcf790ed618fc6e6860f094924166d385dd1ef21dac69d92d125ce2fd400780110026347c68b86351c7e430436589050f8e1a7448b83b90bfe36242ea86fc9a2f3de43b58d0b0c7e49ec365860f11e2345c32a84a5037e075271fc2210bba1dac35f8681094a17dc6f54e379cea25a26f5c3b91b11369e17693230b5a17942e085bf25ce00445fa96732aea57b46268d3b1a3e50cc1dc83ab1b1119961e786649b1b090c1c24d89a20e42841118f4a9a773d4485382232221347e8818f490446427a0eac1d51a3d2e661c68b9919fd13265ea84c9099a28aa686cd0d233e586c8cb4d0196663ca245eccad1eca0e9c00b88bc975338fc5d44ce9876e44f264ac49d1c9255b42aa4bb18bf21bc25d2cb3b13fe13345a24b558412179a2e4d6790b912cc63898548964308242134b018e7a1a6471b4a338ed617742ed89170d96236e46d86be94374304b2545c9a85e0e3469d85c905950e162e18384942f50bc5174177802e00640bb800c941300ac03749d9805600c477d490588ea11dc81d46c99b8e241233ac8170d5a3402337c64524710bae33a85790cdd0b7e0f6949a85b30bac36442d385a60b7c50f82d914350b7e17882df174924769cb801912bd24163cf92752c851afe35f86b90d0a23bc54147eba5021e7c25984b50b9649d210bc7eb042e508c10c814b2ce9224e087829290032bac61f83251829140628685170a0112fe25f8e8f17750cd64008c31066a2b0a42ad45b14650f2e674891c865b0f2c75e8c45065a300a400c331065e2b6a282cc3118561414614474b86664092396d46b13b22f5a180c8930e5a0c021e5cebd06660c9460c43018796481c1e68fce834b2004575419788123262075d22921de48540d2917a80f3067c0cb81e0803f01f4104801f069e57cc00f834d00c62fc46f84063a906007e00f958100ae01f4019806317ea01e400f807d01da2c64075421f8942241424e40eb80f203ac00f958100b6015cb21807d04124352075c079003e560402d80572c8601f40769617282251e4b098b510baa347a03cc0790602007cac0807d041203b4075821e860301f400f82092b02016c01994112be6351c3a295ba843f57cc2b987371a8d01e65fa807d003e03acac0874b00ae016c076803305da0c042b9856d0e6e01e475383032206087c884430185da55d462695c915be0c0442a91031eca34324fec17309f9270e48984f8921f189c80d4499a232452487c90cb1976451a23fd00b22460a8487a422796aa126450b82691499043e087822688c7244c2ad430fa016445489187d921e901663228136803f0c3c02c80352c2e04dc739801f125e4a7439b890e861f118c6f5846300fa0c3c17c446380b200d403d8057003e2c74497890f0e8a50e202ccbf526e201621c9cda708c611fc1c94059a8f20162078c76d0ed21a22074c76d1385016603e8b3101e2107c074801f163a24bc4fd86cd05da31f46e395f3176201624fdc30305f21db4470c69f0d8d126613b88e081e351e49b8849901e212f617c86cc893303a400f8b1d125e371c25e40f1aaea03a69b88499141201f43b693730a562cc407880e928f21db4366849d27565964a418554893351e424c46c993f60b444fe4499a6e2) (ReplayFast.packedGroup 6 0x2366a2d88d897d32d9c5f78271178d2ca62ac8b2895572aac5f44fed95ae149c6484c5598aa03ca7ebcb430c062d1a2cac1010b292fa6556851117d13f3e897915921fa1f6480d4fc7a262431c87b8cbb225d24fe8439093212a32ec83f4269927e09a222bcdc708ad3eee115915687870f0c89744f389e60e9a793cf1f1e563cf465d8f269077052441d4fb1a1ca020c7e94f179f6247126afcd5f04a13bb67768231044a3c5a7d8d20d22de438c65d920a9f570f3c1dc905e9eeb00742228fd8824f371c0934cf79eea33da27bc98f09ed38e69b0821d04c5336e778822b1f25335600c8d1695032a044f54b5fa24e11dc8094b01a5d20d0250cc03b026d073e0e7930692e304b45bb471f9eae088c85440db83e24e0c06d412d825a1c7a49fcb5f127d09a64b3898504d225c24aaca19082a255257dca6314de10444a4448f83a6123a4b5c22519a90fdea5283f6872349cc1c8413582de04d24afc5fb12bd0c0627f8300910f1d7c44347b783ca1eda280d47519b511f671c847c891f0714247440f812225aa16ec35f05b910363b28afa87b70f6c2808b008387070c207840c883335d40c181811f05103e20c840e825f04bc09680229aeb40a48c6817f1f6113262648d748e3f081c587871e942f1cd450b47a39f561e8a41fc83f22b53ece8809113053e43ca7d5cfab203a0a8c8914fab854a0a9c80547a3a202444c1549008851b043c146430983ca105c04e87a283831d841ad87bb100e0704184437586ea34ea555c5030a3a2aaa62dcad515a213144f64b5b84563fd24b7c96f18b62d6a7d2cfab1f4d3e7e88f86ad22453e6e00989e1a9f2163ca7f49dd93ba104c20a89e09eeb0d2c146417382e613f21f6c05b07d93d4663885d318e50fdea6f83f69e3b11d406b416d869605b2761c76926e53aee05f935f1b69265640e8ec29303125c75d8456913726544c0438fa6be226a063d5c3018e032c1c74eed9eea088c85e489b913659e42c294a89d7b072c2b7438b83320e2a75dd5df09413a9e2678ad88187030c1304e8fa12245141158f329ceb08941188f1c9ce7490c20b8413137138fe44d9422949f3ae45274e3780220812133d2c904cd3866537894904f62912709c4a1092e04349784deb9a0e31f26e6c1fb2bfd3616a068ca108512eae5d58d85137609dc4cf4823a6be541c4114db79fae076a4d7cbe1135e2eea6d3d241082657ba5d5c969165a09ec5a14b6d80764a44a958109062d2c0e9488ae996ee041c0848dce8a132eac5db832515490696574850903492376adc8325160623741348b6c960709dc5814a8b86462a2a6c6cbbb18060ca45624d898a0614745694d8584f209d4616489ba6be59e444d963f04c1360e25f828b0cba0e4a69dc53d125134bea708ede9a3f54b49788107059906a60e881c90351345e061923c9a17316409b88e702160b3267fd51f29e60eaa671cc2d19220ccc56b464b86f6192a4eec9dd082e338a310c6210ab5032606280c895730c8c55c4cfbab8a10a264aca17096d064e0cd819303c13166008947e8c431d043104bb193462574192899a865b547c1964327864e0d525ccd4130d1e197c4ed4b5783c20c54449412b95da2b144ae812b15b92cf647382cc963f2aa42888bdc8b230064a7f445b88b616420d2cae903492c4652a8b3b00d626ca54ec73515391976a8f8b750cb916462c8920908ba48ba32ec319062e1974a854af798b2410a284c5090a462bda582c16b09ed2c0657f850b15ed2a7639e874517cd29c65ba951f2499045608a960a9467027406e4a178e7a1d143a48be68227044c148495f812e0c4c124491d87760f4c91145f78bee486248bcb1115120c94589491184120ae615c863c921348c4998906f08d2414a27ec91309f924161e283b323790ae615c8426917b2ff454e483f907e0a9c14d9020907f412414c91628f9352946db42e994e229141748a248f3f52f412846fda54e09ba35fc459260a25ca332d51923721be48d9463f86262ec22ffd12322421bd488e457389e24a9a256d1bf23960ee48ec44639e360954792444f812e3fb2226c2550f910cd619a8fc6883736148158d8320750b1e163841b07a20f4c8d9441b9f760f3c7dc439193b6547cb1c4365853e0aa480f426f84de0d941e7844c871704b40c8800d004509be8cf91b3076e46a201fc26f007e517ca8d82ec84df00fca2f951b2c6609bc104838b0ede1f8c31d8423042e4c3463e92e1253a52921c5c03f28be546c1378c4d2bda085c3f5934d0c2a1d9c1c584b903ae4d849d0824b0e5a32ca1c5c61507161e7c25693a12b3d09be01f945f2a360bb401f945f2c660e443f1951b157a1dbc01f8ba5253a09ba1c8c03f28be546c1c88a1718990e4601f945f2a362d5a137c209168a2cb44b48b05151e02743ae826f10161e847f3840508164a7c59c4385815a02944844365a3360ef48ca42c7a33e466c1ea8fb2851f0b1c5f8422186ca2fc201fcb33007d01167628250807f00fc20d85dd008900fe20d85db0bba08843b7803f040e2c7c5878635122e1ae449388ef0b2e0e141c8828f03ae24943c34391883600fc58f86350bb6245c35c85970442081c5878927070a1dbc477891d11f900fe20d85730c6a00fc1a792690bfe28ca01fc63f044215cc20e841b0aba08241c8803f0846440c88892e10772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114a07dc0bf01f527264e4937b134505a60b48b99062d031e063869688db4804907846d20a9271664a81d917cd258e0aa90a6841b083482a488398a24bfa438c8712aee2a22438c11b2b39218644c849d18e520fe00280470476094c10d47bf97ea4dc422547818e6a0afc67b4287850e220a37eccb3045e08b47ab45dfa5de50c46d64497ad62125a2ecca9d096516ae71e93ce80e301c4790926721d6437c0388f21078a0f4c87380ed1f3101c606785ab210201345fa90df0056177c87485b90456168403887850f1e49744388edf0bb20ac435582ff145e436a2efcbf521be3b142ef46dd8902271235bc07f01560942339c5ad1cc116ae5fa90df0b56437412785df9f320f4c87545ab8b560c8412845ab8bbe00f45fa90df015651dc876807f200212042d545df88b22fd486f90eb0b4a02ac2d5900126ae54b487690d70dee192414f8673110a206492c45aba1d600f42ef85ab21ae16446c845dfa192436c1168351292d16ae080829d17ea437c2d2947721da1bdc324933f0ce5160636685808a6b54449af9396889700fc2f342d7809e5a2202fc05f049e14d202fc05f1f5e0b5c762918485af2fd48b9805f1f5e0b5c8af85cf22c6093401e844b28be58cc98c8b9d06320a2c0528467145d112e87f91870c520b5c8af835117860a8c225902680bf017c8c343f397ea00fa16bc3f3230e0b5c225ce3100be0f141e78faf22fa467c8c142d7a30e0b5c8b1824f08950b5e29a803d25ce461416b83f397ea45ca16bc535204e018c7a2918707e6082405590ff046218a416b43f3a30e14d40318f45007a0c846c8824d0b0e43fc11883cf0772460c8bc8091293a33fc95380af07e614cc6e58fbc8a6b461c225c05f1f5d11162739506884f055423b886086cb39d47be42ef85aa007449d405b86ca0bbc1ba81ad067e14ec21380ab015a02942d58fb70a6a016c29e957480b74f74a238fd900b6112c22293ef0df9016e011805b007e10b229ac1ad0b563edc213836505de0dd4681853d0a6a4fbc9538d0c8b5716ac19f853b27ba14f40ea45ab835a14ec6ee8c4c884f0bbc1ba8427058d13260208d72884f0bbc1ba833f084d0d961778375035a0cfc29d96350e3a48ac0e991650f7e13242d58427015a02940d18fd9036620fc1b295bf207516ae35b87be85df2fc419f82ef2c6a19fc17642ef835a37e429d957485d30ba42d58e5b05dd16ae5ea82f51775109e7da84038f0209421bac40328ca0dd2201c4031a761f02201d26306eb0cfcb1a87c081d703ac8ea42b385662e8a0e9c735213106b676285ad035a0cfcb1b8426835b4bcc0d692e70022074cb11837483a70cfc20181d31cdd100e0d685df0d720cfc0d887070e1a156c3bb95fb00290dd619f84270eca426419f81a90dba0dd429d87650d96520c38b82d5080610941da4375a67649942d58374884f179c0d6d2f3084e4cec0d644279d8a34ea0d6d371067e00fc7ea8bbd28fa06b419f82090a76109cb159318835b4bcc19f85ad035a36440d448eb9ec6088c85841ad867e4bcc30981ad0a7a4cec47585ad0ece258c2f296730b82100c3c092a704a123ae2d68fd5081f4dfc01f41ad8c261d9c4b1833f0e3a1c6c49485a911d6103c2e081ad08053eae48596329a67009c2d88d3291131c7438d80270b6223aa0ded66d1f5641441de904a806700cc076888881a306f4068818aa36b23f4b1745918b1216142c894f8a36706cca2d941680a30d8c02851b1883a49ea0a7c7c7029d19be0d1866e964310943f68428884b2c8421251ad87321e644178e20a35709dc178835a965718242048b2aa34b173c36751a38c62202c3d088312796037a8d0c01f01ed03ee00f80faa33f068c581448f81ce123c6e7519b8a764f5a8ccc5ef04790a3e14782ec8ff71fec751463384e2578c31940538b76014a79fc7371e7d32962e08ca48cf319e44ef47cb8ea21f2a496c52b088224b42b7873d2acd465615092f4a2ff4974a9a517b871212e284fd14d15b5061e0f2809d030d3dee84f911e9e1f4bb47bd471f8e3e08c41128f0ea2db08245094995a84626520d0c1a1160545ae0fd954aa2b714dc38e514d8a4e143c569513d83f6030420f80faa20f082452e841314b544169c785c58b8a4aaa879cc2d15ae320c4688c9082270aec0894ea795b22b4426389ec949f128469f88e5149d346e37c8d1b22b1196e8a886f722a518fe32d863f0ab5330e4f68ea715a908360be8fd280a70954029820c942b285466150ef89e2334a86ad3c70bb1177e2ef947ca16742cc50450d397ae180c5e947178e6e1cfc38b44079936101c6614cef99de58b2865c6e5217b1da438b504995061c1c34045098a122ae6824832f1571429e0268a0881d745ec8d5829701d542963728d4a96b740645ad8ef8a1432a3c56c85d315ad427e866915721f644b48aa9019090232ea50aca15187d3d467a88b3aa12f4f9c8b6508fab5e566a843c6091129009e2c28026a0df031c41147958f2a048a836cad708262b52793cf271e753d0665d8f40a0533cac845804d2051417e7bf82a91e0940968129054a09342945615029a22a3cac4eb911e9ef745547bd8223217d4096154920ea043104c5e84a09941200aca69501f84ee2a8a7b2c4ef1ec9247648e83c123dd39b6736932898ab082420292cf1b4d2fbe1048c5501ed) (ReplayFast.packedGroup 6 0x35c3a88023238a483415480ed1ec211e40aa8f17040a29c42c884f3146206ccb27883a8207483487181ff0232471406b890923fe3c5c081928b021e220474280228b9b040c154933f251508f655b950280ab01547f08bf5123901c62b3870d0a910156378921717ea47bc1e7921f00e201548f786a520c200c42d2847706de205c433823d243600f412791d1251651dc912423da3de1694830803108ee0dbc40887d5007a093412780af21d2474404085ef047a0c14183870080ab01c45fa91ef0de2485c1e7921f0d4a41842d28eaf02f206540ce81a723a2015491282a90b99015612680552436121438c40559d5e0154348c1550d211c6623b91d10cba1c647b58155084e29141918a3e8e333abc4a545cd884e015602a8f6a80e32fd48f786f1242e0f3c90f86a520c211dc378921701da3dac5fa91ef079e487c3529061019e169470581551022429c50487d5216a0014023804f2422173410d8253049a389c0384701a49a45da37dc48327711bc65fa8b8a81f703ec9aa46a58396467a347c1ed235507760ee90ee8ccb004c7ba44e18e861382211c7690845197e3b791b089e71d143c042458d4a45ea062c0c52c9905c60b88244812b0254279465b86da2d42315c3211b05188e0f98886838309dc0e045ff869633ca2f4c1f712190bce70382f289c3197c5ab44a983962c0a24bc5a911b502de15380b6802b0054b25448b973e2eda0efc51f0ebe058436b81df0c561c0222dc67f2c9510ce0fd852b2c8d108e3718b6884bf1d8c2ae81ed04120cbc173811b0ca2097ca988099100e202c20287af0f7203dc27080692835108621182092be510660d684078ece24421c8c0b302c20e640c387b3105e21141f1872b10f50e2e1049424832f101c2098196870b078c0f281e712890da620c8d751f7205f481a429b966622f2131c0bf1cc5097e5c7880f191107660f6832f0f6226a203bc4591f81018603b907d203a076483d862900c208761188b4283b32fd482b907d1d8a0f4c7c841c3a93a139c2c98cad08aa36bc3a8419181da01520b9c3e725f505a6472944e80ef007c7834061a0fa01847c88bf507a6415a030ce4d20fa018483283b920ad0186726907d00ee18f412690050bde07fc97e863b0ede024483d859d003e3c1c80e82310c46415c1ae802b079e41dc0b4905b29b601842db886b10de0f6442f877510320e9c6e4836f09ce10cc839416987ce109203bc5ad24ca0244104907d20ae0f14835863725fa093480e8da3079e41dc65587770bca108c3e38e3880c31684118950124da536a02bc0570a4e146c56a4057a13a323202ac077294e015402b8d3e80bb081c58794a500ba018469f4165802202440b9412d83ae0b2410e40e38bfe346c32d40c9879e33a2061d0f522460a6c880408b90222d944094067a6ae022c126824f1b221624033868f16ee068c0b4871d05f22fc4332896f1f66038c5da406797ea019c06182ed0192072c01d8b77034606440cc80a5025a01646b981d88193030c176806717ea4bcc00f9357011609341278099157a03243a28263135a0da479491132222443c88186f7182d03261c28d1e8187019c97993570d99019e0e1897103860c0c34f8bf5003e022c126824f039600ec68f81a3033202940b287bd025e0e2c4738b3d0186019c21089ad085a03241c885e883870c0c34f8d910b12161c2c28bf526ae022c126824f00764fcc03f8d73197a530468581a303220664560821b0e3a4d7c27b86f104be1db422d81c3085610c424c43f1a1f645548668cbb22ad0a5e7d98297054a017a1b4cf2b2202447c89182330d5e2d6459a896d23be1d849548a95161a4d7c5a4408b81160bee00f83f281174bcca2f82fb00762ddc052808b025a2cf417c408b83320644979945f2c6618f40e5803b14320164a60810706061dac1b3855b07e2022a17dd2f32c66042c126824f00764bc49f981a313b65564149924d0b12125a0ecc26f1a060fac4c741cb869e1d240ec93570e9a122c06b8369049e072c25486fb0d661cec38c848705f612dc4bd473b8e860d2c1a790bd0e32226c4bc828b13be19a473247199c220ee46ff46fb839601fc245824f06d24d5c3a190bd0952072c06b834b0e7614aca9092c50516397c1dc8e5089532e8c1b441cb83960da439d81a30add0da612783690e9a4d5c0ec8749069e12a447484b714260bee17d8b5c89534d5c70a84a909163c72254d475049a12a46f68df51baa32ec70844a9a6ae38521b4c099091651d406b874d26ae1d0c39d834f049a093c38c84a906d225f444d89df0a363b6c715829f1cb10da639d87430e320d2c1a78e151bda38246ea8df508f61be41838cbb183e2674610836916dd12a6127824d28ea1d349ab834d17aa4bcc37d82cf095228ba37dc73b0e861c641a586fb1c2a37b46ea8df5053e1be4a4346fb8df60bec70d46fb8e861cec38c8c5117d21be437d8ee898a30bec71a4be9869e31446f3829f17d13146587834b069e09541838b6e97ab122c06b92f3161e38241268de304aa033c76991af003e34825d1c73b1d79122e24593570e761d2493286c6891758ec0ec873b03961d242458491096e15bc626474d8e9a1cec979863a973b1cec1a68749295928d651a81da8ccb19948c9918d0dea46425ccc22b24d63b7a54ecb3d059a02a49e44453824e)) (q (ReplayFast.packedGroup 6 0x3d0a04dc4f31d6231040d8823f06263da4adc406f81a6088c5448d6d12cd001607e809325ce00945fa92f300de026c258800501a63f3a04dc06f290603f404992e7004a004c7628bf50b5a026c05a915909e6302204dd2e7002601bc07e8093004a003c7628bf5013602d606980048137169c34883c72296451c1728c0909ce06cc3308ca508ad01be03780fd01264b9c01280131d8a3e5c182804d08ee055448f80b50f0a1e2c2ba85a724ba1ea47f9820f02460ac408092491f5901be07e809325ce003c762951500de3eb43ec87b080df4b9c012809301fa026c002c15508ee0012004c7130de10016004806f000a001c3ca809e80131e2c3c487a90f260024091409b97ea4b9c0078025012603f41e395150b860d7476280d30136055423b81810c3a048c2bb857b0f4a1dcc3ea804f107e433c89a914729420b920c0c10121f903f697380111d8a2fd497985ad26e23c147c780fd0302406a07ed2e7001e4bcc07e8ffd272e094c7628f8f17ea4dc47828093004a0044801808320364d7c069809f0f221d3c3ea83a90bd608ea07ed2f301fa12c4030418181a641541e881cd20e903f69798bf520aa169c33193711e0a01347628f8f2036335c06982232999024e76292f326e203f47828f8f0126034c80d4093a5e603f47628f8f0126411c0c1907517ea4dc478292e7002216b40c090032036073682a8d9d0e9e0f1c9398cab20d20f641f494a10e7241640e6932b1ff907361118383172e0b5a0c0cec5012608dc12840939d8a4bcc07e8f8f17ea41549b88f051b3a05e49738011001e092c80d90030e9e0f1c1e8906920ea3294655905903023ff4a8a82c3272e024c3ad84ef0e220c7a0c0c0d3044616ec66e82d681b3034c06c8fe881fb4b9c012800f1d8a2fd49799371030209fc2278663041a073412582011ec60a8432486dd2bc2204435580fd03fe0bfa100c2a10202055444b82010f520ac440b966524b216cc89790e51f62034c2be41cd839a18e2106c2a10f020832227cec50ab214d497386c3004a06049b88ec50c722fd42d682510f7a4cac22747bda24205f47d44639a6923d62227c27f0c7205f42278e6c8c7305540808fc51fa63e5c14e8477009a088c31c45599d8a15643d8c4b11fe5156612585ad26e2520c97380250022003c7628bf509623dfc2ac85c305864e5c9af8957067a216c1d486370bc11bc636185ad0f6108e63f587fc83033b142d682390302017c7d686f10d8605fc8c087130f632ef43434181a6e2520c97380250026003c7628bf50b5a27840c0824b0f623fcc2ac8f7e8f633ac419d8c408ab3055490790c322b243c423b804d01a6088c853806f0aea45fc3c24181830213cc29ad1e102fa3fca279c4f30cae310438687070ab623c47174239a5ce004c0078ec517ea4bcc9b88239064205f410686f11dea49644f0881b1f2e1e3c026891f060b088c7d44239a5ce004c0078ec517ea4dc411c84790de23d648e38fc50ab227840aa90ab214e034c8904239a5ce00940078ec517ea4dc4125823908f23d0c8b88fad21fa43640aa85a701a6020c504857d009e14d48ba423984964dc49738013001e3b145fa89e10f623d8c77a8f3b1e4a3c6c23180830dba0f1c4088f711eda1f543ba8ca504723d9c1828e55249a3dca3d8d2e7001e004c4f0824b08f200947628bf526e205542d9809d0f62020c03645b39f523f4c7cb9259009a088c6bb406d82aa11e43d887bd0afa01b42d98f968f7b44bc2d990928f63439484285b38b4e429a2bec15508f201b42d385b3216501b685888eb009a095403687850faa497411d857d2a6916ce0aa84790b4e0f1c85385b30776329485b47818902169ca7743378dee0cda042cfb1010a11148f8474d8456280a0e6c15503991d269af92188e870f9c90c4337860e0cda2ddc04f0b76088ca9a473b833a0244273949d038632b42c98a4e8e331bdcb084701807a4b14048913d015d0cde19b919483031c040c0817d1fe11c067e2817f23b51bc68b0817d1f59173632492da8b673dc48fc8963217515662d185a7238d0ece0aa8f2a86f3309459d827513650d860f394e8820732ec08191f086233f1c88a42ef9ca640a2142d66f12b1099627391ed05dd0966305825882e7057c2ac83d5176501ee6a3807a801716cc80685870b0a11d480d8285110a206492c8dfd07723be413283cf078a404480b9013293a05cc80a800b201d0a16188824f06c216cc80684750b36406c356866320161bdc175866d0f4615fc32382848623406c2d9831120190d862d9900d08ea166c80d86ad200e522414f900b049e0c461e98f80850b40540d98a0505623fd45cc80631df1082e6fb848306f20044009831083ff0ac4141405583fe4662019cae9247100a60148055077a0ee45fa9204805301541e083b307722fd47e891f700521a94829402980aa0ee41e08fd106ee01541dc83c11fa20ecc8fb824f238a00a4019919d054648348ce86cd1b6107fe182924c8067035c0ff8f61250a543c0ca819d006507fe01e9477238a0934871920d020645bc89685cd23fe28140d990af056201341118cb704aa497c105410385520404324828480530ee41e08fd1076647dc127803d06c2093405190e3011251dc89680ed1ec200a407380ef238a00f490686f70552040c0ff9493233907fe01e80e701de) (ReplayFast.packedGroup 6 0x4ee47968f3b079e0ee479b8f310152028c27383e71a0d07f679993b91e5a0f1479d40c3841231c2005d01900160182028c47508ee0182022c01f03fa014402283d31e1d011602881fd008a083c061822504c23bbc240803d28ee0d92061c20f04220144022845903fa3bcc01e947706ca030c2408f02841f0144022845903fa3e541188223007a093ca3b8365018612047fd405183fa0144118822317ea42ba028c1fd00a208945fa8f1080a32fd47b0404583fa083c108871f00a209847798f0326ae3c3c1b2824d008a3d04791426183fa084438f82251dde3bdc033824d1e1e0824055862916da2afa108c1fd042208941278eee8423093c7794051841e07f410882251dde00f41268d911e1e51dc78485870c520ee41e783650bde5a147898eed0dee01440488de51e29084610781fd1e323bcc01e8f0f28ee00a41e78365049a36440488eed0dee0aa479185871ac609549538b670a622d8a107c0b503fa3e541188223007a093c85490bf040a51dc12685870b120d948418cbb21360f1485c8029079e4864953826b1dd907f605a81fd17ea4bac108820f04c23e9c127824d007a36448aa8e5328ee161c2c483f100520f3c1e29219254e453c747826b87d6547c4498daf0525098610781fd17ea4bac1e99154841f07f45fa92eb0456424c130820f16b64d5c0fe822b17ea4bac108824f049a011449f8e52841f07f45fa92eb0422223440a8875045609b4107826b1f26093c12690931ca641fc37b82a90bde4d0c2e9968484d707f45fa92eb045609aa136c1fd17ea4bac11585b11b22336c135c3d321250846108847716b508469ab8475041d07f679d8f3903fa3cf4a3b803d04d6336a0fecf3917ea3cb4331821116b607f401e8cdb07a63cea0fecf0b1e722fd4796848103fa08142c38f3b04da3bc41268f1f0bde0f141dc83cf1e663cc479b949d0e863cd4797864705b909b679d826b97ea0f4c79642119e722fd479693451e760844130c3d319b50846126824f008a3c9a107cf3d1f7642520ccc5910409030e05a803b00ce030c09b807f03321912106ce631359072e0e581cd041a3bf403a900b208e080482286291ff208942d2820f1ffe175c43587d524ba25aa107d04707a609347c2420da08e16940e6900b040241141e986291f0a0f3c1dc824d208640fc7ff844d1ff201746c885850b0e1d2410d4201a08e0f4c7628f8483ff358c21041cda016411c5fa903d039a09345fa903d208e0f1482080e7077240fc97e923d084107361e98f8483972fd481e41839b0a10820c0d1ed07d214b4212413b8eb64e02091c0bf047e098410880a9003e4c3a07ec17905ce046c7f283fa81f74cec7da40eb8676432a072c9cf0c06272a06bc23f062e074414340d5807a039c1028bf50b0e334c05f842116a1030e01e88f90216074405f824d062e035406180d70182039c05d8209015601fc0728b1926de45ac39a828b08ce28bc210910081cb1164085824d19be2d8424c40d7807a23e4086810b0182039c05d81c903a2082412780ab049a01fc249856d131e13dc5558cdf01d5035601e88f90216039407380bb03920352061c03d11f2042c07280e70176072406180d5840a161407d82f906061a7c54e40c3818602fc21040c3807a23e408580c3049a00f447c810d0182039c05d81d1049e1adc24a8493131e2d42061c24f052e030a066c9e3024227e205bc38517422a0205acbf5016e520c6f880b50b9e2e7205ac0b5161e0d2c1a680b7019a072c12694751af237546f69483053a0c1c1598df0819b02dc06640b5816a37d405bc34f084102d606b80b501aa16b4a41824f016e103ca41834d069e19e46a283d31c81035606a80d701322b8a06ac24f1a79033657180d6816f4dc46ec40b581ae02d404c8e68816b093c6b2404d809a00ac2d085b921a9014643b886710e6167c32380510ba219b204fc7070e1a1d0204dc7611ebd024e357823329f502160a980b680f31a2c7e48d7080df3ea406a91468013013448f86ad001101b66c88250808b019c055952c80131e343a64005a6e24b9c5fa8ec5001e004c01280fd000a3d8c7e98009049644bc7d880d30962483c022917113c201b2022cbf5000a12c49078ec526e23d8c00492e7004a092c07e800f040100265fa8ec5000a3f4c06b93711ec603f404992e700264bcc2d691c7001206c403786c3008a44bc069809b22e20a74544895311d60824992406fa40e471c907871d204a1be45584009896200145fa91c71d8a3f4c9b88f6301fa024c9738025001e4bcc9079025225e034c03790b12cca54541589171050617343f4846d0f2e021404f4005a6e23b140028ef5024601e400483d11eed01e69b88ec5000a3bd4091824b1e7634a407e809325ce004c008800f1efe12043e68f6d078e3ddc7b880b505423d0c4f084631ac601e41f580cd075208242f0407980f204ec4a882092b7104ee5438275153101e60cf833900f20af414640b584964dc479d809325ce004476280b508c6358c5b18a970a66067c65680f304d1048e9b880051e763b1407e809325e63d642588f7f20be120405a8123151204ec0c0895304ea2a8a0c0c209017e2abc1368a96827704ec4a98209203e2aba09dc26b04f22a5c09d8aae824735b40d4898d027609a205ac0fd01264b9c012800f26e25994a8a82b10b9a))) (q (q (ReplayFast.packedGroup 6 0x39c2336c471072919862a8854d0d5a3414a4f438d871a2fd4744438d872a00bc23a863f07763b8c75986611d3a0e34b528eca8cc30e5423a8dfd10221dd4270801f1a550e362a9854f0b820f9c1c68c6108823172322c5510a9a366cb4796988c8711d41ca463f88ea0fb231ccddf0be239c21f6c5510a9a0fb22d3c5a71bfa4a8c409857f10d916eeb5288b08b6f117c73c446ba51e527a1f6c6751bf90e567758e1708d622ac2dd8eb707ce154c2a683951a5a0fb49b88ee718c618a40fa8c64872b22ac23585bb1d6e24ac74685b7115611ac2dd8eb712563a34a5083948b770ee42dd446b9d4211ac00f8d2c8b6f0f4c6b7446b8c7235bc2db83b908d63ada2dbc6391ade154c2a8804f07021dd44358e8d24ca3b9c2db92ad1c2d18e61e985bb97ea3a32270c5530aa25a42235c36d012222ac01e824d079e3b741ca8d2d01da019c05780610bd23b3c23596950efa205c92793711dcd0e564558e17079e3b746f4803d0b4a024497e84e1015e033c9c080ef0b763a841f387431eca1634233800d11ca0e522ddc02b0aa61544027952507023b9c41287830b762a846e844e186da22ac0bc81a300c217a43488ece85931cf427082c88c432fc43c382ec8beb29841788c30867b0cf41e083d308be47aa218c1f12c8107d63b7863a802b2dcc2188253002907360069510831f00545bf4147828e23ca061c397271d00560c7801f039a3094061861f227a50349af85f518de02fc00f95cb03ea0bc412193a10412188427f81a50dc655d43b28741002918861a1953104ee2afa2fad35f080a09348d040c3831e007c0e68c250186101495b8278818702fcae5807f0412030c21281f50bea09dc63845f5a026055479941f594da289448d89ee818702fc6da80992b96030c52a8761159e2f2c32884ff1d85063e05f801f2b960734612820903ea4adc89e8dcd080a02642fa8a6f15da33240c78be08beb12fc13b862114e6180c2fa462184ee12fc1788acf0c4218e42938c9c8c7309dc30489d5112918860f687610ca22f8c5958bd883eb30940fa81cc808729b40218aea83eb082463881f514aa31bc3b1868f101621644e38c74839b30941048b07169e280405f8761003e572c5488639169a373404c81cd16a6149c3288b16839b007c95b80bf2b96373401980990c422a441048b4f0ec228044388b17039a0b9c5d9833b02be2c9a31cc0bf003e572c3108a91140207b41048b4f0ec2104c28e968710ba20341ab82e7162d1886548832f162d07d60fa81ed14d917d64f7908714c50b6e16d8a3705a2289216dc2e705b62e9a2f5c2ff0dc61552144c329051105de05f9679071e3284743823f02ee57a212cc27104b24b0404d426595222d34597825f16a502d605a8264838702d40e14191816a064203cc0b500f117a605a873a8bc302d46674059816a016209cc0b50271177e05a866e8bb302d4699448f816a123a2ebc0b50bb1174605a85de834302d40d045cd816a1f2a2d9c0b50c7d167e05a90488b1302d43104193816a064a16cc0b505b10b4e05a82d28ae702d42b9457d816a3d3a2bdc0b51a7d05de05a8176892f02d424b42d5816a0b522bbc0b51d71043e05a810e8aeb02d42f0456d816a17d22adc0b51b25156605a885a89e302d42784555816a1ad229ac0b51afd147e05a90668a3702d46d6450d816a3efa281c0b51f1113de05a8fa089e702d45f34499816a1c4224ac0b51c3911b605a8dd288cf02d46e74463816a1a9a22bc0b51ae1113e05a8a56889b02d451c4419816a1552006c0b50019103e05a892687e302d44a143db816a24ea1e3c0b512450e6e05a88f4871702d44774385816a23b21c1c0b50f690d9605a877686bb02d43a8434f816a1d1a1a6c0b50e710d2e05a8684862f02d43404313816a190a182c0b50c890bfe05a855a83c302d40f042dda8421104b0742d787b648842868cc10a3e32fa03dc03700f50b0e98282b3816a565c47a4135803a4fbc3458135075909ee0f8827b0c1202cc8d188ca852f44847ce83d322290a3647b9380850f0a7414f806084f30e2c6d34033816a00ca136c37b2c8509ae411842484c30cfcb1a425f8a3e0e6a108c303007d083e18187be83fb1a74a1041f3849a4e020c3d06f0849037679d80dd1e660f141e68f2d27723bc206ec18703e63cec4ea82090ede26cc0fe80dd1de202741e983c1159e3cb4798852f267647b431d40dd83fa3cec0f9818713aa197c10489b318ea101404c821101ba14bc92b8acf10123a8c61241fd841e3cda0f9c18718ea1094637851b1e6e152429f81fd03e6089606095ca83e731bc3aa851b080a26cc0f9856510a6215c612886924ae234c4248c0b1b822dfa0fecc7513aa08244d98c25178a0cc45e54187816a061c2128c6f03fa3bc4112930f279229546678acf184a147412f8bca844b26cc216809d08322b3a0c3c4050a762b3c1078f370a5a31b411281610132084489e841d136631c406e879b24ae309495d88090136061c0ab8a54842331b462e92c5042108966368ef1013a26cc89e8db518ba32b4108c3991e61083e1078ef107aa3cea107d3b904223cb20fed3b91e5a31bc10781fd04230f3c79d41fd83fa101404c89b301ba495c42b81f30aca1d8c612420f816a31bc0fe80e703aa083c63685031e6e150469f814b0bd1083e0ea81fd084a) (ReplayFast.packedGroup 6 0x358423989cd19e90156224802c807700b401d80f51a9d00ee23b803b1a9e01546b5405d88d6493a02ac3b91aae22ec2a9854f0a9a31746368c6f09ce13bc2b493e10936275201dc0f5005b2fd41ca8055005a5acc321802d8076015401681a700ce0154016805d072a0d8c6cb83cf1b3d00b601d8055005a0e542a7854d1a9e3a2473e86f5077a39c404880751096020203ac02d1a9e0e5474480551cfa0ef473880910dea00ec2a7854d00ea02062948179007a02ba03ac02d1a9e00ec426888500ce0e543ba81271d12015473e83bd1ce21bd402e85530a9e153403a8e6b07ce128464c8c970846327203ac5530aa2013ca8083871d0616d42bf8e050d564f7a02ec03b00aa049c01683950a9e153402e8d4f1d1239f468886f501020ef4738809120f20fdc73581790a52212c3ba867500ea36e2040c05d00aa0cda02ec05d007601540408d23011e019c6cb408f80aa3b5c093839507723aac04890791d2e10bc6e286750eea204436e408181020f3c695808f26e23b8a047c395006218fa040c03b00ba0f3c0338d9e80bb01540d3403b80aa00ec040805d01da023c09340ed805a0f3c6b5405d824e00b46b080ed1a4500ee02e8055024e00b403481ef1a9e361c07780e70076572c1894337ad660e520f7c1ef072a11d401583950aa2153492c83ed102e210c26886ab079e2d5476a41ef80560e5476b847b07420fb40ac8ee3000a390a047c0ed011d069e01681039ad60f3c6b0405d8232015409385530a9a0f2c250805d18dd023e69183cf1a550206093802d1a9e03b4688405d883e317202ac127072a153c2a8854d068a0e140d381ef1b0e11e402a80ed1a22055402e8a6d14fa110453b405d8aa6153c20f8a670a56298a02ac395070a07bc6c38479034e01747448345007a093412780af1bbe392c0408091011e040c4158e230fba0152047c091011e18e20f7c1a711d20d120d3c345070a069c6c386a5024d069e1ca83850b6e39e4b4e883711023a249458e4b049e0d1202ec385072a3a242d183450a9e068c0d38d871c9611e437b82a900ba39e40f783fc80bb0e141ca8345034e392c0d18d871d120aa40bc824d1bbe0cdc71180ad014a02ac0ca819d024e17a408b8e71004617c402e800d104e36e4735881f0ce90e36104818f04a628521c2c385068a049c1c686a508320e5423484271a320d8c6c74469805600c467c442784120e5423a85510a9a0fb4b528dfd102e210c26886b1084e0d8c3228d951b0215d4a4e438d870a0d1420c838d1a321acc213c42719f111361f38ca51eca10942b4800c884f0e5423a803107da349c09385510a9a1b74b528811102e34743ba884309ce527426892c50b0e1aac1f38d150cea4cac67e438d824e0e54015925906c62044b52877509c20e342138d8f29ce3652213c6b31d5110661ca841900560d8c1dc96a529a910661dc8d2a874311d42a8854d2a7a49621c6ce910d66362a1c2c12703220d1601683951a9e0d14698803109020fb46b3836326e233d21b1c4810aa2153492c81552a790d160168395068a3574234969d0efa205c1b1925919e90d8e016839526e236946b34345805a121c0cf8363068a355a1b1c02d1a92121c093854f0a9a139c22287db29e247b469c865d1a820e6c183856718350d160168219877235aa093c395043211e401c802d11760864093839508be23a44584219824e00b445d88b5072a0d14461836311625a7441b88812772124410c803886c7049c01688bb068a1bec4614345824e00b445d88b5072a007c460802b0b7623041a2803d0a9e15341dc824d11660244273949d015e1c042f9820927022e5466c88c504e2313a1a2c5a302f2068c0d380390fce0aa42134219a516093c3f34127916a22fc09383cf1185049e0168e4d117500b601681271169067e0868de0824f0f4c5fa88c2805b0e341e98bf500590256a198735125900b62538345072a0e342d1854f0aa21534738802d1cf20d8c323969d107a20e43be87dd103e025421283e71cd619d46dc81272a0e24c46658ddf287617bc714858304a616d410c4127894e39c404a8395071a00b473c842507ce39ac1f483eb068a5a741ea8e7d1072207c2a8854d09de0e840938531033e32e2093c3d51cfa15442a681270a660e146688af30c060274666820913a10e167358e792d3a20e440f819fa8765a4c33a8db90aa211340f0966511ca3a0c01b8dc91a21049e73c969d1072207c73586751b721df432383630b4615442a68549124232e4663943b0dee180472585830496067c2da923d070902561c68345005a0f5473e84a71ce2049c2118094824f0d142a78c6d071a00b42538e71195a0f5473e8569093a14e42bb92f0812b154c2a8852b0a5e049c20e841f012a039404e8ae6824f327456e8603013a326c10489c0812b13b42b383e907ce2c2c1d089c50406341a016c38d005a0f5473e402d894e39c42a7854d09ce32042538e71088a377c041838d0bde139c8f68cad068a0e542d185670ad20e6c20c93111b0e00b404a83e7083a39ac3308e83024e19cc71185951b71025604a8555095e0782253c3c107190d161ca84590cda0d1423a95cd2c7639f21a2c459071a0e5425384750cf20d141e08e7129e2164c62c8de48cf3116423a84790f82361a253c4a708ea16da33ac5530aa22642337c3c107a6)) (q (ReplayFast.packedGroup 6 0x7520a6c7650605044e06a81c5038e119c06e825081ab035411482bd03c2007c6c8930e81ab03540608bf50cae044c06e84211abd044e13180bf022504de3b48bf2826b045c9268453220a115206ec7130e1204d422d87c10cfa093c32b870f026e1f1c36d833b01ba223a09ac135026f0ceca484135826e04d43418c7c826b04d432b868b067655646214137a5020cec92640dd8e261c3c32b82931dc2037209ac65706760a4c0098ca6824f05fc80941058b520d942f140f18e82086a06ec01d075a33ac2c381348007000c3e1409f8e1e1c2417f408f89e2486202ac3170af900be02d80550b620374383808f035a0cfc01792d11b2209440d4809f01e20c0a04fc70d0b1e027c13e820c81e315b420640dd80aa16c49688d911251023e02a80dd06ee023a076c0ed228e0f0c8a840ed81da449c1e4912a81db0f146d5408f811e0cfc20181b081bb0154047833f005e01040338da904a2372ca83408f835a00bc29d808f0ece0ae2047c02f0a7610b41ba8b5081174fbc9534075a01a40441dc901a80bb16e404540599f561f1a02ac33f035a016c2b0830280732c4406e402f815607dc29d801f17dd00b622e911a801b1cb456083348007000c1bb802c800701540068075000600e401785530a9e154422e8059087210dc0038579218a0e0202cc039001a01d402a845d000600bc2a9855110721df440f88172a3a0dfa02ac00d00ea00b40478059026e03b42b4812700aa00e46ca847700ba03c4764400d811e016409b80ed0ad2159c1f38f650876003203ac02d011e016409b80ed0ad2049c02a8003007200bc6c581051d2611dc03a8e9a824f139c65685cc820b00e402a8d8b08ee00b4078c5a901da023c09b85670006153c0788c6d253a05f2078c0ed026e016401685510a5614b4273810518d503b62a7854d1902023c212800300720f4c2a8854d00b231e409b8055011e00e41b6802d09ce0e7c1f38e9d1b3e1c9c2eb805d0b523b8a04acb090d11015602a80598072000c1dd83d31d6500ee49687350075015609b805500060f4c01c4055805a023c02c83e901e2159c1c58bfb092603b404a805481e315442a68c79011e01641f3802d17f6124c076803900063f0c39a873d07a6023c1f48039005a153c2a68ecb00aa16a422e89c5073e32fa02cc02d17f6124c078812700b215342a98a69193101660168bfb024e023c07884b503ae0162093c127084a023a093c08f02073d9421d85690ace0036006846280ab000c01c802f1d9638b4771805508ba4c4c04040f18aa6154462f40ed811e00b49259559024e03b40168bfb0aa61544078928118bd03c60168bfb0a9e15442a683e7287631dc6548c7881db023c016924b2ab2153c2a880f128b6040c0768c7681e300b49259559024e03c209bc03900060f4c1e88ed6824f00b42a785510926123409b41038aa6153c2a89281193d03c6078801127e503c632b924b26121aa40a680f107ce12e2078c425075203c427840ed87ce50ea04aca8328fa06042cf408f800600e41e988b480771ccc16e4039807200ec00185530a9e15442a6808f18ee31e462f841f136a0274568852f02d607e40d5408f812a000c04780ed007602546c380390006154c093856702fa040ca908c5d159a047452941038a9e066c04e8ad302062b3a0cdc54f136e040c4d9417d8aa6153c2958ad318c2107c04e89b6824f03b401d80951b0e153c2a8854d15aa32040938459088239e4b4a88391082134c268811b2881049e2a6802d012a00ec6c3800315aa05f45988e4a81db00ec04a8d870006153c2a680ed024e32042998c6f0207118473c84e70205049e2a7852f0a722964636811f179d040e3378e8881db03b404ac039007600b42a9854f0aa215342d78095020613fc093819b1902318c63c8bf902d6245436d81ab071241c20cdc0951a4a07e40d5816b005a16bc2a7855118ee0dc45e6897f2539049e04a84ff1a4a00b42a785511256049c0fc81ab02d631dc5e684b4824f24ac04a84ff1a4a00b42d7854f0aa215341b88c8115be31e2081c03b005a03d408141058bae06fca7141039b2e00b42d7948f1a462f340814095800600b42d7948f0a9e154407a837124c22f3422c8013012a049c67c8d971b2a04146be86571d620a4409bd45b250231da082c5530a9e04146518d8b12560efc6c7412782fe348c081d6a11d8d025601680f50b5e154c2a785510a9a2b3456a8ad115a602541c4892b09e900e601d88c30072000c08188bf024e2304b5088b1041622cc1e088b4824f0f74016410380060f5445a40598082124c2b4805881db000c047ce7d07aa3a2201dd3570059000e016803b1a62000c9318d4e8007040c04780031aa600ec69888bb005a154c2a7854d0926010403f813703360c141f78c990a5e325a047c03b1a62023c0164003807634c40168003011f11bc22e8d611aba1954a7882191aad000e0478775102220843be803b1a6200b42a78551008236a46ae8437087215e4001836e811f00ec698867509c234d4ab18cf480ab193c082843e807701546a7810300aa353c018803b08b200b42428d5d2d2a1df440b8d6b0b4a0dba040c5a106dd01d62d096a92d29015601d802d091216bc6ae948f2d4233d201dc03b1ac222ec2a9847300aa353c03a8d6700ba354c62e83b707ce355a03ad3710076) (q (ReplayFast.packedGroup 6 0x1c5401d8b3e867f59ec58a43378d3a1a82187c42d00010c167608e0082070f9c081842485a32fdc61282d1179505060a092de85830b5444742af8ef637bc1d5429f94ba0a762658c8881b30fa406c4201977e2f1c2718aa283fb335c82a8479241d04a61238318824f082456b8ac30ec20b3c4f6801f151e1a3c40387ef0252198ca3b81fd007a2a9418193c9024e0abc0d88ace83fb0c842d88d9120461422094c12906420cd428481778e2e4e8a094c1291586082456b8a8f04ee007c4f68bf5222a05dc97983b3040105de1048bf506060be40948ac315ae2a3c13b804519de0aec160830f00fe010424781268253082405f824b247a0c0cafb93aa824f2b0c1048ad70ec227b4547868f1016216400f8907234237342028ad518b65a1c0fe8d88821713fca2840938eae186c37f408d82be5052042c155203500065fa8001011a51e48a44001810a2d7c000408d97ea02148098479224e00c4046803726e245143568081037e204c87c8779067e0664848804514050236042901308f20006000914525ce00f47a6408597ea02340428cb100024bcc8a2408da4c603b4a408f4c810b4d5c0319371228a0d148a4406580ca5452000cf33224e0004809808521f202348848127111a233c84888130ef2205c42185a101261abc89981592726128c26a408d8216010489385cf0056066484880450b720c141589249066e4522042c0012026449c7998085011a049e9ab9148811b0a7c1a54085911a205c43385a126ae452432486708003046414e8119224e3ccc446881b0f1e1eb42d085cf005604a4884817702a6233c4fb8073212244cc00380012726021430e82a32292446432b824f01ba049c04696612286121411e4129a24e223440d878f0b9e04a489992c721220114b4b4129911a20443ba812908864502094c5cf036628141589091008a04a214ed0131e66055480990f90202449c2d0931d053a0d2e88c824f1e990d1688486630b9e1b34176433fa212198c2e78580866f198c8938cb101021ab475f43059a5e223217ac1b122b90bce411842085bb01fc432819085b301fc0c842a5854a0a8c03042bf857e29bc1388a44857f063c70c4299a22e44541dc9120807714ac01d4127824e3e8a046d013054e0a648a4808d21f109ae03f81ca84b70d942f24241813a4e920cdc7651199064e3ae875719c9061e4ee80e50c0644e20bec17d0a22427a0bed14d190d05160a28e24825b105c204895a80f700e418140598c2a01ec01c8bf5089500e630a876b06ce176c2ee803900b2129415f869f0f8e165c48c85f926c249a4492812c80b30d9c30a834d0d7a165c2818039015a1dac02c8ced0bf223f45fa92f3092901661b38615069a00e4b2e820928a601642fc935f164101661b385db0bba18541a689131c7a59743b582d9030d00e602c82f900b20d9c2ed85dd0c2a0d3448986bd0b2e1b0c2818e3d2cba1dac16e824102fa066c364825b05a600e403f819326da09aa01cc209267600e216ec36700b2176c2ee82090c2a0d3448986c30ed649a471f86c917ea4bcc16980399132007c1bc803880b30d9c2ee876b0c2a0afc34f80590f8e2464329868c857f0d9c2ee85db0c2a38e424b90c1048636ea15eca2d0c0628c215cca0b0c06281a0a5c4b70966052ca8842399b8e4a042278b7519ce274c532420b816203849b293d483ff175498241c39f1641341e9906883230ae481c819113b23bec0ff90370386204c3bc82bd041640c41e98f830b4a402442795d707723fdc816824d205e0f9ca72823883ff06441e98f8306da07fc33980ad089507fe1dc902f07a63e0c804809103fd06461e98f83041640c40c882bd97ea0af47c1903507a240aa15ed0351c9a40ac1e790388417082c15ccbf52055082e1e29038838716941b7820b08b20ae481583d307720f3c1e28f83205e40d481881c30e090ae622480608417116433182b908be40cc2389035041640bc1e093b91f050ae622c902b12e6106c1e983b9078a3e0c81781c320610a4e334806084fb1aec04f86770cfa23da0dfc649054257820d8c1b1037e27b2133d58b145d08ce5288a0b05ea2cda114c2cf05f50866383870d05fd08363b291a48197032c9d041ef8bce45520ebd13d2c0507268978729224906fe08e8121144106b60d6846108ee3d720d8c11d023e2a920d6ceff08ba3c02004c22b001106a62e9801f1e7105de8a282331e65051e10495f6820b08242de81fb083e1cdc10481a90156041484781770add04160d480e7083e02ac08281fb26e208245aa837d211e051c12981ad060a4a420d6c1fb035a063c2bb8e48835b11642ad8898835307ec20f9371041257fc84741058e7e1cdc1048104828f590c9e4814b028d069e1f48424815b1dac762863b0c265684307945f1ef20d9c10480ad294a2ddc10d80450d8e06e49dc8a8f16762c54090842100e902b6056876b1d8a3f720cdd3d30b6638ea0bfd16708e640320bec5db0bba1dac3e389130d3e0d2c2fc85b311fa0e6c9408ed12726099a06cc2ff12260b52037c0d900dd05365ba89368227245c0898a8d06522c8a089c32f151501e62d880790dca249206ac11b065e072a03cc07926fe364407b407981aa07240e381c50cae119c27b814d00f20bf415f82ff0db636d203cc113029a03540e381fb0cae19fc2b6807905e6) (ReplayFast.packedGroup 6 0xc0a041c7370e8a393c36380538606013a01bc0a3009e07ec20f80530b26020c01b83a70a3e0252041c20900660054727804f01ce07ec44c855b2d1a0c0a029c41f2432014c01bc20900660054727804f01ce07ec00f803706ba353427583bc806f1c9c0d680370051014e72789fb009d00fe71984668067393c104803f0156026401987a721e6338c7f6852b049e4472019c0a9041200fc05593b90066020c638403f809e014c0558045040e0b3c20f80851482294c4f6890701362cac4018a61257e1e9c9ae93b900662954508803f036201d2042c053008a081c027841f010a2b3456181e910064afc9ae81271535021625480d30f4e007c0748c310c06021479d40e981a61e9c0f1841f080a03a46348333069503a602981e9101221e43b0804f01a61e9c0f182cf0132101410486091b6618c4074843302fa194486940e98326324a069c0a900a60114103804f059e107c9dc80330106063c62e8c2501720962029c04f059e107c20282091686014c7eb802f0f4e02a49dc80331676020ea3b961280a72cb44ff8b3903da1f12027c083009e014c2e78421286207ca041c04f00a6173c6bd801f009e014c2e780831e521db435580cf22060134844803d25de50c407485d1049a33547724053809e014c069810100524552080c0d3009e014c5fa8101056d034e02780530412034c08284210ce63612080c1050152028c027876d01ce07ec5f888e705921f1a069c029236e020e0748bf080a71db420f820925fa02442fb83a9007e1f1c61d842117e2443a027c0a90146013c01f805308420bb48884053807e107c21083a90b0e49841d382ed22060f3c88681030a56139c6f5404f97ea0bb400f804f0412179c02991a91e96469c01bc231006d014e20f801f009e08242f3855d080a014c0da91b704622ce41cc834480a700a41dc8629043a3d22027c2ed056d00fe20f92fd14f100965fa8024806f18a45a14025804a00fc01b85c10b5a178c01c85e4807f00dc012800126e23d6c01f919725e6508c029904d215a055411189f8807f00dc9b88f5b071e0004167822d007e056413940378c7a000431691f7004a000458e8b4304623d6a012c3b3004a007c7ad4025800200948fb863d04a900968f2804f006e0d7c1c7800125ce3b1497984b1001e00947e5904d23f6034c0298967113a088c85681992cca45a414181010fd21dfc0418d5b21c1014e25891fb25e641347628fcb23f20a841549169237e0664125805321c100de1c78001232e0fbc7e580371eb608b40698968806f000401b822f25ce18f4158422f806e465c117800087df465c1c78001049e00f403391bf209a0d441518b13045f08bc97391f6856318b45a1428385620aec1419168871f007c07b80a91eb6082400092e723ee0956316821c80a742b42f78083046e026400091a101a6088c029825523ca0e3c4b243ed88164f921eec7a30b16038c55841f58c2a07d21ebcac702362f021e8c5731f19060e339961d03064b821a2c34517490a4e08f829287930bfc2e284fa80a301448fd8479209909a65b0820904d10efe1df8a608787298452c809314810ec6ad1811d023e2ab2189c04106250d5e7b78f70827f07ac09f42b58032116491a86be85574c7c3654139948a28fc19289ee81b71d9c2d483b112160c5a068c6350a064dc41f940c183ca0d4c40587a10f72027451980d101b500d606081fb0bbe04e401a9600850301fc6eb8190827f02c43fb408d82be0b9c0f3832f027e0a0415a83570e421c8c155808c877f29043fd8a3c877b591c18143bb80fe344c0c843b78abe350a1bfd35f16fd0d1e0649219181107268b3817f225504be5d493a1084103261a380c9039102f60fb81d1017602f409781aa836f08e417c40c786fe3a8a032c3b700720194b3387d080cb0edc01c80c7281a1a5c03281b6876f0c0c3b5927b04f20ece210800087631c2412d402d805a4452113c209044e56e408d8b60875f14ac89e83a6873735646a840cd90e203320c6c209149a2b2408d8bc282330e6c39a8891075e0ec40e9832107361cd444883af0a7a330c27f8c4d09560e5474083b30232124453d87612b32202c3dc818d0132491c081961c87672fd424e43b18a7a330c1ca84931d02064453d811b1272296a1d7c39b0e6a0ebc1048cfb07ce2fd413743af87362fd468143a18c1635521cdc735112231343548a2e872b0824a2241998332003c7cd43278db20c9a1c8c527144d0e265ee8aa917be2f8c36b875509c90e1ea1683b0870b12b448291d3075e471a1c0ca8f0a462cec5478511167e0e040cd8344870314745474345868a2d021bfc84727210d3e1a786e50da21844206437d8e0e150a1bcd35f1871064e0c98c8f0a4e180c3a586d50e06079c43e880b10b210f441687b906f2057c0b08333031a297c6428c1119161944ab795e118e60f5c29580c286f3149c43e833327d1088611082ec85fb02ac03341b7836e0bf21bac03908410db61549006850f0a1c23f41c185e20702046c32901190536242814c84f7102413d404d845601321b3c40b06cd04a6376812883271d840c9419b8cfe066a0cfc487033d07a63b0868e83bf07a40ef414f829e0bfa0e0c1ed03810d9e288839082cb005c0b241d985ce0762147c2cf051d03460f280d086c742349c2434b8a4e180c8468894868b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b942b9879e8203060410c40f3807e00bc33f807f002a016c1678019080a03cc27f810500860d0c43240f380b6034e5fa80c88107010ca98886480b7108401f805b0cee19f400a806d851a23dc04182f880b70c0c00ac06d002a013e00c8c4c802b013c10480d3007e016c03682ed002a1a0c50b874500320464212889f073e0bca069c06d05da034c02d806d05da033401f8019080a13fc249819101e60d0c53d40cd8032101407482dd068613fc069404f80da0bb402d803f0032101402780cd09fe086447d80e905ba00541a140cd80da0bb4069806d05da016c01f8bf5002a1a0c6c882c6810f2d0c0898b92802b082403f828105ba00540c882770199013e03682ed00b600fc02782190202089c04382d8820301b417680d397ea58c2027c06d007e034c341804e810f0bb400c822703221234a3080411fb245b2027c06d007e034c33d86db009d01b600c805b287e00fc20282090cfa19fc33b807f010e1d1430388f700da064414082dd044e08341b5406d807e19dc33e808711ee007c1048bf10206037447f810100da0974110410397e21d14aca85c7051d021e02d803f0cfe01fc5fa8019003e101410480870d3e1a745f880e905020b7426e813304ee13fc0bf8ba914a9021e02d803f0cfe19f43b28bf50032027c17f806d0dc21b8c372837d010e328420786ce810f52fca5e888e807f021c1768087059e040c706803e8207021c1678a2f0eca2e0407ac019146900fe01f802f020500fe04382ed01ea1c2c04382cf003200fc6e184990d3a28d207ac765010e0b3c155408797ea00642028087009e03d4017807f024e0c840a282f906061a7c3b281472c961b8c0d2953110ca41d482881bd07a60f420a3c32100fe006420284ff093254c40d3861f10ca10840824127805e03d4081c019126a1d94aba40f584c20064093810301ea29ea081c127010e1014104814715862ffc6168509173e14740814147976e049e043804f028e0c8438e84ff0032049c104840506860524a1f87630aca2174406814f2b32330a0a7c0191d010526190871d0a621d9407a8b8120de2372093c3210e3a13fc043840504120c0c07a8126828f021c5fa84052a6213fc709414585ba54c427f8a1b239d049e0898133157d04461d283a70b0e38da081c75f115104060a48144810f021c01780f380320fd2043c087003200bca1f8bf5041203cc0c8946109523ed416384ff0a620e9c1f38bd1191230ac56a8c8105e6526c197909681e7021c0178bf500320be4181869f0eca066c07980f510660404081964b0f8e47b408286a505c904165fa80748207066c3b2870b09420684a3082c082032fd438e8d4b03961a94a308cab1cd903d619d90a481e7021c181819b005e006410495a701e60cec0bb40f380320824ad38833020203cc5258c07158e313c0af851128321ecc3fc8845273e058c11b837881e703d457e8c1d1fb6336499a87b30ff221149cf8163046e4d7c6574087805e2fd400c820901d201fc02183030eca24d419d80f3071a07f40438101978203d45f64087803200bc07483030eca24d4125802f0032010c07483030eca24d4190833b01e60e3403f80610cd6021c563943f180e1a543d9882f0412314c31295a7017e0be45fa8405247a4d7c61c8101072e2dec3a9410187c20dec6e38c48810f006410495a704a61bcc20280f514fe2bf460e852302e60a240af87210e4a1ecc3fc882f061608dc2f7935f0c0a32bc43987d504761f9404383e281eb1d8413b8a9307022ca2079c02f003203a41818765126a0cec021807f17ea0824079901b187e2f7c6388c1515d61d840b940f3805e2e2402185411cee01d2074c07f0322010e1d8804281a70064aba409b89fe032204ac61f2745014e0fb801917dd013e00c8424807f051c499403794c227b4520825f14b500ce0fb95cb015607440d5401d8032380c00c81db080a343c104943f18b60074293833306c6322200ec019080a0824301825f1911006601b8421003200cc20f801f17ea00742b3803f1b6a4b8417281dd0d3e2fc201fcbf5006e108400c8033007e28bc970403f803a2fd401b8421003200cc20f801f0b92371c6da82e501760ebc63e401d97ea00dc21080331811006601b81fb083e0c0c00c801d020a0d3417c94851b8e265418a81cc803b0c0c0fd964700321db4b46957f090a06da00cc1fb0606591c01b801d007e04141a686bd09d2237ca93801902224e5c9e7403f8412107c01b83030eda07ecb23801d007e0acc210804f090a27ea027c033298e0b9201fc48306e60b0a00ec1fb0606591c027801d01ea27ea00ec41f03f60c0c3b69647007e10cc029843b1eca0e9c8f68cad03c2005c00e814e80a700dc210803305c9013e181803f086600dc019841f041230ec5fa83a508420b9201fc1fb059e107c104803f002a063c6388a5518ba30940f682df1656202c63a88311612573c636403f83f600cc00f803f017603ca01fc033083e082401f84b118762fd41d488a1067a48ca01fc3030eda00dc019841f04122fd44fd85350a3e4d5cb30853b03621d4a01bc03303f6007caff40338066013ca328e4f13f500ce05480a3009e00fc05584a91c9e039c0fd803700660214029876d2d1a12542bb821e810b02a4a3b408391163282019c033009e020c210873f0e6e1d140d786190372) (ReplayFast.packedGroup 6 0x1d1439e8735049e093401185ff254a0c643549526806f3b1400e4021802e007407780e70e6a1a7c35580ab06261cf45fa801f019e0be45f8819100423b94113908922063ca40268ec5221d008600e80e7002e1d141ef401d802e19643a2873d0e6a00545fa801f019e007405f8021274648f465083410516090c2e585990b6216b4011869f0d3a146c17c8bf1056a011c8c78f47231232cc4eb4023802a0a2c1a0801f04120c0c17680872201007600c801f0046007418182ed006e085c2109606806f013c00ec023003a00ce00b869f0979008e00b82090b7e21fa00ec015002e1964011801d17e21a7c17640238d76218a00ec015002e1964b30848517ea0b1a00bc01f007e014c00c8017006e069c00e84ff007e00545fa8405006610840118d688067005400c8405274600cc0214037803a00dc5fa803f0ea5010e1a0828b039500de00b84ff002a00642028033866a0fd42458b332a61008e19a83f526f6122a00ed52d007e007c9e4801d059e188200ec04100fe04c400b86650032109427f80150046108400e4023802a0064202809526be08dc6db8eac802f00fc5fa888f006600fc00f930f2792005400c801703ee572c2f081ab02ce0e0c05d80bd075a010401184c90dce2154aba80152cc24bccb174017807e2fd401b80430b5a016c036801712664e04599842125c1005e00f804305f200fc9878033006e161402d8251002a0d04190820300323aec21294f507d2005c1d582af11b2045c2c88ea4802f007c01f93c9002e5184062821b01060b32036c30317ea0bb4163405b80862fd400c805b1c2655d202dc0370b5a010cb17824b2a0e010c00a8bf500b636fc1458b331c2601b202dd507003e00fc98784f90496025c01b85ad008600cc00a8019080a56d40d9805b2a5a005415d842107b9016e022829a808716c401bc033003e00fc00a82090086163c01b950700b601e404291b317e2027c1a094bd0516098c10a91012cca021e6598086813f007c9878015013d021600a801f007e4f2400c84050596170c1258335166632cc14d4079802a163c34684590d0e541c04b801f17ea033c25886c105f201e4131804504962ff421082ee80f3171c109929b0491016e01b9507012e010c019803f003e4c3c00a807905f2016c15d82130151016e00f8043006e025ca83807906060be42c78033007e4f2400a8bf50032101410482631a3e0b34124895f00b6516a03cc03f00f20212054c249013f1bbc18f83f8810b2fd45f882c680f300cc00f803f2792005410486a3059654b41098249061a0f7413495b9044e0da415281ca80b7045ca7c82cf253204d41e58265069a011201bc0430b1e00fc12880150682016c6f7954128b6045c3778033003e4f2403c80150d0e334c00c801f080a081400883a90db62ccc22b812f006d01e6a2d858f17ea081400883a9048a07fa02dc0331c6e0eaa021c033007e007c98780150b32010c32a89c32a0e2c041284043806600fc2cc801f261e00545fa8043088e541c12883411b32560ca96849e808700cc01f807f0b320e5c00f930f002a2fd400c8405013e010c128862b06823664ac184bb07260b5c1c4818f04a601e4042910c8087166404f807f003e4c3c00a8bf50032092c1ee80a9297a0a2c12981cb00da016c0c780430a2e146423e89f4815301fc00a8bf500321ba411f831b2b0612ec1c984bf00f1027e00f930f002a0b3c04f824b00da0a2c3748ec1063501b603f80150032101403681ca813f094418283408067007c01f930f002a2fd400c8405041216342c3859300660b3c72b84f10bf61dc436086c5051a4a6410292d1001e49541e5821b008a0992041cbf501063022042d153054e405a041cbf5094201e600a8bf5003208245ba8393031e31c41c68b8d04e2219456281df187900ce2c392d10b0e00fc00a8bf5003e00cc10280790682223c2fd825080f3004c00785930b0e163400f803f261e4f2412387d7051a501c148403f849e021401f80e7015603bc18980a3002a2fd400c840500f2020c0e5809f015201b4570918a815302a400f80d70736034a06bd2e70df9034e0e58015041227e415382b923c1027e0e58015003e08243d18f2b224244040a982bc810701e407380ab01de0c4c00a8bf50032101410495d5118e027c2a292a7010606f204fc0ab002a312c1454083abaa50fc2a28693254e159413780c910a20a941a8884510ca55ec100407981ce02ac0778313014602a400a8bf500320be4473846700f20a2c0ba8545254e03240de82270246035a03cc0a901460be44738467059e039c05580ef062600545fa8019080a072c036807909fe1a4c24f8175022a0b8a03cc0e7015603bc18981cb0152028c17c88e708ce05741678019287e026400a8bf5080a082403c818d0106231c2b288532576136c56586031d16476a041c3d7149501e607380ab01de0c4c0e58019287e026400a8405041254c46fd8b8f10161ee40c58aff1526180c13b912080db0e1c041405b97ea007c10481cb223a3d5457b918d02a60afa01fc5871b21005600a8303002a00fc33e867700da00fc02d80f30e26034c079833b007e005435d809f0e261c24017867f00fe1d9402d807917ea006410484f107d216240e48c25159e2f2c52a8c0b03aa023440e8bf681e7005401f86bb0eca03cc080871b0dc6)) (q (ReplayFast.packedGroup 6 0x13e00e80370046006404389bd1372013c20e85c91b8e26d44a39453098226ca043c037004224bc0438b4100b3016452d4087810e0074011841d0a76024ca298229015a1dbc01092e126761b3a049c2ed0125021e010801900fa021c5a2805914bd021e00e80230032013a02cc2f12695013e3b5807d0042025436785db0c6a01642cb92f32b2a2ea413f804e803b1a7c17686a90e6a00840118019189a107404380930eba00ec63e929d016e3a9ca74833310160e4400e89468127008400c8b45137a324c98a8df318cd021e34f86a9189a1d1439e8c7d0a6e04dc98f80db28bd00de0498023010e008404b834309fe024c01b802f013e18542b18ed91e7e03746738fcc813f1d9c17f86e31b1100de04b80930aba1aa44718b79006d025e0498023059e0bb404ac0d11fd5024e11480190ec600ec0108d0e807700ec4df408781a2391a01bc02f006d00ee0f88021168e17d41ad880b0f4229841048093004600ec3b58087012a2b6c04e813f25262e1a04ac76b2729024e01d8b4703e20824010840514c217d4035835b0fbe202c63487a1083a28cc04a8e0319e22b6c643869d088250cc29983e7160900ee1768c93041200ec0498c87012a29843f684cd18e902560108c8d010e52ba049c03b1b422d1c6de8405083a29843dd80b318d100ee0f8802105da0d6c40587a104122b6c0208c69012a024c27f80570a4615c4b28841d18ea1cbc01d87c90601024e0108adb013a574460982ed168e024c19096770181024e04a8adb013a07c401082ed06b6202c3d08b471b7e024c5c34095804207c4176835b10161e8456d804118d2184c04e817d2ba2304c04a80cb170d02565a38021012704fc5304087937e1054646408583d62902041c07f05ea072a021ca5d010601a43b68053008631c45e9811f185a0b9c2608281032231ec62c8cb50d3a51449c682d5034603ea029c05300d3010c14f8c7080a730b452e802100a60b3c041808515ae1db40218c7117a6155c2608c8318f61a740348c91084614b43718b090cfa09f40e281c707921192042c04318e214ec19c8a5d192230b46078bd30db219a408594288107010caae405380a62b5c5e9804318e229740418c2d010e324414982fd0109021e0218c710a760a72042c1ed008631c43348331099632240218c7100423a7c29d8c831922142c0494083808631c45e98a5d023e014c56b8021005e3244616833103960bf4931829680a72f4c029832f1859014e0218c7117a604840bc826a80870084029804300f739cc1874043985a007c00a91f514ba010c03d8ad700a63f6c6448d4317a501ee00c801f00a607dc0558c5480f30054216405380f6324429b807b19221da42b58053185a010c641807915ae1444647802100f63244176836110161e843dc8161080a00544dd9467013a0c9474a8fe7181e07142f68b8480f730b403c8ad70086320c010851300b501e66168a5d0086320c29d8c910dae014c647850f17a6199ca1440538086320c010945315ae014c27f8537192230b402dc1e711a2031c19983c1277d014ea298a5d185a014c0348c9080a719fc3b69373137630b4b57840528a62b5c0218c830042144404e8053059e456c19092b110160fea029c67f28b22e045fa86991301010e021852b00a63244371845b0086297401d805b18f5014e52e8043007631ec029945300b5014e52e80691859010e0298c89082a033c0214053937600546168053192245ac03c40539376297400c805302d6005441a81f714ba006400f8c8904f231542f080a7014205a203cca5d19120e54262833718f501a60108ad700a607b43ab86f319c60d644058019072226ea029c1ed0eae00843798ce306b2202c3dc8ad700a601b4638806919120edc5e9406d8a4a55ba034c02100a61bcc8798405007614ac63d96af00b7131c64740538132101456b809d234226ea00bc01f002d013e1df89ec809b008488f4047a7de1762021c021061d010604e83ec807f079c1928358806f2b6456884c315a900ce05880b316f9008e00080218042005421080bf004a03dc07c80ff281a008a012c24d0042108400a938126be1cdc9b7802384f20062010c021175601ec21040218042008c0128b6b00420094af6827514f5008e01189b8804b0dd45d54023968209d4615402188422eac3b780592699007626389b48033005400e806901ee0074034824d049e2fd400a800127f2028c0558421270204ec39f80190709007600a8025003e005407b80150156028c127824d1ea64fe445183571956006618e8508802f03dc00ac01517ea00642028209002e007401085cf00461ae40198099015612a4a1f849d113231c40c784bf0c6630fc5628a45188a20145dd4033802e008401186bd0e8a2fd41048183002e008c34f869d01e9008e5aa8021802e1d1439e8015004200fc0218033004600dc9d18171008204c49688109020e05b42c3831f2b6900ce0198043802e1d1439e8735002a006423685b10d3a0814007851b008a39ea01fc0170e8a1cd400a803f08da16c434f8500807f0084a9680170e8a1cd45fa80370d3e0be45f883f119ee34240c893a302da089c97040378042007400b8745002a2fd400c830305da008c0c893a3044e033488991032216127c36e8811106e18341fe4021803e02ac029401d806e008400e80ab002e) (ReplayFast.packedGroup 6 0x7c0738032822f2acc51b401d8cfa19fc3b2890b003903ee03f80fa804728fc08d8aba803b007439f873d2ca20dc4011411586460cbc55d4113805e132c08981150a2a4dea08ac323065e27a2089c02f0996279c50e8519296100fe554803f175d01060f28040821b1ab43a6408583e2021202ec22b00b9036606c8558801b0c84006410b947627ac1948a1e821300d400040ff998a03fc80c410784a24f4c082c01125cd01ae5308b4700d6025a081c53b0203024401e80ae819b0334127853b0a6e0314296876901d61c5c1ed824f2772031491c889901062b3c5e583291815033600f80cc81ff243c00040cd804214ec06685370a5a0bd4a4c870100e903f66058c25159e0bdc63940fb90ca36340e5407b8042005600a807a81f300544aa40f7802a0eea07ac015025903ce00a8afa81df00540c340e5802a0392073c0151621038600a80fc816f005405b40db802a2722033c01500cd035e00a812a81a7005473940d1802a26ba067c0151761033600a8b768197005468940c7802a5292062c01529bd02be00a80ae818300544a440bf802a253a05ec015131102ee00a8982816700544c240ab802a262a054c0151281029e00a8996814700544ba40a1802a268204fc0151365025e00a89be812b00544a34093802a2702047c01512b9021e00a899280fb00544d1406d802a266a034c0151355016e00a895280b300544a64057802a2582029c0151279013e00a8944807300544d24035802a10a200cc0150855005e4d38015802a08240298016802b006430180148033015c0278019003e44f402d4015809e005458c8039009e0054200936f106a14ac39b8059173600d41ff93b900d2139c3938a5480b3013c01c8015080214ac41a80190812016400b82cf0412319cb018ce118b901a602c8015009e00e441a8907080214ac27f8019003e082404c80690666075a034c021002e0b3ca4d880b0f7208249e0872b0c5e42840368f508073006402b803900b6180c02c8017059e10245298c6103da143c36b904f1791016e2048c68807300e40274059809e006400f8409227a308a02bc01527e2013e00c8279002a007c07b8017003256c41678021220e0b7c40587b90ec2104c0278209003241b488381ed0132015c606832502be016202bc209003241b4883809900b60cec02b405b841200648369107049a2db406a8bd080b30fd40c2404f803e089200bc04f0032082400b95b300b2082402780690ec20064055906d220e02642098bd107ea2ecc328819102c2057c27f929119023034086945a80b3006410495b3220e01a4173902080af015c3288bd0809f2fd400a8b1905da008400a8ab48073007c89e4037860e43da019c0211e55008e10c85eb111d00767628407003a02b40178209294a560429b93b904210076017824f1e7e0824a528ddb003a093c38e8f6912165194ac0844a803b093c38e8f3f0962376a00dc0190046006c00e807d083a0084596899f1482308c042806b016603843ce87990fa64afc019803717ea3cec79683d307723bc41058f3116e24b1490c83a31ac500de1678b2d0042081c9ae823516e2173c0fa40338032006c4cf8021165a2904035807d1a01007600d8a410036007400c899f010a30ac596802100d600bc6188755098a309c01980e124ae215c2b284cb0a0a500461240338032267c2678c2f016200e45b8401d8032006c561899f165a0084520806b1466006c5208ac318561e6c92b92bb10ae3a642678c31185e1a7c5db805b05c2076c2658c290d42309200dc021003200dc00e82cf006602dc00d8b411372296c56a806b012a495c4048353065e2f4200dc019006602dc00e82cf0042008c20e801b009e016492b8809066a0d4a02cc0210032021c14292971599013e00d8023083a006401980b7003a0b3c010804f0d3e016402d835310161e84043c087004228ca02dc321069e142202cc019016e00841428acd154a4a5c92b880906a60c841a78ab8809f0c0c00e401b804610743b78019006602dc00e89591362013c18182cf004203444c3832f06a6200c95f801a809f10744d8894712b21dbc01089bf1d46149c405880300b61ee495f89b706061a7c4c3828913324a6c31a801a807702745674033806e00cc5a080191372296c035801d059e0084181802f191a1cc40588039170500ce00e8303003a0b3c027869f28a602b40f8853b004200cc5308a2114aa0cc43348521064e0f0c51e83391d3d00cea2981f10a76008c20e802100661c943ab8b4718d22f5c63a806b0166047c94b879d0f321ebc417815b09820f9409e826d18fd00ce011841d007600cc0108019067e1f7c5e4403b8042006458887df18b900ce00c853b00760cc40f8802106b6201c3f78023083a148408f8669055a0c9c1aa827f0da62e443f18b2500661eea027c53b0046107400e82cf004200644a389bf03da1d5c1ad88070fde013c0499453130e26cc19886690a42047c1938355055a2664369827f1721013e00c853b137e1d5c00e82cf0042251c0f6835b10064afc011841d136207e43b786ab003659cc5fa84c7068e26d429c8238803725a4010934d008a006c4bb401d806e008c00e804f0d560bb449780590ede10740108bf525c2023c15b40598042006402c4095804228cc56a4059968201644dc408780420104529806b1671))) (q (q (ReplayFast.packedGroup 6 0xa41278cab005e0654890831d007e0b1405f942b08260162003c0112036055489784770056101402180150aba0254020800706de206c40b878f108601cc26b86ab0ba607ba003d12f08ee055470780070092012c30e8179013a07947d48003007a00a4127817b053101060088e4522aa0014888912f2036055423b802b007e10140218673006a424ca06854b14222904042878b0162182c3b083a10f520c241518124807f0044000806f0cb6105c20a803d005231c4a158a7e80730e2c02380132cc1006e0af8e1e802300445fa803900420b92008c2fb0036184c00883030ed618ea008c039007e18dc5fa804127be4b9c1b28011004232ac6044041807e18dc2ed86bd0bba041406c403f8036197c032401b85f6044400d801107521bacac4830305f21dac1a6851f11c1006e17d92e70c7a101400d82f88073007c1f980ad060500a604880ae8047185c2fe401d801e1d9444c807700a2531c169816f2a5e01e200bcf3d05523be2009c765001e352c0e987170dca1b7c860962f0dc246d49738ec50ce6004c08383c70b55003e33f87c10cfe00bc03f800f003a00840e4400f801e1c4c33f802f0105003e00e800f002e008c2658bd08047003c33e8677007e1b6c478801719be23dc38984ff003a00bc05488ad115e56f45168a2b141a4b7c31181130215005e00786770cfa00fc47888f70db600bc296801713ce02a4ade8a2d1446039c5144017801e19dc33e803f11e223dc36d802f16c2005c02d8aaf154e10440844017803a130400b86770cfa00fc478800f11ee2d8429687450e2619fc08e83250072008c0558029017500e633e86770db61d14389867f17b62eb4014d54d029a3f2411e8128804701041b3879917ca2fac417864b2a99005e296800f0cfa19dc01f86db0cfe00bc4328bbf17722a8c1b380b2801f19dc33e803f11e223dc36d86070e8a007401780b7001e0cbc0908329005214b402784c10046028c00b80a10072029c1a48161073202e40a684b7027a01a420484de80470074090832f0cfa19dc01f86db0e8a1c4c0118057029a014c61a4057803a0484197867d0cee00fc36d87450e260d9c0118c47029a014e25b823d039d013e521804f06ce2922014c00f06520cbc01780b70cee19f401f88f111ee1c4c27f95b300a600a45264053801e0cbc00e84cb185500a6525804f141e22dc45c8a3b0ebe03ea007c02f0cee19f401f88f111ee1b6c383871309fe00743b295b9001e00a4786805700da27ac45288a700a627c44f28141022501b62658ad480af27cc2658afc805300bc00e867d0cee00fc36d88f10eca19fc383807f11ee56e400787450d5614b47f1806d157e2be44f98ae5153e015c46b8dd711aa05341cc84c10816417483196270fc22bd421a814b005216742f78c3680db00bc33b867d007e23dc47895b90db603d4084400f91e2566c47b804501e2003ca3b403f8e0e1d94389803f0cfa034201fc02f0a11008e1948c0506ce300200ec67d0cfe00bc3b2801d007e01b40118713010e01f40688d8c810f008c27f8087003a1d94036867f062e115c3e3802f05a20b7407480f72a623f7c202864118e1008e00e876500da19fc3e382d10cfe007403687650e3600bc04382ff0d3a115c3e3803f064201fc16e80e91cfe0644407811b022e201c53587f502860cec01140878cfe0074036876508ae1f1c33e80bd010e1c6c16d824f06e20b1a043c0bd0cfe0074036867d0eca115c3e3803f005e1c4c03e82db010e48ec081918a810f2fd4733407d81a20452036c67f184a19fc017807d09fe030c05b867d0cee1b6c00e87650e36037419088f711e22dcc6388b7f0e8a00fc3b0835910064afc065808f012603049ae8257040e08dc2b781c5038e597c166806d011a021a065c67f00fa13fc33e8677003a1d9438d832111e231c447b8b7f0162032c20b8240819719f433b86db003a1d9403e84ff0e360c8433f88f118e200bc56e80d707aa2a52061c67d0cee1b6c00e876500fa13fc38d83210cfe23dc4788c7116fe00bca1f819718de02f428e83a1011e02c41ea93a4817b19fc612407d8cfe19dc33e88f711e22dcc6388b7f0db602f408c807d032e31bc3e780da80fb046405e867f0cee19f447b88f116e631c45bf86db019601f461981e50162104407980df0f6e1e640af8161105e300c61e8e210a5a030a079c67f019601f404e81188197046405e867f0cee19f447b88f116e631c45bf86db005e079c9c3880b10061ee495f80f30126095c11b807f0196072c0c4933501ba0574b2f806c81e7046405e867f0cee19f44788c7111ee2dcc9c3880b0ec21b6c01f809d256219440794119817a19fc33b867d11ee23c45b98c710db600bc0478ac515ba035c0f8876106b22a5440588310782388205ec67f0cee19f44788c710db600fc01780bd011e2b1456e827b05ce27ba07dc6230ac902f6190867f0cee19f447b88f116e631c45bf86db007e00bc19789011b1a240c03e8c33082203ec05e8c6e81f701f43f98c3d01cf46b402040d18f8e0bfc2ff82470d3502f63118a74807f19fc5e5401d8cfe00bc37286e301ce2aa405e8baf177603ec5ef801d18e203443b0803f10161ee458f832502be519a07dc67f01ce2eec0178aa90dca2ebc19286e317ba02f42838fdf1f5631c2073c6e50e1219fc01780fb022a) (ReplayFast.packedGroup 5 0x39740ab8b810019007e0578179003d00ae9738199008a2c6a00fc45922061ac417588850f5604940a9801f1e59006600890c7224a022400285ef09b214aca8f8b5100320f641ce882910ce4a2c92691288053093c01e824d0006002c1bb801b004600141e28001004e0ee438c92e72275009e0488cab0052276c299819d195a4a9c087857b0b26239c14a402380ce128200dc24f00363b14026401b97ea173c1278f9f2246019c0e5800308b2445401885a7008a06642c09100801700141bb800308b20934127806717ea364476283110b0e3dec00d849d0942002ca4e8031010220443ea802322463e7c0df90f480471c64868805f2ab644fa00dc47f050e0db402f400d80221ffc30182331509000e010824f0006006c009802f001a16c401e868b004e195401185410055008e0178165015d006e006824d049e00ac00d8023000200b42a1951f01f100b601680030056003401b4023800600ac016800d0b62093401e8023006f065429f85b12cc20cac32a84fc8037000c01594990036093c03381cb08ee4452015c01b00ce00aa016c003003600342d8806726b2072429f84e7226e3fba00dc03d007e00a400880030082315c9dc802d18e20034002824d049e0264560801b0c060f3c60c8037218d010601f803d005e00a201fc03f27720034002824d013200bc04d801a807f00fc9dc800d000616c4126803d0192008e00885490a8201c43838019018a031c4fe802329ae195436d84f2807f4ee45a8402d8f82093c126800d007a4454002809905320f3c014802f00350036006824f0006093404c802d005e004c3f9803f159e03f42888c6c807f004c972402d802200344ea8004801b019c006802b8f820722006c0032932093c12680cd2cc2315c00686550059006e0088c7101ca03bc3018001198e0064326837e80071f0401080672c2600440108005000600bc4ea40038f8200ac127824d0042000c00d80e314e62bc40338c4501aa2f8a00dc24f049a00840158003007a00a42a3832d0531000e01e80670e3a1c5c9dc8011002631c404c80c50052031c68b888316960a6403a8b7f02720d2401f852d016e2bbc06787590162055c0a884310006006c562403f802213fc63888010c9a033a015c7c100ce0084b094007800a101431391df1d6a03fa002c01f1e762fd4897800700ce3d341728c0900564d5c8ac92591022205c409877510861de4002914b088a067c1284005807e4554002844d222244d40ac86b125ed00fe00886ad021a110c8499135148e0f9c2518d37003100ae23a845d22b22fec8a540078022406c897847702aa001c0008f4d0cb603b401e824d0122)) (q (ReplayFast.packedGroup 4 0x5ab400080030769006601d809e801b006403f82f5001a027a005ca61003a006c0108b4700d6008c0358b471862002c646809700362f5c01284050382047c08d801e804b2f5c0058c8d0eda025c00d8c311196202c3dc8021272a5abc56d833509fe07640dd94188047324c10781a8803f2b6ca298c7480171574005401d98620b9c5eb401797ea3022003c5a904b5000600e80070042005c000401d8a5a14dc007808b0a5a1c4c3f840118022007200dc011008500660088c70802f00440694015802200d2006c4170385001e01781010e2609440c0870d0e26541c29880388007093c01e8003000e005429b800c802b51dc38e400d804a0022005c01100f500260088014800f008400883770006093401e824f00ce0014005800d0f462fd47628199008a2d0c003800100c6005c00482a9201a01d41e78027202d00260e5804d211600240194017849e019c3d1806300ce2fd4898824f0f46066484a8ec522ae448c6c8859b0006116400b805d111900365fa800b000a000c126803d049e019c006900d00ea0f3c1e28019202d00361bb800b000a000c126824f00460034898803d07720f1489f8019804e0002006c03d001600141bb801b0dee00ac014824f049a000c00f80a5012200f400286f70056440c0118067003215140028b510ace) (q (ReplayFast.packedGroup 3 0x14b42b480030ed214ec39e874500aa226428683db195a03143a940118022004e000800d002e007c1818bf500261af4127849903021d4a008c01f0006064417482d1001e3b32000c0030a760bd400b800d019a0054296856900061da429d8011003a1d4c000818107d6018428693370042218400c8fa48023004c190800d002e2324007968d002a428c27f80030a7600840088a551796006461280e1159d004600b800d000610143e08010803f000c29d82f4802f005c00187690026222200bc24f002d00763e08003800614dc00bc021002d00365fa965b0a760074001807f001a255c0fe805108ea11e41e68f86803b) (ReplayFast.packedGroup 2 0x42006c00480050002180c0054001801a005c2b4919b002e1da40008003001e1c1c0034003802a007c00981910022005c0068bf500061da444c86cb016a1d4c00b852d000614ec06280eb04ce114200ac011003e005c000800d17ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30868 : (runProg 6 (evenMask 217) (s30868,get4 s30868 0) p30868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h84 h86 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7074,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4930 u76 76) u84 84),(R Z7757 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R Z5655 u96 96),Z2028,Z2028⟩,⟨(R u38 Z2761 38),(R Z6372 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z194,Z3842,Z7299,Z194⟩,⟨Z1236,(R Z5052 u76 76),Z1236,Z1236⟩,⟨Z2156,(R (R Z5779 u36 36) u100 100),Z2156,Z2156⟩,⟨Z3005,Z6558,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),(R Z4525 u96 96),(R Z7501 u88 88),(R u1 Z414 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5208 u84 84) u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2349,Z5972,Z2349,Z2349⟩,⟨Z3201,Z6742,Z3201,Z3201⟩⟩,⟨⟨Z690,Z4812,(R Z7628 u118 118),Z690⟩,⟨(R Z1787 u36 36),(R (R Z5468 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2518 49),Z6123,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z6887 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7096,(R u65 Z32 65)⟩,⟨Z975,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z7813 u118 118),Z975⟩,⟨Z2066,Z5706,Z2066,Z2066⟩,⟨Z2855,Z6410,Z2855,Z2855⟩⟩,⟨⟨Z275,Z4024,Z7335,Z275⟩,⟨Z1298,(R Z5103 u90 90),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z5824,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3056 127),Z6599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,Z4657,(R (R Z7520 u88 88) u118 118),Z478⟩,⟨Z1500,(R Z5245 u84 84),Z1500,Z1500⟩,⟨(R u38 Z2365 38),Z6014,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3232 63),Z6785,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4851 u96 96),Z7651,Z714⟩,⟨Z1912,Z5507,Z1912,Z1912⟩,⟨(R u49 Z2544 49),(R Z6164 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z6951 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3726,Z7121,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1052 86),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2110,(R Z5735 u96 96),Z2110,Z2110⟩,⟨(R Z2910 u88 88),(R Z6486 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4092 u76 76),Z7396,(R u79 Z335 79)⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨(R u44 Z2246 44),Z5846,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,(R Z6647 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4737 u76 76) u90 90),(R Z7546 u88 88),(R u15 Z524 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6051,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3255 127),Z6815,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4876,Z7691,(R u15 Z735 15)⟩,⟨(R u38 Z1934 38),(R (R Z5538 u90 90) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2623 113),Z6268,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z6984,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7149,(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2140 44),(R (R Z5763 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2958 113),(R Z6527 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R Z4244 u84 84),Z7446,Z378⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨Z2317,Z5869,Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R Z6702 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4765,(R Z7586 u118 118),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2466 44),Z6087,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3273 63),Z6845,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4902,(R Z7732 u118 118),(R u79 Z757 79)⟩,⟨Z1998,(R Z5569 u90 90),Z1998,Z1998⟩,⟨(R Z2695 u84 84),Z6312,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3542,Z7013,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7083 u88 88),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4935 u76 76) u84 84),Z7765,Z922⟩,⟨(R u38 Z2033 38),(R Z5660 u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2814 63),(R Z6386 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R Z7308 u88 88),(R u1 Z213 1)⟩,⟨Z1274,(R (R Z5059 u84 84) u90 90),Z1274,Z1274⟩,⟨Z2170,(R (R Z5783 u36 36) u100 100),Z2170,Z2170⟩,⟨(R Z3014 u90 90),(R Z6563 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4560 u36 36) u100 100),(R Z7505 u88 88),(R u65 Z437 65)⟩,⟨Z1470,(R Z5216 u84 84),Z1470,Z1470⟩,⟨(R u38 Z2353 38),Z5982,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3210,Z6764,Z3210,Z3210⟩⟩,⟨⟨Z694,(R Z4819 u90 90),Z7633,Z694⟩,⟨Z1808,Z5490,Z1808,Z1808⟩,⟨(R u113 Z2527 113),Z6132,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7107,(R u1 Z37 1)⟩,⟨Z979,(R (R Z4974 u76 76) u90 90),Z7819,Z979⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5712 u36 36) u96 96) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2872,Z6428,Z2872,Z2872⟩⟩,⟨⟨(R u86 Z285 86),(R Z4052 u76 76),Z7350,(R u86 Z285 86)⟩,⟨Z1307,(R Z5108 u90 90),Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z5829,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,Z4680,(R Z7525 u88 88),Z484⟩,⟨Z1506,(R Z5254 u84 84),Z1506,Z1506⟩,⟨Z2371,(R Z6022 u118 118),Z2371,Z2371⟩,⟨(R u63 Z3237 63),(R Z6794 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R Z4855 u96 96),(R Z7665 u118 118),Z718⟩,⟨(R Z1920 u102 102),(R Z5519 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2569 113),(R Z6238 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R (R Z6957 u88 88) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7127,(R u1 Z89 1)⟩,⟨(R Z1075 u81 81),(R (R Z5007 u76 76) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2121,(R Z5739 u96 96),Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6494,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4108 u76 76),(R Z7403 u88 88),(R u79 Z344 79)⟩,⟨Z1390,(R Z5145 u96 96),Z1390,Z1390⟩,⟨(R u44 Z2254 44),Z5851,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3119,Z6663,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),(R Z4744 u76 76),(R Z7551 u88 88),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5290 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2400 u102 102),Z6059,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3259 127),Z6819,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4885,Z7697,(R u79 Z744 79)⟩,⟨(R u38 Z1938 38),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6993,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7156 u118 118),Z141⟩,⟨Z1187,(R Z5032 u76 76),Z1187,Z1187⟩,⟨Z2144,(R (R Z5767 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2984,Z6534,Z2984,Z2984⟩⟩,⟨⟨Z386,Z4360,Z7465,Z386⟩,⟨Z1407,Z5173,Z1407,Z1407⟩,⟨Z2327,Z5883,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6710 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4774 u36 36) u84 84) u100 100),Z7590,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2495,Z6092,Z2495,Z2495⟩,⟨(R u127 Z3293 127),Z6856,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4909 u76 76),Z7741,(R u15 Z762 15)⟩,⟨Z2006,(R Z5577 u90 90),Z2006,Z2006⟩,⟨(R (R Z2699 u84 84) u100 100),Z6347,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3560,(R Z7020 u118 118),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7087 u88 88),(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z4956 u36 36) u76 76) u100 100),Z7773,Z960⟩,⟨Z2040,(R (R Z5670 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2837 127),(R (R Z6394 u88 88) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7313 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5066 u84 84),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2180,(R (R Z5787 u36 36) u100 100),Z2180,Z2180⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4572 u36 36) u100 100),(R (R Z7510 u88 88) u118 118),(R u65 Z447 65)⟩,⟨Z1490,(R (R Z5223 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u38 Z2357 38),Z5991,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3219,Z6769,Z3219,Z3219⟩⟩,⟨⟨Z702,(R Z4827 u96 96),(R Z7641 u118 118),Z702⟩,⟨(R Z1814 u100 100),Z5496,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2532 113),Z6140,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7111,(R u1 Z44 1)⟩,⟨Z989,(R (R Z4978 u76 76) u90 90),Z7841,Z989⟩,⟨Z2084,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2084,Z2084⟩,⟨Z2883,Z6446,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4068 u76 76) u90 90),(R Z7360 u118 118),(R u15 Z308 15)⟩,⟨Z1341,(R Z5114 u90 90),Z1341,Z1341⟩,⟨Z2235,Z5833,Z2235,Z2235⟩,⟨(R u44 Z3087 44),Z6620,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4693,(R Z7530 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1513,(R (R Z5264 u84 84) u96 96),Z1513,Z1513⟩,⟨Z2380,Z6031,Z2380,Z2380⟩,⟨(R u63 Z3247 63),(R Z6798 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R (R Z4860 u36 36) u100 100),Z7682,Z722⟩,⟨(R u38 Z1926 38),(R Z5528 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6246,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3437,Z6971,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,Z7133,(R u1 Z103 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5011 u76 76) u96 96),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2131,(R Z5746 u96 96),Z2131,Z2131⟩,⟨(R u113 Z2940 113),Z6502,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z357,Z4168,(R Z7410 u88 88),Z357⟩,⟨Z1395,(R (R Z5151 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5859,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3123 u108 108),Z6672,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),Z4753,(R (R Z7562 u88 88) u118 118),(R u44 Z569 44)⟩,⟨Z1617,(R Z5296 u84 84),Z1617,Z1617⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6064,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6827 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4890,Z7709,(R u79 Z748 79)⟩,⟨(R u38 Z1942 38),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2656,Z6291,Z2656,Z2656⟩,⟨Z3506,Z6998,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,(R Z7161 u118 118),(R Z164 u36 36)⟩,⟨Z1191,(R Z5040 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2148 44),(R (R Z5771 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2989,Z6539,Z2989,Z2989⟩⟩,⟨⟨Z397,(R (R Z4432 u36 36) u100 100),(R Z7488 u118 118),Z397⟩,⟨Z1411,Z5177,Z1411,Z1411⟩,⟨Z2338,Z5930,Z2338,Z2338⟩,⟨Z3175,(R Z6717 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4799 u90 90),(R Z7595 u118 118),(R u79 Z658 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5454 u36 36) u96 96) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2504,Z6100,Z2504,Z2504⟩,⟨(R Z3316 u96 96),(R Z6867 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4917 u76 76),(R Z7746 u118 118),(R u15 Z766 15)⟩,⟨Z2013,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2013,Z2013⟩,⟨(R u49 Z2719 49),(R Z6354 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7032 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7092 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4964 u76 76),(R Z7801 u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨Z2050,Z5692,Z2050,Z2050⟩,⟨(R u127 Z2847 127),(R Z6400 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3881,Z7322,Z247⟩,⟨Z1291,(R Z5091 u96 96),Z1291,Z1291⟩,⟨(R Z2184 u108 108),Z5819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),Z6588,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R (R Z4588 u36 36) u100 100),(R Z7515 u88 88),Z459⟩,⟨Z1495,(R (R Z5232 u84 84) u90 90),Z1495,Z1495⟩,⟨Z2361,Z5999,Z2361,Z2361⟩,⟨Z3226,Z6776,Z3226,Z3226⟩⟩,⟨⟨Z708,(R (R Z4839 u36 36) u100 100),Z7646,Z708⟩,⟨(R u38 Z1873 38),Z5503,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6156,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3392,Z6938,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7116 u118 118),(R u65 Z65 65)⟩,⟨(R Z1044 u22 22),(R Z4989 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2105,(R Z5728 u96 96),Z2105,Z2105⟩,⟨(R Z2906 u118 118),Z6456,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4079 u76 76) u96 96),Z7380,(R u15 Z320 15)⟩,⟨Z1367,(R (R Z5128 u36 36) u100 100),Z1367,Z1367⟩,⟨(R Z2240 u108 108),Z5839,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,Z6628,Z3099,Z3099⟩⟩,⟨⟨(R Z510 u90 90),Z4720,(R Z7542 u88 88),(R Z510 u90 90)⟩,⟨(R u86 Z1534 86),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2387,Z6043,Z2387,Z2387⟩,⟨(R u127 Z3251 127),(R Z6803 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4864 u36 36) u100 100),(R Z7687 u118 118),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),(R (R Z5534 u90 90) u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2598 49),Z6255,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z6978,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7143 u118 118),(R u65 Z117 65)⟩,⟨Z1154,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨Z2136,(R Z5750 u96 96),Z2136,Z2136⟩,⟨(R u113 Z2952 113),Z6518,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,Z4184,(R Z7421 u118 118),Z372⟩,⟨Z1399,(R (R Z5155 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2295,Z5863,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z6696 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4758 u36 36) u100 100),(R (R Z7566 u88 88) u118 118),(R u44 Z585 44)⟩,⟨Z1630,(R Z5310 u84 84),Z1630,Z1630⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6837 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4898,(R Z7716 u118 118),(R u79 Z752 79)⟩,⟨Z1977,(R Z5559 u90 90),Z1977,Z1977⟩,⟨(R Z2671 u36 36),Z6300,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,(R Z7007 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R Z7170 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1201,(R Z5044 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2152 44),(R (R Z5775 u36 36) u100 100),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2994,Z6547,Z2994,Z2994⟩⟩,⟨⟨(R Z403 u88 88),Z4492,(R Z7494 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5184,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨Z3196,(R Z6734 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4806,Z7611,Z671⟩,⟨(R Z1763 u102 102),(R Z5462 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2511 49),(R Z6114 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6880,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4923 u76 76) u84 84) u90 90),(R Z7752 u118 118),(R u79 Z788 79)⟩,⟨Z2022,(R (R Z5613 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u113 Z2744 113),(R Z6362 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7057,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7080 u118 118),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z4931 u76 76) u84 84),Z7758,(R u86 (R u82 Z909 82) 86)⟩,⟨Z2029,(R Z5656 u96 96),Z2029,Z2029⟩,⟨(R u38 Z2767 38),(R Z6375 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,Z7304,(R u1 Z200 1)⟩,⟨Z1259,(R Z5054 u76 76),Z1259,Z1259⟩,⟨Z2167,(R (R Z5780 u36 36) u100 100),Z2167,Z2167⟩,⟨Z3008,Z6559,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z415 1),(R Z4527 u96 96),(R Z7502 u88 88),(R u1 Z415 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5210 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u38 Z2350 38),(R Z5974 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3202,Z6745,Z3202,Z3202⟩⟩,⟨⟨Z691,(R Z4814 u90 90),Z7629,Z691⟩,⟨(R Z1788 u36 36),(R (R Z5469 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2524 49),Z6124,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3649,Z7097,(R (R u65 Z34 65) u81 81)⟩,⟨Z976,(R (R Z4971 u76 76) u90 90),(R Z7815 u118 118),Z976⟩,⟨Z2076,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2076,Z2076⟩,⟨Z2859,Z6411,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z276 86),Z4036,Z7339,(R u86 Z276 86)⟩,⟨Z1300,(R (R Z5104 u90 90) u96 96),Z1300,Z1300⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6600,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,Z4660,(R Z7521 u88 88),Z481⟩,⟨Z1501,(R (R Z5247 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u38 Z2366 38),Z6015,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3233 63),Z6790,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,(R Z4852 u96 96),Z7660,Z715⟩,⟨Z1917,(R Z5509 u90 90),Z1917,Z1917⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z6952 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7124,(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),(R (R Z5004 u76 76) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2112,(R Z5736 u96 96),Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6487 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4096 u76 76),(R Z7397 u118 118),(R u79 Z340 79)⟩,⟨Z1376,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1376,Z1376⟩,⟨(R u44 Z2248 44),Z5847,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3112,(R Z6648 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),(R Z4738 u76 76),(R Z7548 u88 88),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2397,Z6052,Z2397,Z2397⟩,⟨(R u127 Z3256 127),(R Z6816 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4878,Z7693,(R u15 Z741 15)⟩,⟨(R u38 Z1935 38),(R (R Z5539 u90 90) u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,Z6986,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7150 u118 118),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R Z5029 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,(R (R Z5764 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2965,(R Z6528 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z379,(R Z4328 u96 96),Z7450,Z379⟩,⟨Z1404,Z5168,Z1404,Z1404⟩,⟨Z2318,Z5870,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6703 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4767,Z7587,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u44 Z2467 44),Z6088,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3274 63),(R Z6846 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4904 u76 76) u84 84),Z7733,(R u15 Z759 15)⟩,⟨Z2001,(R Z5571 u90 90),Z2001,Z2001⟩,⟨(R (R Z2696 u84 84) u100 100),Z6334,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3546,(R Z7014 u118 118),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7084 u88 88),(R u1 Z15 1)⟩,⟨Z938,(R (R Z4936 u76 76) u84 84),(R Z7766 u118 118),Z938⟩,⟨(R u38 Z2034 38),(R (R Z5665 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z2815 63),(R Z6388 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R Z7309 u88 88),(R u65 Z221 65)⟩,⟨Z1277,(R Z5061 u84 84),Z1277,Z1277⟩,⟨Z2171,(R (R Z5784 u36 36) u100 100),Z2171,Z2171⟩,⟨(R Z3015 u90 90),(R Z6564 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4564 u36 36) u100 100),(R Z7506 u88 88),(R u65 Z440 65)⟩,⟨Z1471,(R Z5218 u84 84),Z1471,Z1471⟩,⟨Z2354,Z5984,Z2354,Z2354⟩,⟨Z3213,(R Z6765 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z695,(R Z4820 u90 90),Z7635,Z695⟩,⟨Z1809,Z5491,Z1809,Z1809⟩,⟨(R u113 Z2528 113),Z6135,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7108,(R u1 Z39 1)⟩,⟨Z980,(R (R Z4975 u76 76) u90 90),(R Z7828 u118 118),Z980⟩,⟨(R Z2080 u102 102),(R (R (R Z5713 u36 36) u96 96) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2875,Z6434,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z287 86),(R Z4064 u76 76),(R Z7351 u118 118),(R u86 Z287 86)⟩,⟨(R Z1310 u18 18),(R Z5110 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2229,Z5830,Z2229,Z2229⟩,⟨Z3071,Z6615,Z3071,Z3071⟩⟩,⟨⟨Z485,Z4685,(R Z7527 u88 88),Z485⟩,⟨Z1507,(R Z5255 u84 84),Z1507,Z1507⟩,⟨Z2375,(R Z6023 u118 118),Z2375,Z2375⟩,⟨(R u63 Z3238 63),(R Z6795 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R Z4856 u96 96),Z7669,Z719⟩,⟨(R Z1922 u102 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2570 113),(R Z6240 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z6958 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,Z7129,(R u1 Z90 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5008 u76 76) u96 96),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2122,(R Z5740 u96 96),Z2122,Z2122⟩,⟨(R u49 Z2926 49),Z6495,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4116 u76 76),(R Z7404 u88 88),(R u79 Z346 79)⟩,⟨Z1392,(R Z5147 u96 96),Z1392,Z1392⟩,⟨(R u44 Z2255 44),Z5853,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3120 u108 108),(R Z6667 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4745 u76 76),(R (R Z7555 u88 88) u118 118),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5292 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z6821,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4886,Z7705,(R u79 Z745 79)⟩,⟨(R u38 Z1939 38),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,Z6994,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3793,Z7157,Z158⟩,⟨Z1188,(R Z5036 u76 76),Z1188,Z1188⟩,⟨Z2145,(R (R Z5768 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2985,Z6535,Z2985,Z2985⟩⟩,⟨⟨Z390,(R Z4400 u90 90),(R Z7466 u118 118),Z390⟩,⟨Z1408,Z5174,Z1408,Z1408⟩,⟨Z2328,Z5890,Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6711 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4777 u84 84),Z7591,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),(R Z6095 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3295 127),Z6860,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4910 u76 76) u96 96),Z7742,(R u15 Z763 15)⟩,⟨Z2007,(R Z5578 u90 90),Z2007,Z2007⟩,⟨Z2700,Z6348,Z2700,Z2700⟩,⟨Z3563,Z7021,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7088 u88 88),(R u65 Z21 65)⟩,⟨Z961,(R Z4960 u76 76),(R Z7774 u118 118),Z961⟩,⟨(R u38 Z2044 38),(R (R Z5671 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2840 127),(R (R Z6396 u88 88) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7318 u88 88) u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5069 u84 84),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2181,(R (R Z5788 u36 36) u100 100),Z2181,Z2181⟩,⟨(R u63 Z3025 63),Z6579,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4576 u36 36) u100 100),(R Z7511 u88 88),(R u65 Z449 65)⟩,⟨Z1491,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1491,Z1491⟩,⟨Z2358,Z5992,Z2358,Z2358⟩,⟨Z3222,Z6771,Z3222,Z3222⟩⟩,⟨⟨Z704,Z4831,Z7642,Z704⟩,⟨(R Z1815 u100 100),Z5497,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2534 113),Z6143,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z6918 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,Z7112,(R u65 Z62 65)⟩,⟨Z990,(R (R Z4980 u76 76) u96 96),(R Z7842 u118 118),Z990⟩,⟨Z2086,(R Z5725 u96 96),Z2086,Z2086⟩,⟨Z2884,Z6448,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z309 15),(R Z4072 u76 76),(R Z7368 u118 118),(R u15 Z309 15)⟩,⟨Z1343,Z5120,Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z5834,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3088 44),(R Z6623 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z507 u76 76),Z4696,(R Z7532 u88 88),(R Z507 u76 76)⟩,⟨Z1516,(R (R Z5265 u84 84) u96 96),Z1516,Z1516⟩,⟨Z2381,Z6032,Z2381,Z2381⟩,⟨(R u127 Z3248 127),(R Z6799 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R (R Z4861 u36 36) u100 100),(R Z7683 u118 118),Z723⟩,⟨(R u38 Z1927 38),(R Z5529 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6248,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7134,(R u1 Z104 1)⟩,⟨Z1129,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2133,(R Z5747 u96 96),Z2133,Z2133⟩,⟨(R u113 Z2943 113),Z6504,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,Z4176,Z7411,Z365⟩,⟨Z1396,(R (R Z5152 u36 36) u100 100),Z1396,Z1396⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5860,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3124,Z6690,Z3124,Z3124⟩⟩,⟨⟨Z579,(R Z4754 u90 90),(R Z7563 u88 88),Z579⟩,⟨Z1627,(R Z5297 u84 84),Z1627,Z1627⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6067,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z6832,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4891,(R Z7710 u118 118),(R u79 Z749 79)⟩,⟨(R u38 Z1943 38),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2665,Z6292,Z2665,Z2665⟩,⟨Z3510,(R Z6999 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3810,Z7162,(R Z165 u36 36)⟩,⟨Z1192,(R Z5041 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2149 44),(R (R Z5772 u36 36) u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨(R Z400 u88 88),Z4456,(R Z7489 u88 88),(R Z400 u88 88)⟩,⟨Z1412,Z5179,Z1412,Z1412⟩,⟨Z2339,(R Z5947 u118 118),Z2339,Z2339⟩,⟨Z3177,Z6728,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4800,Z7596,(R u79 Z659 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5457 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2505 u108 108),Z6106,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3317,(R Z6872 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R Z4918 u76 76),Z7747,(R u15 Z767 15)⟩,⟨Z2015,(R Z5605 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2738 113),(R Z6356 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3574,(R Z7036 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7093 u88 88) u118 118),(R u65 Z27 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4966 u76 76) u90 90),Z7805,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2055 u36 36),Z5698,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2849 127),Z6402,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3885,Z7329,(R u38 Z251 38)⟩,⟨Z1292,(R (R Z5092 u36 36) u100 100),Z1292,Z1292⟩,⟨(R Z2185 u108 108),Z5820,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4636,(R Z7516 u88 88),Z471⟩,⟨Z1496,(R (R Z5234 u84 84) u90 90),Z1496,Z1496⟩,⟨(R u38 Z2362 38),Z6003,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3227 u118 118),(R Z6777 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z710,Z4842,Z7648,Z710⟩,⟨Z1886,Z5504,Z1886,Z1886⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨Z3393,(R Z6947 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,Z7117,(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R (R Z4991 u76 76) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,(R Z5732 u96 96),Z2107,Z2107⟩,⟨(R (R Z2907 u88 88) u118 118),Z6460,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4080 u76 76) u96 96),(R Z7381 u118 118),(R u79 Z328 79)⟩,⟨Z1369,Z5131,Z1369,Z1369⟩,⟨Z2241,Z5840,Z2241,Z2241⟩,⟨Z3101,Z6631,Z3101,Z3101⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4732,(R Z7543 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨(R u86 Z1535 86),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,Z6044,Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4865 u36 36) u100 100),Z7688,(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R (R Z5535 u90 90) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2610 49),Z6256,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z6980 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7144,(R u65 Z118 65)⟩,⟨Z1167,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨(R u44 Z2137 44),(R Z5751 u96 96),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2953 113),Z6519,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z374,(R Z4196 u84 84),Z7426,Z374⟩,⟨Z1400,(R (R Z5156 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z6698,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z586,Z4760,Z7567,Z586⟩,⟨Z1631,(R Z5311 u84 84),Z1631,Z1631⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6075,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6841,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4899,(R Z7728 u118 118),(R u79 Z753 79)⟩,⟨Z1983,(R Z5560 u90 90),Z1983,Z1983⟩,⟨Z2678,Z6308,Z2678,Z2678⟩,⟨Z3524,Z7009,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3829,Z7171,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1202,(R Z5045 u76 76),Z1202,Z1202⟩,⟨Z2153,(R (R Z5776 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2997,Z6548,Z2997,Z2997⟩⟩,⟨⟨(R Z404 u88 88),Z4500,(R Z7498 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5186,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3197,Z6736,Z3197,Z3197⟩⟩,⟨⟨Z677,Z4807,Z7614,Z677⟩,⟨Z1765,(R Z5463 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2513 49),(R Z6116 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3323,(R Z6881 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4924 u76 76) u84 84),Z7753,(R u79 Z793 79)⟩,⟨Z2024,Z5639,Z2024,Z2024⟩,⟨(R u113 Z2745 113),(R Z6364 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7065,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7081,(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R Z4933 u76 76) u84 84),Z7763,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2030,(R Z5658 u96 96),Z2030,Z2030⟩,⟨(R Z2775 u22 22),(R Z6376 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R Z7305 u118 118),(R u1 Z201 1)⟩,⟨Z1260,(R Z5056 u76 76),Z1260,Z1260⟩,⟨Z2168,(R (R Z5781 u36 36) u100 100),Z2168,Z2168⟩,⟨Z3012,Z6560,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z426 1),(R Z4544 u96 96),(R Z7503 u88 88),(R u1 Z426 1)⟩,⟨Z1447,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1447,Z1447⟩,⟨Z2351,(R Z5976 u88 88),Z2351,Z2351⟩,⟨Z3203,(R Z6746 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z692,(R (R Z4815 u90 90) u96 96),Z7631,Z692⟩,⟨(R Z1789 u36 36),(R (R Z5470 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2525 113),Z6128,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7101,Z35⟩,⟨Z977,(R (R Z4972 u76 76) u90 90),Z7816,Z977⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5710 u36 36) u96 96) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2863,Z6412,Z2863,Z2863⟩⟩,⟨⟨(R u86 Z281 86),(R Z4049 u76 76),Z7340,(R u86 Z281 86)⟩,⟨Z1301,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z5826,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z6603,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z482,Z4668,(R Z7523 u88 88),Z482⟩,⟨Z1503,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1503,Z1503⟩,⟨Z2367,Z6016,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z6791 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,(R Z4853 u96 96),Z7663,Z716⟩,⟨(R Z1918 u102 102),(R (R Z5510 u90 90) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z6955 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3733,Z7125,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1057 86),(R (R Z5005 u76 76) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2113,(R Z5737 u96 96),Z2113,Z2113⟩,⟨Z2912,(R Z6488 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),(R Z4100 u76 76),(R Z7399 u88 88),(R u79 Z341 79)⟩,⟨Z1387,(R Z5141 u96 96),Z1387,Z1387⟩,⟨(R u44 Z2249 44),Z5848,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3115,Z6651,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4740 u76 76) u96 96),(R Z7549 u88 88),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u102 102),Z6054,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),Z6817,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4881,Z7694,(R u79 Z742 79)⟩,⟨(R u38 Z1936 38),(R (R Z5540 u90 90) u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2632 113),Z6279,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z6990 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,Z7151,(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R Z5030 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,(R (R Z5765 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2977,Z6530,Z2977,Z2977⟩⟩,⟨⟨Z380,(R (R Z4332 u36 36) u100 100),(R Z7451 u118 118),Z380⟩,⟨Z1405,Z5169,Z1405,Z1405⟩,⟨Z2319,Z5872,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6704 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4769 u84 84),Z7588,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5428 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,Z6090,Z2478,Z2478⟩,⟨(R u127 Z3291 127),Z6847,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4906 u76 76),Z7734,(R u15 Z760 15)⟩,⟨Z2002,(R Z5572 u90 90),Z2002,Z2002⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6344 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3553,Z7015,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7085 u88 88),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4952 u76 76) u90 90),Z7767,Z940⟩,⟨Z2038,(R (R Z5668 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u63 Z2826 63),(R Z6391 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7310 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5062 u84 84) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2172,(R (R Z5785 u36 36) u100 100),Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z6567,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4565 u36 36) u100 100),(R Z7508 u88 88),(R u65 Z441 65)⟩,⟨Z1478,(R Z5220 u84 84),Z1478,Z1478⟩,⟨Z2355,Z5988,Z2355,Z2355⟩,⟨Z3215,Z6767,Z3215,Z3215⟩⟩,⟨⟨Z696,(R Z4823 u90 90),Z7639,Z696⟩,⟨(R Z1812 u100 100),Z5493,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7109,(R u1 Z40 1)⟩,⟨Z987,(R (R Z4976 u76 76) u90 90),(R Z7832 u118 118),Z987⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5714 u36 36) u96 96) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2878,(R Z6443 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4065 u76 76) u90 90),Z7355,(R u86 Z290 86)⟩,⟨Z1311,(R Z5111 u90 90),Z1311,Z1311⟩,⟨Z2230,Z5831,Z2230,Z2230⟩,⟨(R u44 Z3085 44),Z6616,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z492,Z4688,(R Z7528 u88 88),Z492⟩,⟨Z1510,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z1510,Z1510⟩,⟨Z2377,Z6027,Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z6796 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,(R Z4857 u96 96),(R Z7671 u118 118),Z720⟩,⟨Z1923,(R Z5524 u90 90),Z1923,Z1923⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6242,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3420,(R Z6969 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,Z7130,(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5009 u76 76) u96 96),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,(R Z5741 u96 96),Z2128,Z2128⟩,⟨(R u49 Z2929 49),Z6496,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,(R Z4120 u76 76),(R Z7408 u88 88),Z349⟩,⟨Z1393,(R (R Z5149 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u44 Z2258 44),Z5857,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3121 u108 108),(R Z6668 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4747 u76 76),(R Z7556 u88 88),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5294 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6062,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z6825,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4887,Z7706,(R u79 Z746 79)⟩,⟨(R u38 Z1940 38),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2636 113),(R Z6288 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,Z6995,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3794,Z7159,Z162⟩,⟨Z1189,(R Z5038 u76 76),Z1189,Z1189⟩,⟨Z2146,(R (R Z5769 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2986,Z6536,Z2986,Z2986⟩⟩,⟨⟨Z392,(R Z4408 u90 90),Z7467,Z392⟩,⟨Z1409,Z5175,Z1409,Z1409⟩,⟨Z2329,Z5911,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6712 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4782 u84 84),Z7593,(R u79 Z656 79)⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R Z2502 u108 108),(R Z6096 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3296 127),(R Z6861 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4911 u36 36) u76 76) u100 100),Z7744,(R u15 Z764 15)⟩,⟨Z2009,(R Z5581 u90 90),Z2009,Z2009⟩,⟨(R u49 Z2706 49),(R Z6350 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,(R Z7025 u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7089 u88 88),(R u65 Z23 65)⟩,⟨Z962,(R Z4962 u76 76),Z7799,Z962⟩,⟨(R u38 Z2045 38),Z5689,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2841 127),(R Z6398 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7319 u88 88),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),(R Z5070 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2182,Z5817,Z2182,Z2182⟩,⟨(R u63 Z3031 63),Z6580,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4580 u36 36) u100 100),(R Z7512 u88 88),(R u65 Z450 65)⟩,⟨Z1492,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1492,Z1492⟩,⟨(R u38 Z2359 38),Z5995,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3224 u118 118),Z6773,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z706,Z4835,Z7644,Z706⟩,⟨Z1817,Z5499,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z6147,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,Z6929,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7114,(R u65 Z63 65)⟩,⟨Z995,(R (R (R Z4981 u36 36) u76 76) u100 100),Z995,Z995⟩,⟨Z2089,(R Z5726 u96 96),Z2089,Z2089⟩,⟨Z2891,Z6450,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z315 15),(R Z4076 u76 76),Z7374,(R u15 Z315 15)⟩,⟨Z1364,Z5123,Z1364,Z1364⟩,⟨(R Z2237 u108 108),Z5835,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6624 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4704,(R (R Z7537 u88 88) u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1519,(R (R Z5266 u84 84) u96 96),Z1519,Z1519⟩,⟨Z2384,Z6039,Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z6800 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4862 u36 36) u100 100),Z7684,(R u15 Z726 15)⟩,⟨(R u38 Z1928 38),(R Z5531 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2594,Z6252,Z2594,Z2594⟩,⟨Z3452,Z6974,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7135 u118 118),(R u65 Z115 65)⟩,⟨Z1130,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1130,Z1130⟩,⟨Z2134,(R Z5748 u96 96),Z2134,Z2134⟩,⟨(R u113 Z2946 113),Z6507,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,Z4177,Z7413,Z366⟩,⟨Z1397,(R (R Z5153 u36 36) u100 100),Z1397,Z1397⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5861,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3125 63),Z6691,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4756,(R (R Z7564 u88 88) u118 118),(R u44 Z580 44)⟩,⟨Z1628,(R Z5299 u84 84),Z1628,Z1628⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6068,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z6835,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4892,Z7714,(R u79 Z750 79)⟩,⟨(R u38 Z1944 38),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2668 u36 36),(R Z6294 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,Z7000,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R Z7168 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1199,(R Z5042 u76 76),Z1199,Z1199⟩,⟨(R u44 Z2150 44),(R (R Z5773 u36 36) u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2991,Z6542,Z2991,Z2991⟩⟩,⟨⟨Z401,Z4464,(R Z7490 u88 88),Z401⟩,⟨Z1413,Z5180,Z1413,Z1413⟩,⟨Z2342,Z5955,Z2342,Z2342⟩,⟨Z3194,(R Z6729 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4802 u96 96),(R Z7603 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5458 u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z6108,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4920 u76 76),Z7750,(R u15 Z768 15)⟩,⟨Z2016,(R Z5606 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2739 113),(R Z6358 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7054 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7094 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4967 u76 76) u90 90),(R Z7806 u118 118),(R (R Z967 u81 81) u84 84)⟩,⟨Z2064,Z5702,Z2064,Z2064⟩,⟨(R u127 Z2850 127),Z6404,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3993 u90 90),Z7332,(R u38 Z262 38)⟩,⟨Z1294,Z5098,Z1294,Z1294⟩,⟨(R Z2186 u108 108),Z5822,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6595 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4644,(R Z7518 u88 88),Z472⟩,⟨Z1497,(R (R Z5236 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u38 Z2363 38),Z6007,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3228 u118 118),Z6778,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z712,Z4848,Z7649,Z712⟩,⟨Z1897,Z5505,Z1897,Z1897⟩,⟨(R u49 Z2542 49),(R Z6162 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,(R Z6948 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3706,Z7118,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1048 u22 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,(R Z5733 u96 96),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u118 118),Z6464,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7392,(R u79 Z331 79)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨(R u44 Z2243 44),Z5841,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3106,Z6639,Z3106,Z3106⟩⟩,⟨⟨Z512,(R Z4733 u76 76),(R (R Z7544 u88 88) u118 118),Z512⟩,⟨Z1536,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1536,Z1536⟩,⟨Z2393,(R Z6046 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z6805 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4866 u36 36) u100 100),Z7689,(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R (R Z5536 u90 90) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2621 113),Z6260,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z6982,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7146,(R u65 Z126 65)⟩,⟨Z1168,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨(R u44 Z2138 44),(R (R Z5761 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2955 113),Z6520,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z376,(R (R Z4212 u84 84) u96 96),Z7436,Z376⟩,⟨Z1401,Z5165,Z1401,Z1401⟩,⟨Z2303,Z5867,Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6699,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4761,Z7568,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,Z6079,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6842,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4900,Z7729,(R u79 Z754 79)⟩,⟨Z1989,(R Z5567 u90 90),Z1989,Z1989⟩,⟨Z2684,Z6310,Z2684,Z2684⟩,⟨Z3525,Z7010,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3830,(R Z7172 u118 118),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1205 u22 22),(R Z5047 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2154,(R (R Z5777 u36 36) u100 100),Z2154,Z2154⟩,⟨Z3002,Z6555,Z3002,Z3002⟩⟩,⟨⟨(R Z405 u88 88),Z4508,(R (R Z7499 u88 88) u118 118),(R Z405 u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5187,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z5967,Z2347,Z2347⟩,⟨Z3199,Z6737,Z3199,Z3199⟩⟩,⟨⟨Z688,Z4809,Z7617,Z688⟩,⟨Z1783,(R (R Z5465 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2514 49),Z6119,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z6882,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4926 u76 76) u84 84) u96 96),Z7755,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,Z5649,Z2025,Z2025⟩,⟨(R Z2750 u118 118),(R Z6368 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3593,(R Z7066 u118 118),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7082 u88 88),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4934 u76 76) u84 84),(R Z7764 u118 118),Z917⟩,⟨(R u38 Z2032 38),(R Z5659 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2806,(R Z6380 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R Z7307 u88 88),(R u1 Z206 1)⟩,⟨Z1273,(R Z5058 u84 84),Z1273,Z1273⟩,⟨Z2169,(R (R Z5782 u36 36) u100 100),Z2169,Z2169⟩,⟨(R Z3013 u90 90),(R Z6562 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4548 u96 96),(R Z7504 u88 88),(R u65 Z434 65)⟩,⟨Z1452,(R Z5215 u84 84),Z1452,Z1452⟩,⟨Z2352,Z5980,Z2352,Z2352⟩,⟨Z3209,Z6747,Z3209,Z3209⟩⟩,⟨⟨Z693,(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7632 u118 118),Z693⟩,⟨Z1791,(R (R Z5472 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2526 113),Z6131,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6891,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7106,(R u1 Z36 1)⟩,⟨Z978,(R (R Z4973 u76 76) u90 90),(R Z7817 u118 118),Z978⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5711 u36 36) u96 96) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2871,Z6416,Z2871,Z2871⟩⟩,⟨⟨Z284,(R Z4051 u76 76),(R Z7341 u118 118),Z284⟩,⟨Z1304,(R Z5107 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2197 44),Z5827,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3062 127),Z6604,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z483,Z4676,(R Z7524 u88 88),Z483⟩,⟨Z1504,(R Z5251 u84 84),Z1504,Z1504⟩,⟨(R u38 Z2368 38),Z6019,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3235 63),(R Z6793 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,(R Z4854 u96 96),Z7664,Z717⟩,⟨(R Z1919 u102 102),(R Z5514 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R Z6956 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7126 u118 118),Z88⟩,⟨(R u86 Z1058 86),(R (R Z5006 u76 76) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2115,(R Z5738 u96 96),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6492,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4104 u76 76),(R Z7401 u88 88),(R u79 Z343 79)⟩,⟨Z1389,(R Z5144 u96 96),Z1389,Z1389⟩,⟨(R u44 Z2252 44),Z5849,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3118 u108 108),Z6659,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z7550 u88 88) u118 118),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u102 102),Z6056,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3258 127),Z6818,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4883,(R Z7695 u118 118),(R u79 Z743 79)⟩,⟨(R u38 Z1937 38),(R (R Z5541 u90 90) u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z6992,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7155,Z139⟩,⟨(R Z1180 u88 88),(R Z5031 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,(R (R Z5766 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2978,Z6532,Z2978,Z2978⟩⟩,⟨⟨Z383,Z4356,Z7461,Z383⟩,⟨Z1406,Z5172,Z1406,Z1406⟩,⟨Z2326,Z5874,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6707,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4770 u84 84) u90 90),Z7589,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5430 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2494,Z6091,Z2494,Z2494⟩,⟨(R u127 Z3292 127),(R Z6854 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4907 u76 76) u90 90),(R Z7739 u118 118),(R u15 Z761 15)⟩,⟨Z2004,(R Z5573 u90 90),Z2004,Z2004⟩,⟨(R (R Z2698 u84 84) u100 100),Z6346,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3557,Z7018,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7086 u88 88),(R u65 Z19 65)⟩,⟨Z941,(R (R Z4955 u76 76) u96 96),(R Z7768 u118 118),Z941⟩,⟨Z2039,(R (R Z5669 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2834 127),(R (R Z6393 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7311 u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5063 u36 36) u84 84) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2179,(R (R Z5786 u36 36) u100 100),Z2179,Z2179⟩,⟨(R Z3017 u90 90),Z6568,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4568 u36 36) u100 100),(R Z7509 u88 88),(R u65 Z446 65)⟩,⟨Z1479,(R (R Z5222 u84 84) u90 90),Z1479,Z1479⟩,⟨(R u38 Z2356 38),Z5990,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3216,Z6768,Z3216,Z3216⟩⟩,⟨⟨Z697,(R Z4825 u90 90),Z7640,Z697⟩,⟨(R Z1813 u100 100),Z5495,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z6899 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7110,(R u1 Z42 1)⟩,⟨Z988,(R (R Z4977 u76 76) u90 90),Z7839,Z988⟩,⟨Z2083,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2083,Z2083⟩,⟨Z2881,(R Z6444 u118 118),Z2881,Z2881⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4067 u76 76) u90 90),Z7359,(R Z295 u102 102)⟩,⟨(R Z1314 u18 18),(R Z5112 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2231,Z5832,Z2231,Z2231⟩,⟨Z3086,Z6618,Z3086,Z3086⟩⟩,⟨⟨Z503,Z4692,(R (R Z7529 u88 88) u118 118),Z503⟩,⟨Z1512,(R (R Z5261 u84 84) u96 96),Z1512,Z1512⟩,⟨Z2378,Z6028,Z2378,Z2378⟩,⟨(R u63 Z3242 63),(R Z6797 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4858 u96 96),Z7677,Z721⟩,⟨(R u38 Z1925 38),(R Z5525 u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2575 113),Z6244,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z6970,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7131,(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5010 u76 76) u96 96),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2130,(R Z5743 u96 96),Z2130,Z2130⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R (R Z4152 u36 36) u100 100),(R (R Z7409 u88 88) u118 118),Z353⟩,⟨Z1394,(R (R Z5150 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u44 Z2261 44),Z5858,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3122 u108 108),Z6671,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),(R Z7561 u88 88),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5295 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z6826,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4888,Z7708,(R u79 Z747 79)⟩,⟨(R u38 Z1941 38),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2647,Z6290,Z2647,Z2647⟩,⟨Z3505,Z6997,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,Z7160,(R Z163 u36 36)⟩,⟨Z1190,(R Z5039 u76 76),Z1190,Z1190⟩,⟨(R u44 Z2147 44),(R (R Z5770 u36 36) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2988,Z6538,Z2988,Z2988⟩⟩,⟨⟨Z394,(R Z4428 u96 96),Z7470,Z394⟩,⟨Z1410,Z5176,Z1410,Z1410⟩,⟨Z2330,Z5915,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6715,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4783 u84 84),Z7594,(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),Z5453,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2503 u108 108),Z6099,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3298 127),Z6865,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4914 u76 76),Z7745,(R u15 Z765 15)⟩,⟨Z2010,(R Z5585 u90 90),Z2010,Z2010⟩,⟨(R u49 Z2707 49),(R Z6352 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,Z7026,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7091 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4963 u76 76),Z7800,(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z2046 38),Z5691,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2846 127),(R Z6399 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7320,(R u65 Z239 65)⟩,⟨Z1289,(R Z5088 u90 90),Z1289,Z1289⟩,⟨(R Z2183 u108 108),Z5818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4584 u36 36) u100 100),(R Z7514 u88 88),(R u65 Z452 65)⟩,⟨Z1494,(R (R Z5228 u84 84) u90 90),Z1494,Z1494⟩,⟨Z2360,Z5996,Z2360,Z2360⟩,⟨(R Z3225 u118 118),Z6775,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z707,(R Z4838 u96 96),Z7645,Z707⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z6930 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3697,Z7115,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1023,(R Z4984 u76 76),Z1023,Z1023⟩,⟨Z2104,(R Z5727 u96 96),Z2104,Z2104⟩,⟨Z2902,Z6452,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4077 u76 76) u96 96),(R Z7375 u118 118),(R u15 Z318 15)⟩,⟨Z1366,(R Z5127 u96 96),Z1366,Z1366⟩,⟨(R Z2238 u108 108),Z5837,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6627,Z3093,Z3093⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4716,(R Z7539 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1525 u22 22),(R (R Z5267 u84 84) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2386,Z6040,Z2386,Z2386⟩,⟨(R u127 Z3250 127),(R Z6802 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4863 u36 36) u100 100),(R Z7685 u118 118),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2597 49),Z6254,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,Z6975,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7136,(R u65 Z116 65)⟩,⟨Z1153,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1153,Z1153⟩,⟨Z2135,(R Z5749 u96 96),Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6512,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,Z4179,Z7415,Z369⟩,⟨Z1398,(R (R Z5154 u36 36) u100 100),Z1398,Z1398⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5862,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3127 63),(R Z6695 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4757 u96 96),(R Z7565 u88 88),(R u44 Z581 44)⟩,⟨Z1629,(R Z5309 u84 84),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z6836,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4893,Z7715,(R u79 Z751 79)⟩,⟨(R u38 Z1949 38),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2670 u36 36),(R Z6296 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3519,Z7001,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3814,Z7169,(R (R Z189 u76 76) u100 100)⟩,⟨Z1200,(R Z5043 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2151 44),(R (R Z5774 u36 36) u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2992,Z6543,Z2992,Z2992⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4476 u36 36) u100 100),(R Z7491 u88 88),(R Z402 u88 88)⟩,⟨Z1414,Z5183,Z1414,Z1414⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨Z3195,Z6732,Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R Z4803 u36 36) u100 100),Z7609,Z669⟩,⟨(R Z1762 u100 100),(R Z5460 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R Z6879 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4922 u76 76) u84 84),Z7751,(R u79 Z786 79)⟩,⟨Z2019,(R (R Z5610 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u113 Z2743 113),(R Z6360 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7056,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,Z7095,(R u65 Z30 65)⟩,⟨(R Z969 u81 81),(R (R (R Z4968 u76 76) u90 90) u96 96),Z7812,(R Z969 u81 81)⟩,⟨Z2065,Z5704,Z2065,Z2065⟩,⟨(R u127 Z2852 127),Z6408,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4012 u36 36) u100 100),Z7333,(R Z268 u22 22)⟩,⟨Z1295,Z5099,Z1295,Z1295⟩,⟨Z2187,Z5823,Z2187,Z2187⟩,⟨(R u127 Z3051 127),(R Z6596 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,Z4652,(R Z7519 u88 88),Z475⟩,⟨Z1499,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1499,Z1499⟩,⟨Z2364,Z6008,Z2364,Z2364⟩,⟨(R Z3229 u118 118),(R Z6779 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z713,(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7650 u118 118),Z713⟩,⟨Z1911,Z5506,Z1911,Z1911⟩,⟨(R u49 Z2543 49),(R Z6163 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z6949 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,Z7120,(R u65 Z68 65)⟩,⟨(R u86 Z1051 86),(R Z4995 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2109,(R Z5734 u96 96),Z2109,Z2109⟩,⟨(R (R Z2909 u88 88) u118 118),Z6472,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7395 u118 118),(R u79 Z334 79)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨(R u44 Z2245 44),Z5843,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3108,Z6640,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4734 u76 76) u84 84),(R Z7545 u88 88),(R u15 Z518 15)⟩,⟨(R u86 Z1546 86),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2395 u102 102),(R Z6048 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),Z6808,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4867 u36 36) u100 100),Z7690,(R u15 Z734 15)⟩,⟨(R u38 Z1933 38),(R (R Z5537 u90 90) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2622 113),Z6264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,Z6983,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7148,(R u65 Z127 65)⟩,⟨Z1174,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1174,Z1174⟩,⟨(R u44 Z2139 44),(R (R Z5762 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2956 113),(R Z6526 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R (R (R Z4216 u36 36) u84 84) u100 100),Z7445,Z377⟩,⟨Z1402,Z5166,Z1402,Z1402⟩,⟨Z2304,Z5868,Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6700,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4762,Z7577,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5420 u90 90) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u44 Z2465 44),Z6080,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3272 63),Z6844,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4901,(R Z7730 u118 118),(R u79 Z755 79)⟩,⟨Z1990,(R Z5568 u90 90),Z1990,Z1990⟩,⟨(R Z2694 u100 100),Z6311,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,Z7012,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3832,(R Z7293 u88 88),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1235,(R Z5051 u76 76),Z1235,Z1235⟩,⟨Z2155,(R (R Z5778 u36 36) u100 100),Z2155,Z2155⟩,⟨Z3003,Z6556,Z3003,Z3003⟩⟩,⟨⟨Z406,(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7500 u88 88),Z406⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5189,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨Z3200,Z6738,Z3200,Z3200⟩⟩,⟨⟨Z689,Z4811,Z7622,Z689⟩,⟨(R Z1786 u36 36),(R (R Z5466 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2515 49),Z6120,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z6883 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),Z7756,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2027,Z2027⟩,⟨Z2755,(R Z6370 u88 88),Z2755,Z2755⟩,⟨Z3598,Z7071,Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30868 ok30868)
