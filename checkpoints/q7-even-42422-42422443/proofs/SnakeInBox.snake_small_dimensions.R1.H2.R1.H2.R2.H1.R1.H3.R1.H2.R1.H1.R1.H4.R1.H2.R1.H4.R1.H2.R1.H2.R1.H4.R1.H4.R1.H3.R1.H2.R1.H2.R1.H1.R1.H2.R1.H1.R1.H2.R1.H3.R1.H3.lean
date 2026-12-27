import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 828760191729549360) (lf 90117)) (node (lf 26940786663461) (lf 131952335061104) (lf 26940786663461) (lf 26940786663461)) (node (lf 4765294601) (lf 1134999473396580392) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 972878683709046792) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 878304191582781456) (lf 9002956967253887303740) (lf 5033385995)) (node (lf 3288719377) (lf 837748703581650960) (lf 3288719377) (lf 3288719377)) (node (lf 132505178595473) (lf 1080963974181027894) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461525) (lf 909830483788398604) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980732527781374738436) (lf 1135014318951071772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 864791188308672536) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1135039055815180400) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 9002857866071852417044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224602) (lf 981886984287633466) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575901) (lf 7822284264148849655836) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 118760075132988) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 882808885621522468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3539297) (lf 990895278289027120) (lf 1335435)) (node (lf 3959808043) (lf 79172890460176) (lf 3959808043) (lf 3959808043)) (node (lf 14027415749) (lf 8043645202929371578414) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 1062930883167813644) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 1134996725959720976) (lf 1098997069488488516) (lf 13892706443)) (node (lf 7718002739) (lf 954842292282884112) (lf 7718002739) (lf 7718002739)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 765693303332306964) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 107213658980392) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 954876376337989656) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 6375637004) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 91262686642212) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 981891934036115520) (lf 1826977) (lf 1826977)) (node (lf 532543) (lf 1080949679992864796) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 129756869156972) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 1062963868517138468) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 118761215098928) (lf 13221568645)) (node (lf 7315365931) (lf 6862945479326081286160) (lf 7315365931) (lf 7315365931)) (node (lf 61028331806795) (lf 963865985822670894) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242032) (lf 134148203511820) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 82209907429036952849072136) (lf 117658683621400) (lf 9002956974950468698186) (lf 82209907429036952849072136)) (node (lf 4094058517) (lf 756690501989793816) (lf 4094058517) (lf 4094058517)) (node (lf 121510599237843) (lf 954876378753957966) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315739) (lf 6936723450620822208532) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 95668451147822) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 131949449314328) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 105014500835364) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 1062942977795899428) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346521) (lf 1080977173353726030) (lf 4362346521) (lf 4362346521)) (node (lf 141300197728417) (lf 819747499211669544) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443547845) (lf 6567707497755597504520) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 828755793683021866) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3441023) (lf 9002947954557074407474) (lf 1122313)) (node (lf 26941189316623) (lf 783705506442493968) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 8855301946572114755638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846332147) (lf 114354578391052) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966112292) (lf 981877083783626776) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134704470204565) (lf 1080980466855444564) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245789) (lf 118757188304916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 981891933365026870) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 783712105122873372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 860288695038050342) (lf 139103053717661) (lf 139103053717661)) (node (lf 3350935) (lf 882803388063301668) (lf 3350935) (lf 3350935))) (node (node (lf 335909) (lf 1080981571400237142) (lf 335909) (lf 335909)) (node (lf 11953940565910645915652) (lf 8043735271623384268840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131956832239784) (lf 6789149491433807593480) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162439) (lf 7674692304856976687146) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 118759201587248) (lf 286739)) (node (lf 26940786663433) (lf 138549404860536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 8043600166933097791534) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 972885280778911752) (lf 8389533805) (lf 8389533805))) (node (node (lf 909820593553129611) (lf 927848735286345744) (lf 972886384317087812) (lf 909820593553129611)) (node (lf 62125695688721) (lf 7896071233846752313360) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033618231379) (lf 8855392020763685584954) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615636) (lf 945863679390810124) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 954848892909928580) (lf 878304193193394216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 100062001020952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 74773166325768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 7748524305053594992660) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 1080966176089964602) (lf 270359) (lf 270359)) (node (lf 1024061) (lf 864776898415689756) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 1098986074036666436) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1062952873400696868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 936856480001851440) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 6715317483540607893520) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906611403) (lf 9298023799943902789678) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 3221520396) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 95668450738200) (lf 972888583474593862) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 963849491537641488) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995625029) (lf 981890278326222912) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 846758097832935444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619751945) (lf 878301994572759086) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825541145) (lf 963886874261880856) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855819) (lf 115455096930316) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 1062940778772611108) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1080971125838446656) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 1134992876326813724) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 74769206706184) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 120960775323684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 1062964968028782640) (lf 4764803079)) (node (lf 7315267621) (lf 7895963147455695224848) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644900102929465358) (lf 9298140893534214635566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 846770192460890124) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 87970662170760) (lf 13087014936) (lf 1062968273274765392) (lf 87970662170760)) (node (lf 7852154901) (lf 927827290380009496) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206611) (lf 9298140911126400680014) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 7674611227969055965204) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 95668451344430) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 7822176177757792567324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 105015708942372) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 103358119936036) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 1135020368882270286) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 8855274917277769089064) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 747672307484622856) (lf 2023655) (lf 2023655)) (node (lf 3375425) (lf 936842186350526506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751602697) (lf 10939531331) (lf 9002857885863061717048) (lf 2751602697)) (node (lf 91277957943850287122137102) (lf 7084369458605781860368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223439) (lf 8855364996966898057270) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 134148203610124) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 1134999473395925016) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1080981565830070358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139105067049149) (lf 6789203541226405904404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 1080971125167358006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 7600878299267658596380) (lf 4362575931) (lf 4362575931)) (node (lf 794719) (lf 105015708942384) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 1062947375842476068) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120682653817520134) (lf 119859854442586) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9298113868637915480104) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 6936741458422261956616) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 9002857878166480322602) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 882806686598234160) (lf 1204357)) (node (lf 31338833158153) (lf 783705503086870544) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519691862294538) (lf 9297978763947629002798) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 1098997065461956616) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154255887) (lf 981874338628845584) (lf 9002920942854914785348) (lf 3154255887)) (node (lf 4362477585) (lf 864770301345923088) (lf 4362477585) (lf 4362477585)) (node (lf 102158438020456222074355730) (lf 1080966173204283450) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 1062958370958917644) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558702747780) (lf 954855490918711336) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 927847081589604376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376788) (lf 891787499385962504) (lf 14564376788) (lf 14564376788)) (node (lf 1007735) (lf 972891878654083092) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 1135009371618508858) (lf 221199) (lf 221199)) (node (lf 139101174472891) (lf 9298086840443081441308) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1062957271447273508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 1098986069003108400) (lf 4630585349)) (node (lf 3288686629) (lf 7822122127965194256400) (lf 3288686629) (lf 3288686629)) (node (lf 15906611397) (lf 927837188803641390) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 107756703219724) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 102265520603160) (lf 972892981521170502) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 981863891657768976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 1080969471202164800) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 936830091722522644) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 927837191689322542) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 116556286296088) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 134148203995148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 846770192460890148) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 1135014321366990912) (lf 1826959) (lf 1826959)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 828737101985054728) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1099008059235991588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 1062970465587003440) (lf 11208302727)) (node (lf 4093943821) (lf 756683910288834576) (lf 4093943821) (lf 4093943821)) (node (lf 131405666967751) (lf 1080959576134516782) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952557) (lf 118758664650764) (lf 17248952557) (lf 17248952557))) (node (node (lf 936836693155233928) (lf 13087211544) (lf 1098997070428012626) (lf 936836693155233928)) (node (lf 3825508373) (lf 1080949679992307736) (lf 3825508373) (lf 3825508373)) (node (lf 121510599237829) (lf 1135020364117508174) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727329366109) (lf 801722100888240148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 6715398554930970476572) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 108858027065380) (lf 14832853205) (lf 14832853205)) (node (lf 141304157569216) (lf 114354578391076) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 105563922071696) (lf 116561319559252) (lf 105563922071696) (lf 105563922071696)) (node (lf 581699) (lf 8043645199630836695080) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 828737101985251336) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 6936777505910978658346) (lf 3506497) (lf 3506497)))) (node (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 9003074058645175894072) (lf 756683911430455428)) (node (lf 131403384971407) (lf 8855256889685120040976) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412305) (lf 9298113876334496874550) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 882806686598234124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 981891931620196380) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 927837185984806936) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 119854821277786) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224653533) (lf 7674647256766074994708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 1135014320695902262) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 819740900531290140) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 14967046192) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 891813885987192868) (lf 3522833) (lf 3522833))) (node (node (lf 100616656707719) (lf 1135026963804553306) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 8855419032465845207080) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 828737101985349640) (lf 16040960235) (lf 16040960235)) (node (lf 3440975) (lf 972891880130478122) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1062950674377408560) (lf 1204359)) (node (lf 11342766217) (lf 927820693310210064) (lf 11342766217) (lf 11342766217)) (node (lf 15772377291) (lf 837765196256067630) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 828743699054886924) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 8117513256112264724548) (lf 9731956871)) (node (lf 62126769446929) (lf 8855364976076177129488) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 9298086860234290741312) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 134154915053580) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 107213658783784) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 105559559241752) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 990866691188293640) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 990910675210174484) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 954870336271843392) (lf 1319067) (lf 1319067)) (node (lf 138551351550138) (lf 963856088607408156) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 1098989367538040895) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 1062958370958917668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 1098987168514752560) (lf 2483200005)) (node (lf 4093992997) (lf 702640714760290320) (lf 4093992997) (lf 4093992997)) (node (lf 129757137731786) (lf 954858786567913518) (lf 129757137731786) (lf 129757137731786)) (node (lf 8855513644349823500462) (lf 115454224138252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82208726765350394861289480) (lf 113260637044760) (lf 9003002008747719229510) (lf 82208726765350394861289480)) (node (lf 3825623077) (lf 1134986279256850448) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045589) (lf 9298239982621621616704) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 1062930883167944724) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 954870335063883822) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 1135026961187029016) (lf 12886417590) (lf 12886417590)) (node (lf 53332555817045) (lf 860288693830090772) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 936842186350477348) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288176160) (lf 783718702192640040) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2007269) (lf 1062924286097981448) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 6936804525309719674918) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 972880885550907442) (lf 11208417415)) (node (lf 11068532865974057385996) (lf 7084333429808762830864) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 131405532717199) (lf 837769592691966006) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 101158828245004) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 878294296783290396) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 819747494782369816) (lf 7852236837) (lf 7852236837)) (node (lf 119311307415701) (lf 9298140914424935563348) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658288700) (lf 891794094777827348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 927841589735833654) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 7822203199355556839452) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 14967046180) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 129749620228132) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 16175128745) (lf 118756382900232) (lf 16175128745) (lf 16175128745)) (node (lf 3227973) (lf 8707664936990316838954) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92368641532038) (lf 878297594512916496) (lf 972886383780216892) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 7822257235954015617040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965201) (lf 9298140897932261146678) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 1062950674377408524) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893637) (lf 1080971123422527516) (lf 1677893637) (lf 1677893637)) (node (lf 93696104730989123407757334) (lf 95663954444312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 1135026961187274842) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664395965) (lf 7674674278363839266836) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 927848738104918074) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 7600896313666168111132) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 882810542271004722) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 118759604289572) (lf 3424537) (lf 3424537))) (node (node (lf 8486285992611741450374) (lf 10939727968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 92367030583336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 118756382998536) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 990910676686569514) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 846774590507466800) (lf 155653)) (node (lf 31338833174565) (lf 131954482544752) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436399625) (lf 7084369475098456277038) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 972880882732335112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 1098997068951617596) (lf 11476787339)) (node (lf 7583703087) (lf 9297996761853464100880) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 8855301948771138011194) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513980628) (lf 936852081955274764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670547) (lf 783718705078321192) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 927841584031383576) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 14497079391) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 7305793440084505690132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 981891933633462330) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 8043645193033766928412) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 891816085010481188) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3228003) (lf 1062952873400696880) (lf 1597579)) (node (lf 102816082649227) (lf 1134986279256260624) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906513099) (lf 864786792409727022) (lf 15906513099) (lf 15906513099)) (node (lf 7584210991) (lf 1098959680723648524) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 9003002007648207601732) (lf 11745222791)) (node (lf 92487031319406406267060242) (lf 8855391997673941401616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206032956583854226) (lf 963875879816708160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 81367081975828) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 113256140750872) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 105014769303564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 801731996492808228) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 105564055797824) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 1134992876326617116) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 129756868477023) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 1098992666072973348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 990906273405468720) (lf 13221666949)) (node (lf 7315218445) (lf 7084306408210998558736) (lf 7315218445) (lf 7315218445)) (node (lf 61028331806791) (lf 9298122879135705120814) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488510795824) (lf 846767993437601804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82209907429036952849055752) (lf 117660831105048) (lf 1098997069891141706) (lf 82209907429036952849055752)) (node (lf 7852236851) (lf 783712100156669976) (lf 7852236851) (lf 7852236851)) (node (lf 119311307530437) (lf 9298113889528636407886) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315707) (lf 9002758786880050085908) (lf 16846315707) (lf 16846315707))) (node (node (lf 85232590957988797898440714) (lf 107214061436974) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064487979) (lf 6420223628153316507676) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 105014769303588) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 1098971775351734308) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830169) (lf 113260637388878) (lf 6509830169) (lf 6509830169)) (node (lf 869299194305118368) (lf 9297978760649094119464) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 972858892499451912) (lf 7986798663) (lf 7986798663)) (node (lf 3473723) (lf 846770192460939306) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 1098997068280528946) (lf 13745036271623)) (node (lf 25841409253391) (lf 8855220860888101011472) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 864791192066850870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 14495907852) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950966112276) (lf 92365419511832) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406084) (lf 9298239993616737894484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245757) (lf 990873288056373268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 100066497658934) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 9297942725255005323292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 1098983323579875366) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 891810587452260388) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 117658683899990) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 954855486422417448) (lf 15369674949) (lf 15369674949)) (node (lf 15436906664) (lf 7748380183268449107976) (lf 15436906664) (lf 15436906664)) (node (lf 3457353) (lf 972880885014036522) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1062947375842476080) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 138551552344184) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081278475) (lf 819750796135940142) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389501029) (lf 972886380290555912) (lf 8389501029) (lf 8389501029))) (node (node (lf 1946296333) (lf 954870333050617872) (lf 8117459212916736180292) (lf 1946296333)) (node (lf 4362477609) (lf 8043645186436697161744) (lf 4362477609) (lf 4362477609)) (node (lf 102158438020456222141603906) (lf 981886979791339578) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 118760409694220) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747794) (lf 864783498371137576) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 1080963973643681816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 747672311309844488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 972886381095862292) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1080971125435793466) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 9298023790048298139676) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1098981670956531748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3285391) (lf 945863679390810160) (lf 872488965)) (node (lf 1053937981793255562) (lf 6862891436130552741904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832771269) (lf 7822347324439237607470) (lf 14832771269) (lf 14832771269)) (node (lf 16175194319) (lf 97859890610188) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 107214061027352) (lf 9002920943954426413126) (lf 1187857)) (node (lf 133603213598867) (lf 963849493148254224) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 8855419045659984740416) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693419988264583224) (lf 882786895388770324) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 31337759285257) (lf 837765199141748782) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 981901273039798296) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 14497079308) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 93461709930532) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 105564055994432) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 6862972514117985091624) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 765686706262343688) (lf 7852630117) (lf 7852630117)) (node (lf 3391797) (lf 129756868476964) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 1098993765584617520) (lf 4765048839)) (node (lf 4094042125) (lf 8043537100045640073232) (lf 4094042125) (lf 4094042125)) (node (lf 100949364644900102929432590) (lf 1080959575597514798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194349) (lf 882798990016725004) (lf 16175194349) (lf 16175194349))) (node (node (lf 936836693155233928) (lf 131952334995480) (lf 1098997070293794896) (lf 936836693155233928)) (node (lf 4094107685) (lf 954848888546885656) (lf 4094107685) (lf 4094107685)) (node (lf 121510330785941) (lf 1080977167783559246) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298289549712696230074) (lf 972870987932844052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 107214061633582) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 756690505747988508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 107764957872164) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 107756703318052) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813393) (lf 963886881576763476) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 837761897721184296) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892551) (lf 765686706262540296) (lf 1892551) (lf 1892551)) (node (lf 3408193) (lf 118758664699946) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751668233) (lf 89619861536784) (lf 9002947957855609290808) (lf 2751668233)) (node (lf 91277957943849737030778894) (lf 7822239221555506102288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 927841586850152502) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 846774590507466764) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 954870333855924252) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 819750793317302296) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1135024762163822678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 6936777493816350752788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 100066497855542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 7822239228152575868956) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 103360468844592) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 1098976173398310948) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 1080983768276009050) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839118407) (lf 963862685677174824) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 7674611221371986198536) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 8707746001783609655338) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 891813885987192880) (lf 1335429)) (node (lf 31339370061833) (lf 819734300642705424) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698537163) (lf 7084387489496965791790) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 81366276538380) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 972891881875308612) (lf 5301739535)) (node (lf 7583834161) (lf 9298023783451228373008) (lf 7583834161) (lf 7583834161)) (node (lf 120410953392339) (lf 927847082797678656) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147495) (lf 118761215098892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 954868679756480536) (lf 1515577) (lf 1515577)) (node (lf 14564376788) (lf 945830694914506760) (lf 14564376788) (lf 14564376788)) (node (lf 1007727) (lf 9002947938064399990804) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 1135014320964337722) (lf 188431) (lf 188431)) (node (lf 139100906021021) (lf 954848889352650780) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1098987168514752575) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1098986069003108388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 936857579513495600) (lf 1409392645)) (node (lf 4094042155) (lf 8043483056850111528976) (lf 4094042155) (lf 4094042155)) (node (lf 1062970472298791108) (lf 9298086850338686091310) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040911055) (lf 108856349065228) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 107214866432024) (lf 9002956972751445442630) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 9298140877041540218896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 105561170116672) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 945837291111481364) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 927848737299611694) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 1135023662652096536) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 105013292859412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 882798990016725028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 954876383787122766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738222010417) (lf 8043564134837543878696) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 846751500762972168) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 828753594659766310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 1099008059235991600) (lf 13355786375)) (node (lf 7315365925) (lf 9297915697060171284496) (lf 7315365925) (lf 7315365925)) (node (lf 131405666967695) (lf 9298239972726016966702) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177937) (lf 1062942977795899404) (lf 16175177937) (lf 16175177937))) (node (node (lf 114359947894920) (lf 138549404860440) (lf 1062970472834891868) (lf 114359947894920)) (node (lf 7852204069) (lf 85769960259608) (lf 7852204069) (lf 7852204069)) (node (lf 134705007239381) (lf 963886874932985940) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329366077) (lf 828743699055116308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 6862972507520915324956) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 115455096930340) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 115454224236580) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1080980469741125716) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 864783493874843688) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 846751500763168776) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 7453286339975785627690) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 756694357259911184) (lf 972885284268572732) (lf 79174032212100)) (node (lf 131403384938639) (lf 819734305072136208) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 8855401025763917086774) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 891813885987192844) (lf 2007157) (lf 2007157))) (node (node (lf 1946329107) (lf 89620667432988) (lf 1946329107) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 954858784151683096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1135026961187078234) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224653501) (lf 972875385979420692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730843) (lf 864793393975787578) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107771) (lf 8855256896282189807644) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 129755190755376) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 909828284765110308) (lf 3326229) (lf 3326229))) (node (node (lf 100617059360903) (lf 1135026965952036954) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211393151111) (lf 981877085797302312) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 882780298319101960) (lf 16846266603) (lf 16846266603)) (node (lf 3457359) (lf 8707800044979138199594) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1098979471933243440) (lf 1335431)) (node (lf 12416524425) (lf 954842291477086224) (lf 12416524425) (lf 12416524425)) (node (lf 14698504331) (lf 7600923345159537033262) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 846758097832804364) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 9002956971651933814852) (lf 11745239183)) (node (lf 1466419) (lf 927820696129224720) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 954868680561950784) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 1062970465587003404) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1080956280485314600) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 1080969471201902616) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1062924286098661384) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1062968269248233492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 963875884313002048) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 8855401011470265925660) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 118761349439570) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 1098987168514752548) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 936859778536783920) (lf 4630683653)) (node (lf 2885984269) (lf 9297861653864642740240) (lf 2885984269) (lf 2885984269)) (node (lf 129757137682628) (lf 9298113871936450363438) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974385) (lf 14495809548) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 113262784528408) (lf 9003074066341757288518) (lf 82209907356971112272592904)) (node (lf 3825623061) (lf 1080943083460100112) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 1135012667536113728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 1098959680723779604) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 3959660571) (lf 3959660571)) (node (lf 12416630952) (lf 131948912312344) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057755) (lf 891794096455729172) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 945849385739436068) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 113260637192270) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268019740704) (lf 9297942731852075089960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876165) (lf 1098953083653816328) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 972878685722312742) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 9002857882564526833714) (lf 13355901063)) (node (lf 11068532865973654683660) (lf 7600842263873569800208) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 131405532684431) (lf 7600923349557583544374) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 103358119936012) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 783715955829489692) (lf 5570453523) (lf 5570453523)) (node (lf 7852236821) (lf 864783491727163416) (lf 7852236821) (lf 7852236821)) (node (lf 134704738771093) (lf 1080980466318442580) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672121417788) (lf 909808493555744788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 927848737836482614) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001260044443) (lf 8043564128240474112028) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 129749620613156) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 134148203610148) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 927833888658145320) (lf 1663171) (lf 1663171)) (node (lf 16175112361) (lf 1062924286098178056) (lf 16175112361) (lf 16175112361)) (node (lf 3260741) (lf 9002812842170206535722) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92368641532036) (lf 819744752043212816) (lf 8707755018878469062716) (lf 92368641532036)) (node (lf 1071961176664227982) (lf 8043618164838932889616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 1080963973644025910) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131093) (lf 1098979471933243404) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704458261) (lf 89620667629596) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 1080959575597105176) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 131949449314400) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 8117396136133673811988) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 954865386523361338) (lf 121508719730837) (lf 121508719730837)) (node (lf 532541) (lf 837755299040804892) (lf 532541) (lf 532541)) (node (lf 12987084341976450695200) (lf 118760075051058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 990893079265738788) (lf 3473689) (lf 3473689))) (node (node (lf 8486322021408760414342) (lf 13087211616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 1134999473396383784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1062924286098276360) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 1062968270724628522) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 882803388063301680) (lf 286725)) (node (lf 22542605918217) (lf 1135039058432458864) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383241) (lf 7600878309163263246382) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 9003074060844199149628) (lf 11476885643)) (node (lf 35737416622097) (lf 7600923328666862616592) (lf 35737416622097) (lf 35737416622097)) (node (lf 131955422773392) (lf 927843784262795322) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554908754148) (lf 118759872757772) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 117108525670533) (lf 878297596123529256) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 954863182198259736) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 666607518017028104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 972885281584218132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 990895282853224596) (lf 102265520914490) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311901) (lf 864776896805077020) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 118760409915460) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 936852081955274788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3260771) (lf 1098981670956531760) (lf 1335443)) (node (lf 129205167055019) (lf 6198808649475800924176) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832722117) (lf 8855301942174068244526) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 91262015537164) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 107212852920344) (lf 9003074065242245660740) (lf 13892706439)) (node (lf 102816619585683) (lf 954842293893496848) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 8855401031261475225664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 801722100888141844) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429905047) (lf 1135014319756378152) (lf 14429905047) (lf 14429905047)) (node (lf 4362543129) (lf 113257751363608) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 12818186252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 828753594659684388) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 107215269396544) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 1080949680529866780) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 134154915668084) (lf 1597603) (lf 1597603)) (node (lf 3506479) (lf 118761349333028) (lf 3506479) (lf 3506479)))) (node (node (node (lf 107762072748165) (lf 3473785) (lf 1062963868517138480) (lf 107762072748165)) (node (lf 4094042149) (lf 7600815242275805528080) (lf 4094042149) (lf 4094042149)) (node (lf 61028197556295) (lf 981880382721572910) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 93461709930508) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697059465) (lf 119859854393368) (lf 9003002010946742485066) (lf 114908697059465)) (node (lf 3422855189) (lf 819740897712504856) (lf 3422855189) (lf 3422855189)) (node (lf 134704738771155) (lf 963883576398102606) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846250203) (lf 6567806583544469602324) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1080959579020197934) (lf 10537361555) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 6862945485923151052828) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057749) (lf 12818186276) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 97859890708516) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 113262784872526) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151800) (lf 7822257249148155150376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 882798990016774186) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 8707854092572713254962) (lf 22541666230281)) (node (lf 91276186993368266130636814) (lf 783705508053106704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 120952453464076) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950965997588) (lf 1080956277062172696) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8117540287063797563540) (lf 1135023662652391508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139105067180253) (lf 1062930883168043028) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 107214598307894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 6863008536317934354460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 105014769352746) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326221) (lf 936846584397053988) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 8855392010868080934952) (lf 14295801989) (lf 14295801989)) (node (lf 16108011688) (lf 972868788104249352) (lf 16108011688) (lf 16108011688)) (node (lf 3162443) (lf 8117414162626811232298) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1098976173398310960) (lf 1106053)) (node (lf 31339370061861) (lf 702640708586242064) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328519692063694914) (lf 8855256906177794457646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 972891877848776712) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 963859940119330832) (lf 9002902928456405270596) (lf 9887580933094851559428)) (node (lf 3288670225) (lf 864770299735310352) (lf 3288670225) (lf 3288670225)) (node (lf 102158438002440724053245970) (lf 1080966172667281466) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908639444) (lf 1062957271447273484) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 116558232961156) (lf 878307491728326696) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 100063611633688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 765686709819359240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 102265521111098) (lf 778273) (lf 778273)) (node (lf 8389107741) (lf 7822347314543632957468) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 118760544919622) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 936856480001851428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 118760409694256) (lf 1409359877)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906513093) (lf 927837187193028654) (lf 15906513093) (lf 15906513093)) (node (lf 16175194287) (lf 101158828146700) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854093) (lf 100066497314840) (lf 972891882009526342) (lf 26939175854093)) (node (lf 837769598262853778) (lf 981863890047156240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 981890279936835648) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756623416) (lf 891794094777729044) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 84626873552489231146975240) (lf 864786796906020910) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 116554675683352) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 14496292876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 801734195516096548) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 107215269593152) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 7084333443002902364200) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 74770012012552) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 134154915053604) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 129756868476976) (lf 9597689991)) (node (lf 7315365937) (lf 756683908678221840) (lf 7315365937) (lf 7315365937)) (node (lf 100949364644899552838074382) (lf 95665565466670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107217) (lf 891806189405683724) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114358941237384) (lf 131954482479128) (lf 9003074071839315427408) (lf 114358941237384)) (node (lf 4094107669) (lf 981870486713761816) (lf 4094107669) (lf 4094107669)) (node (lf 134704470319301) (lf 113257751511118) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 8707628896098669903892) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 8855193845887406506012) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861204) (lf 107758515421220) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050817) (lf 108856349163556) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 981901280086278228) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 9297996775047603634216) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 74770012209160) (lf 1892519) (lf 1892519)) (node (lf 3440961) (lf 1062942977795948586) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 107212047581200) (lf 1062968271664152632) (lf 92918464454791)) (node (lf 96218744414351) (lf 8043600150440423374864) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 954863183003811894) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1062947375842476044) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 837765192095219736) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 1080981566367072342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719069) (lf 7231925398996240449556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 107214598504502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 7896026204447548293148) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 107758515421232) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 846777889042399268) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 1080983770423492698) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912860231) (lf 8855401018067335692328) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 8707628889501600137224) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 8707755008982864412714) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 936849882931986480) (lf 1597573)) (node (lf 101716168335497) (lf 837748699420622864) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772278987) (lf 837765194645454894) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 765693303332175884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 89619862126608) (lf 9002947964452679057476) (lf 5301985295)) (node (lf 7583703057) (lf 8043708236831480463376) (lf 7583703057) (lf 7583703057)) (node (lf 133605092925651) (lf 8855365002464456196160) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 1062963868517138444) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 981891932425502760) (lf 1677910035) (lf 1677910035)) (node (lf 4362543159) (lf 963875879145439256) (lf 4362543159) (lf 4362543159)) (node (lf 1777878) (lf 118760074706952) (lf 1777878) (lf 1777878)) (node (lf 1007711) (lf 972892978165727252) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 927847087293972544) (lf 778263) (lf 778263)) (node (lf 139101174472861) (lf 8855392004271011168284) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 1098987173548294214) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 936857579513495588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 118760543928368) (lf 2483134469)) (node (lf 3288686605) (lf 702640713149677584) (lf 3288686605) (lf 3288686605)) (node (lf 120960239354052) (lf 954858784957300782) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040911023) (lf 111055640756236) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 105564055535640) (lf 990910678565617734) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 1080943082923098128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 1135012667535917120) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 118757188206612) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 954858784151683107) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719529) (lf 1135024762163740696) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 891806189405683748) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 963883580894396494) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 783718700582027304) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 882780298318807048) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 118758396264486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 6936804531906789441586) (lf 11208351879)) (node (lf 7315169293) (lf 6715398548333900709904) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717255) (lf 1135002771931463726) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952529) (lf 1098971775351734284) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812111379) (lf 138551552344088) (lf 1098999269853921372) (lf 1812111379)) (node (lf 7852204053) (lf 1134992876326060056) (lf 7852204053) (lf 7852204053)) (node (lf 121510599237781) (lf 981901273442500692) (lf 121510599237781) (lf 121510599237781)) (node (lf 114852675792889672658419804) (lf 846758097833033748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 7084333436405832597532) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 14497079332) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 14495907876) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 909801896485879816) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 7748434245155675324458) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 878294295977984016) (lf 8707746011679214305340) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 9297978747454954586128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096337) (lf 981884780768084022) (lf 7584096337) (lf 7584096337)) (node (lf 8389566579) (lf 936849882931986444) (lf 8389566579) (lf 8389566579))) (node (node (lf 1946361877) (lf 107212853477404) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855654) (lf 963865983540641816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 1080983765390327898) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224522429) (lf 9002812830075578630164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638229) (lf 878307492936286266) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124061) (lf 819740902141902876) (lf 4094124061) (lf 4094124061)) (node (lf 1827023) (lf 134148203995184) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 936849882931986468) (lf 3375385) (lf 3375385))) (node (node (lf 6715398561535624495238) (lf 131952334995552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 9298140890235679752232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 891787497708060680) (lf 15906726091) (lf 15906726091)) (node (lf 3490127) (lf 9002947950159027896362) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 936852081955274800) (lf 1597575)) (node (lf 101166412513416) (lf 79171279847440) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 7822284274044454305838) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 936830091722391564) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892722831) (lf 89619862323216) (lf 990910678431400004) (lf 13892722831)) (node (lf 3959873587) (lf 9298086833846011674640) (lf 3959873587) (lf 3959873587)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 1099008059235991564) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1080971124227833896) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 105561169854488) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 1098983321566609416) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 1098997066267262996) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 981870487116922908) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 1062964968028889170) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 118760812396580) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 1098989367538040880) (lf 4630814725)) (node (lf 7315218469) (lf 6420223621556246741008) (lf 7315218469) (lf 7315218469)) (node (lf 129757137731780) (lf 963865984212058158) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129722499121) (lf 120952453365772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429028706310520840) (lf 116559171977240) (lf 9002947967751213940810) (lf 82209907429028706310520840)) (node (lf 7852204083) (lf 9298239956233342550032) (lf 7852204083) (lf 7852204083)) (node (lf 12544308438262509879316) (lf 954876377143345230) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 747678905225494548) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 981880387217866798) (lf 6107144219) (lf 6107144219)) (node (lf 105565532897448) (lf 8053850136) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555816989) (lf 118760074805268) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 118758664650788) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 113262784675918) (lf 6509830173) (lf 6509830173)) (node (lf 106115557171361) (lf 7084369471799921393704) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 666607514057605128) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 9002947947960004640806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 8043645207327418089526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 107756703318028) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 927833887449874456) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206597) (lf 116556286394452) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792886373586534460) (lf 936830091722620948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 954870335600754742) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 783712103512260636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353237) (lf 134148203995172) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 828760191729549348) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 117658683703382) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 927833890268758056) (lf 1728707) (lf 1728707)) (node (lf 16108011748) (lf 1098953083654012936) (lf 16108011748) (lf 16108011748)) (node (lf 3293509) (lf 6936804527508742930474) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 878301992559493136) (lf 9002902924058358759484) (lf 1138699)) (node (lf 3288719401) (lf 837748701971038224) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 100063611977782) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 882808885621522444) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329093) (lf 107212853674012) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957911) (lf 95665565057048) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1135039055815114848) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 9002839851673342902292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846764701413228692) (lf 954870335869190202) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362575901) (lf 8855274910680699322396) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095471648) (lf 118759201955890) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490073) (lf 1062950674377408548) (lf 3490073) (lf 3490073))) (node (node (lf 8486322024707295297670) (lf 138549404860512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1080956277599633448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1098953083654111240) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 1098997067743658026) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 936846584397054000) (lf 155659)) (node (lf 31339370061863) (lf 1135039060579942512) (lf 31339370061863) (lf 31339370061863)) (node (lf 180325276237892) (lf 7822239238048180518958) (lf 180325276237892) (lf 180325276237892)) (node (lf 8389501035) (lf 9002857859474782650376) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 927831143100301328) (lf 7748524331441874059332) (lf 13624500363)) (node (lf 62126769446959) (lf 7822284257551779889168) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 954865382027067450) (lf 1728595) (lf 1728595)) (node (lf 138554908754132) (lf 1062952873400696844) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85771907383428) (lf 837761900606865448) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 981884780365135896) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 105012487553032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872510601273245884) (lf 9002893894868871446548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270363) (lf 107214866743354) (lf 270363) (lf 270363)) (node (lf 499741) (lf 8855301932278463594524) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 1062957271447494724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 118759872757796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3309923) (lf 891820483057057840) (lf 1597587)) (node (lf 837765199679471754) (lf 6420169578360718196752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906463941) (lf 864786794020339758) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 93461307228172) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 107213658325016) (lf 7748542346939895201862) (lf 13892968591)) (node (lf 133603213631667) (lf 9298113855443775946768) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 9298122889031309770816) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 828743699055018004) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120705081) (lf 1135020364117164056) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439131) (lf 107758515421196) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 118758396182564) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 666607512983797768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 1062964968028782628) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 1098992666072973360) (lf 2617319431)) (node (lf 3288637453) (lf 7822176171160722800656) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644900102929465414) (lf 8855419035764380090414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132323012656) (lf 828755793682972684) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114909770817673) (lf 10939531288) (lf 9003074068540780544074) (lf 114909770817673)) (node (lf 7852154917) (lf 864776894657298456) (lf 7852154917) (lf 7852154917)) (node (lf 119311307530389) (lf 981897974907617358) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846250171) (lf 6936741465019331723284) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 1080971124630487086) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 7084306414808068325404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 105015306240036) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 101158828245028) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 1135020366734786638) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 837761896110571560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958119) (lf 9002677715489687502856) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 891806189405732906) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1677860873) (lf 89619861889040) (lf 9003001997752602951730) (lf 1677860873)) (node (lf 91277957943850287122169870) (lf 9297942718657935556624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 927841585239539766) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 129749620228108) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 92367030124568) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 981902372954128470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139105067180221) (lf 1098959680723877908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 1080963977066709046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 7084369465202851627036) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 860288695306485802) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 118759201587236) (lf 3375377) (lf 3375377))) (node (node (lf 88859811084653856798556166) (lf 119857706958938) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 954855488033030184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16107995304) (lf 765686706665242632) (lf 16107995304) (lf 16107995304)) (node (lf 3244363) (lf 8707709972986590625834) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 846777889042399280) (lf 1138821)) (node (lf 26940786647049) (lf 756683904919994384) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 819750797746552878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1062968268442927112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 963877532305375248) (lf 8117477227315245695044) (lf 1171471)) (node (lf 7583703081) (lf 8855301925681393827856) (lf 7583703081) (lf 7583703081)) (node (lf 102158438020455122562727954) (lf 1135009369001033786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 118760543928332) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 927848736896958504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 954865381221548056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376788) (lf 74773166424072) (lf 14564376788) (lf 14564376788)) (node (lf 1056863) (lf 9002920916466635718676) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 107214866939962) (lf 221207) (lf 221207)) (node (lf 106115557187741) (lf 927827291588378652) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 118760544133190) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 118760409694244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 1062957271447273520) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 7600761199080276983824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611409) (lf 8855364992568851546158) (lf 15906611409) (lf 15906611409)) (node (lf 16040943823) (lf 103358119837708) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 107214597963800) (lf 9002947965552190685254) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 8855419019271705673744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 9298140903429819285568) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756607032) (lf 909808493555646484) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10330320810210796666888) (lf 878307492130979886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524816023593) (lf 1080980466318344216) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 14967046156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 828755793682972708) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1135012670153392192) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 7600842277067709333544) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 801715503818178568) (lf 7315693605) (lf 7315693605)) (node (lf 3506485) (lf 1062970465587003428) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 134154915053616) (lf 10134560903)) (node (lf 7315267597) (lf 8855193839290336739344) (lf 7315267597) (lf 7315267597)) (node (lf 114912858300615) (lf 1135002771931267118) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 936842186350477324) (lf 16175194321) (lf 16175194321))) (node (node (lf 114359947894926) (lf 10939727896) (lf 990910679370924114) (lf 114359947894926)) (node (lf 7852236857) (lf 85768349646872) (lf 7852236857) (lf 7852236857)) (node (lf 117112149942421) (lf 1135020364117311566) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727732019261) (lf 9002776801278559600660) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 1135014320159031342) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 756690507358601244) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043740) (lf 108864469516324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952513) (lf 111055640854564) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329809) (lf 116559172075604) (lf 12953329809) (lf 12953329809)) (node (lf 565315) (lf 7600923341861002149928) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 801715503818375176) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 1098971775351783466) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454789) (lf 734172510832263184) (lf 9003002001051137835064) (lf 92918464454789)) (node (lf 131403384971431) (lf 819734303461523472) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 8855392018564662329398) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 846777889042399244) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 864786790262095896) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1080983764853325914) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 7305712375291212873748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499771) (lf 8043600157037493141532) (lf 499771) (lf 499771)) (node (lf 778319) (lf 14496292912) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 882806686598234148) (lf 3490065) (lf 3490065))) (node (node (lf 127005338443943) (lf 119859854639194) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 963862687287787560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 9002920928561263624234) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 118759604289584) (lf 1138823)) (node (lf 12416524455) (lf 864770297587499024) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 8855274920576303972398) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 81367081844748) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 107212048171024) (lf 972892981386952772) (lf 9731956875)) (node (lf 62125695639569) (lf 927820694518611984) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211795902611) (lf 927847084408291392) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 129756868476940) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 92369916264488) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 981890277923356696) (lf 3825655849) (lf 3825655849)) (node (lf 1777876) (lf 118756383383560) (lf 1777876) (lf 1777876)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 105565801365660) (lf 954848890963263516) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 118760812568650) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 118760543928356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 1062958370958917680) (lf 4630618117)) (node (lf 7315267627) (lf 8855139796094808195088) (lf 7315267627) (lf 7315267627)) (node (lf 129756332376260) (lf 8855392014166615818286) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040714415) (lf 114354578292748) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398537) (lf 107215269134360) (lf 1062968272603676742) (lf 44533509398537)) (node (lf 4094107699) (lf 79172891050000) (lf 4094107699) (lf 4094107699)) (node (lf 51132995510293) (lf 1080969471739166784) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 990873288056274964) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345582600) (lf 954858784151855150) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105565532897448) (lf 119853210615832) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810525) (lf 860285395295158292) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 909820588183601188) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 8855220874082240544808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 118756382703624) (lf 1941733) (lf 1941733)) (node (lf 3473719) (lf 1098969576328527910) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 9002839868166017318962) (lf 13355835527)) (node (lf 7315365901) (lf 6862972500923845558288) (lf 7315365901) (lf 7315365901)) (node (lf 113813078204559) (lf 7822257256844736544822) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837136) (lf 97859890708492) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422724115) (lf 756694358065217564) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 783718697226534936) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771141) (lf 8855419056655101018196) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419772) (lf 882786895388868628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 878307492667850806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 7600842270470639566876) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 14496292900) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 120952453464100) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 116561319755860) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 864783495485456424) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 936823494652755976) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 8117369126630537445418) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368171745412) (lf 783715955024183312) (lf 9002893916859104002108) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 7084387473004291375120) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223377) (lf 8855419040162426601526) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867093) (lf 118759604289548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 981880382318559256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9298239996915272777818) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527037) (lf 6936804515414115024916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506840682645) (lf 927843788759089210) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107771) (lf 9297978754052024352796) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695248) (lf 860288695843356722) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408153) (lf 945857082320945188) (lf 3408153) (lf 3408153))) (node (node (lf 8486322024707362447522) (lf 131954482479200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 1080956277062631464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 936823494652854280) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 9002956957358282653738) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 118759872757808) (lf 1204363)) (node (lf 1400875) (lf 1080943082922508304) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 7896071250339426730030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 118757188075532) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 107212048367632) (lf 1062968272469459012) (lf 11745222795)) (node (lf 3959840787) (lf 8043735258429244735504) (lf 3959840787) (lf 3959840787)) (node (lf 133605092909203) (lf 954868682172563520) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 747678904554389524) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 92369916461096) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 1135012667535654936) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 12818087948) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 9003074038853966594068) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1564833) (lf 1564833)) (node (lf 138551351550108) (lf 8855419025868775440412) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925283) (lf 120960775348316) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 118761215098916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 945870276460675120) (lf 10000343173)) (node (lf 4093992973) (lf 6715371526736136437776) (lf 4093992973) (lf 4093992973)) (node (lf 44535523139655) (lf 8855401021365870575662) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 129749620129804) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 82209907429036952849072140) (lf 116561319460888) (lf 8117513259410799607882) (lf 82209907429036952849072140)) (node (lf 4094058533) (lf 1134986279257047056) (lf 4094058533) (lf 4094058533)) (node (lf 12544308438262509764628) (lf 8855392031758801862734) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980598971) (lf 6567788569145960087572) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644171) (lf 981891932828155950) (lf 3959644171) (lf 3959644171)) (node (lf 12886417576) (lf 138546787385368) (lf 12886417576) (lf 12886417576)) (node (lf 68725718605909) (lf 118757188689940) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 990885382684229668) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 141300197728441) (lf 8855256902879259574312) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 666607514862911496) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 801734195516145706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 9002902918560800620594) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 8043564121643404345360) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 864791190456238134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 111055640854540) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172407341076) (lf 954855485616750616) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 121510330671253) (lf 1135023662652194900) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067245805) (lf 945837291111579668) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8855220867485170778140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 860285396503117862) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 846774590507466788) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 117660831187030) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9298086847040151207976) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 747672308155727880) (lf 131956832239784) (lf 131956832239784)) (node (lf 3342661) (lf 9002839863767970807850) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 837759150552727568) (lf 972891881338437692) (lf 5033271307)) (node (lf 4362477615) (lf 8855274904083629555728) (lf 4362477615) (lf 4362477615)) (node (lf 14027448465) (lf 1135007169977778230) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 891816085010481164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704491029) (lf 1134996726765027356) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669491) (lf 1135002771930857496) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 138546787582048) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 8707709960891962720276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990879889489084564) (lf 963872585778118714) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389140541) (lf 7600923335263932383260) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450596896) (lf 882810542673657912) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244315) (lf 1098979471933243428) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 138551552344160) (lf 1384489) (lf 1384489)) (node (lf 5436399685) (lf 9298239969427482083368) (lf 5436399685) (lf 5436399685)) (node (lf 16846250155) (lf 9002812823478508863496) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 9003001993354556440618) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p31667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3e1d6830e86230eb4188436587560d921afc3ab06bd0d761d5835c83f7076c0fd41f783b607da0fec1db03f908b60ee822c855b077c15642b183be0ac2252c3dd094907d60ed81f487f70f641fd450d8ae61432285c5730a1514262b9850886130eb4184430d875a0c3287bc3ab21ed0ad60ef82b4855f077c15742b383be0aca117c1dd045d0fe61ec83f887eb0f641fa43f787b20fda251c3dd094514162b985048a0f15cc28343c587520f121e3c3a9078d0f0e1d483c2a1f318ac87c45358ae214d2298c5710a6114be2b8852e8a6715c4299517b83ba45ea2d2c5a5233145660e69158a23b15cc88e513183be44c2893c3ad224d1c1e0ed8706a39b16e434251cb81a201540fc51c98262471e40c877990861de205cc1b9011602e40c88164a38b038c087478f8f1e065a8e1c5950d09201e40f88068f6b210c3da51c1839a0f228dfc60f0c2a169a139c73304e606ca8dec0a3013e00a28ddc597003a07e2810c5690e9215ea0aecee3204205747325097851a0a3c5474f159e2a12cc2578f049e2b3c5425d9096a3730ebc04d90e6a36f1d042b691ad09122024405885d10a22054401857b031213ca8dac5b70bc546ce3a08547234646c60de91af904205a43c5c7d50f1546760e4919ca35b050435b84890a4546ae35f835e8aff15a42bf43e780820f9a8d4c5cd0bc5469e31486270b4d469640c8841908621028d1c569037a151c2bd51a18b9a177a840c71f0e4a1bf283bcf01210212c483b504ba0623b9c258904aa33f24844688065113d44d63a59135231e169a8cec5690e9215ec89e83b8a3370f6c30085a6a333165c00e81fa86c30eac1b0519781c6128a8cac015003a01c28c9d18f232301440fd518f8baa1744399518d849a095c71444a187ba038c250518b8d7e0d8289ac74b226946263a683c6a30f0f742505095861e048403b503d87b2172c1fc5039a07240f421f9046a11b4234848843f212946160ed85cd03ed460e0488268a303072c1c9856322f90d8e1d58362a2ff0eac35f8362a2fb05240c0517b8c02021c11651798e6e19e436c427b875e09ea8bbc3a9039a0f0a8bac27722e718d431885a6a2e345c46f880b31cb145c605a80b71b6145be39c86d8a2db00dc8b5c5ad07c11f7640987dca2d316f437b8684a2cf1be426986868ee71f1c3b950fb8bae43ea8b2c0ff02d1458e3a68702a2c3206c8afc8351066191a8aec623074e0a240488266905f213c428882ea2b7026c0675159872a455e3a683c8a2ab188c3048644a2a71cf41db51518ad21d1423d857ca14b073c1e44f8d8b6e3e42069cf4b0c7a3e32066c0d3033a03322d9c09d019516be8a885b30b5e42928a8cf910b563e4a8a7c0ed09490bde1d282f6a2770e8489d43fd87b2015c05383fca29b0bec87d42a980520474154830ca2971f243cfc85d0f3d452640b914790a21e0a35cc6bb0d72169a8a2c1cf013603428a1c5f90c7107e60ed81f8a1f7076c87d43cb87520f2a8a0c5b90bbd11862ba80a708c144fe36084990a6144f63e8881d903e207289dc1c9077544e635b8141069144de1d586c7226b189c39951338ae20eac3648732a26319bc07682b0a25f026c0c2c1cf0191060e0c18199030944963168656a0db3de42db912520d944b635f8732a2571d2c37e5129900221743ba482986a606ca3ecc7d9107620a2893c6a3024a0c32892c2551ced448e00b800f00e516c62d8803b09760f82890c6510c961cca88fc66d0d920aca88ec6a3024a142288dc1bd032e15ec3c6885d1029446609a86ad222f1df440f8846a22b136c085511388fa44463158656a21f06740cd827b0e560c3a873c62d04f5044635e853082170444008810a80f701ec12482471b7101ee6d4824f1bb501e603d800d00f11c1e2e68217060201640fd40df820e037606f80dd0365118631b846084f30ebc13c47058e0a1c7438347fb83be439a3ccc57508c11d863b087988fcb1c6c323885b10ba20b23f0c84b0fc91d563aa87e08eb71d6c3fd47a78eb61e9a886c7e710761fe23f5c5b90b763e4a13ac3af04e91d7e3af87eaa217136488351098b7638c2883c3d707cd4416061910390361db641a876ca203047c0918028823b048408e802887930ea41e450ff8d7a052c29850fd8b6e195a87dc05d03f543e62b8847d0826118287bc38f039a0f2287ac7bd10ba21321dcc3a1077143ce07082b08d1b01b403780288173022c05c46878d1a16343434c6398c60c9c18a83231781318e8798c63062e2f5a879c31b06562ef2580d0f321ea0cb418d8b00a1eb43cc6318319163943ce1938315064a2c32878ce531c8a09547e64e538492091c1188e52a1df38a47ac82431e5543b67d58f55049e38ea875cfb11eb6093c72050e984aa092473450e781c2199415850e5833a06940c050e185f60ce282bc1db0b2a0a9c0fe42b7856e43848728f8b0572416a15bd057059e0adc1658f6aa1c7438c16782cb1eb51c8e391871d02920d82872c2bd05a63d7a86ed0dd13522214144892ea1bb43744a38285113543868709057a0ae0b0c16c8f5ca0af3dfc15f9056a1c73d1c16c901aa1c33db482a82c720d1437e192832711a14376143829910f1436e02a8059036500d686d8035005600bc7094035a1b636f401a8da6a1b700b401980391b514366120824d04a63caa86bc1c9076d) (ReplayFast.packedGroup 6 0x11ec39d9151235a206c38990d68f0715243c152a1834a14ca94ec1eb04ee09d4395929ca53f07ac13d929d83560c3a94dc4932239475e2eb805d07f51f7e05391d68ecb1d943ef52998c6e121294bc31924a54a56043822aa4ef0eac93b5293807e45d40145291a326473a947c1a501a14a363008798a4231af490851f1839247c2945c03f2513038408648598456089c3008858a50f03dc0b352859016205a941c093017d4a06310809322a90a9633f91a683e707cc1528028a14b1d3c85252658276499293fc145028e00a2932c37924c949f608b8134a2af073c8ab477180d2190c3b880c2a38f15fc8e38136a4f71a6c39952798c4a112293bc6c306c219a63348732a4eb0734939c74f079149c63128266a4df07348be526d8bfe08ba935c0910c4645521b5c13b06d605aa934c5490e7615f2933c13b24cb1ad41a552638bee08a2727c2471c9d498641587caa4bf1d2c8fa525d84420d2a92dc80509e949660a59210a3c7478c322525790ae495640e8576a4a7071c03392518afe471c09a524f8e3a1c84299853122f6126c8de8278a49b04140bf51ad8e8a46b48a8515d81164572925c27504f618c4116521f8ae6487a912c067244a030a8aec2950122088405f915d24931e7c3b35247a48647fa922c3b723c204d2921c7d1103a15fa920c095089548fe23d857ea47b15248fc523b8d9214d28fcc1bd08f60a54045915123f2206c0c8876d017d48e671b8e4f0462398291bc2850122480e1dc9203017d48d6361814d05560d92918c623050e48c2919d13106c948c690488390c8921660aa85328f1f451c3c7478b8f162162917c1410d6e0d2a916ce5104aa3fea915c787017d48a602881f8a44f0304912c76d103615fa911d1ad0af9488635e921f8d461cca90ec5cd03f1486e2e5845ca433052c29952178c42112290ac6b30a49484e3108646a423104c29951f9837a47e28fed1fd0891483e20b8088a3bf104c230482d8d6a216c3118221105a1e7c3de91df04cd483641b8646a417104c386c1550d9214ca324c72b0a15190e324870d0c8548260dd92078e8e0ee2902c09d019d480e3b787d0a403026c13c51ff8e920ee28fec409087547ee30d86810df947e68a891f7a29205aa8fac619222547ce04d91d8a3e31d241dc913d0af947be3b680c0a1f3027487c51eda3c6191a8f5c5b90bc547a609d816aa3cf18841f5844a90731f4c41c51e5a28e1dda8f1d1db0afd47863be87d0a3bf06441a551dd8afa476e40e8836a3b318b413c51d78c6e09e28eac5bb0b96178a3c3c76d0f0d474e3ad87da8a471acc291482f905e1b6a8dbc82b104d46b636d91939056205a8c6c7951029460e0e683caa2eb013402781b28017002c3c8516b8b6e177a882c47b220a45428aac0bf0c8a1dc63b88838a2a718ac2314071802e01c289ac0930181446e39d8549239d443e2578ed6a1af20cc32250978c5a09da076c0ed0cde0aca84ac1db226909ce1d7827285530eb415448658ad2446a431c695236d21861d6909490bf0ebc8ba485d83b6464a2bdc7410af5216e39c915490a307348ad484f8516425a425c56b2359210e129918c90770e9c8c148358742454a40fc3cf22d5204e3a78656901b067c88743bb87420eea133c3a704cd15f62b4857c85f30e9417c41e983ae07a20f3c1d703cd09a61d3826884cb0e9c13242f5874a0bd2179c3a505e50d1e1d1834684d70e9c13542a383b20a8a3eac3a121ad0ede1d083b6876b0e841da43e1879e0f82246c3d509190fbe1e883ee89170f54245449187aa1242292c56b0a4911262b784488f1b1f543c647d38faa1f4a3ddc7d50f751dc63ea8770832f207c0cb4789903e1e223fac81f0fe91f1e40f880c8edf207c3b7477d903e1df23b2c7c70ec9002e409800a906720d441947f3906a1fca3f1c8350fc51e8e41a87a28fff210c3ff47ad90861eb2402c843100920ae428884e9017214440547bf90a21efa3d5c8510f551e5642e87948ebb21743ae480990ba2022400c85d10011fbe42e87ee8f7b21743de47b190ba1ec2408c82b1021050e41d8142901f20ec40747e790761f9a3a9c84b0ea51fde42587f68e37219438d482790be1c6a412c8630e35208e430871a8f2b216c38d4587904a161a3c9c8230b0d1e464138586832f1e4c0cb478d8f2a065a3bfc791032d1d763c6819682871dfc0a1400b8eba002a3acc75900151d5e3ab800a8ea71d4c0054783837a15a42be881710a21e0c09d8169109e1ad436c881510ba1ef41648348a3a3107c227843c868b0e8c1a2434987460d221a5c3a30695148e2b5852289e715b427944f18ada13c227ac56d09e911362b7844c888f15bc223444b8ade112a207c3d3081d10461e98410881b0f4c206448f87aa123a8e7c5690af515de2b485768af315a42bc5021839240828d5c3ab23550f9e1eb83e6822315c40885189875246228c8c1db2321466e0ee919aa3170eac8c5519787ba465a7c6c5bb1f1945362eb914ca2a3071c8a8513b8e9244ea8ccc1cf22b5453e337914e8b630f3c2d8511f83be447a89cc3a3227144fe2b8913ea1cf0ebc873510b8b76442a87fc55b21fd09de1d7827688cb15d4232422783ba089a115c1dd045508a60ee82288a5b15c4296441f87b6107a879c1df21e5117e2ba845e88bb15d422e44638aea118a185c3ad0615)) (q (ReplayFast.packedGroup 6 0x70c39d939da392473a9cdc5730aea4dfa9ccc0870c02107a9cbc575165a2c842378b2ea72b0d341cb4b39967e19e459e4acd959a4e5459b854916714e5629e8543167d49c604a9270a727186424253918ae62ca29c7d1610af9452e04a862522950eee8af83baa71b1d1423d916122a14e2e35b882725b1457e8af87cea4c3498436c538980a201da8a7c3dd229d4dfe02983f6a6ef1cec36e53298f9a4b2642086aca3ff15a42a286770af646943544acd959a4ca4567512d899a0f9a886c74b2259373e8868d3283cf012c0f34dc18d2e4b226decdc1058e0b246de4dc19b820b746e745858b0a123a6c6c5f71b19442e1a6917a9b1b0d341164d898d7a14b26bfc14b0a6935e61a682b29aef0bec0fd4d678d464caa2dac03d0b6a0f826a7cd490d51197606d865d091d352e9bd88249a931f4c4244d478a36123a69cc5b7271134de1d583ad1abd34d618f833115d534ce03f851b0821347613f91fe9a2b0a041488c248ff734d41d683af230a085c3fd8d151a92351c6994d158ff634d41d683af230a085c9bf8d151a720b146bb4d1585a234da683c5b909ae441a3fdc7fb1a0e0eb469a83af230a085c1698d671ad1341e69a83ad075e17340fe800d230a08649bb8d4f1a0e352c8858d548ff70eb469a83af0b9a07f400687fb2216369400c800d09c204323fdcd151a6a0eb41d79185042e352c6bf8d890ff60ae46bc4d159a6a0eb41d785cd03fa006400691850432363468e810d09b634526cac4db0a2d36369bb8d8d080236526c6c3ad075e17340fe8019001a4ddc2008d8d09b6043269bc2b926fe34da683c4011a0d351e15d937f1a8d4e2632985dc9acf08c46b3937587560eb41d7822926ea089a9c3c119264a4e1688b8130a707166c3425381801a0064086537f87560eb41d782af055a165400c81fca6fb1804043822ea6f715bc04a8196a6f3284c18f8a16a6ef0eb41d785d700ba07f29bac593002e07f29b9c05307f54dc627b8510a6df1ee49b6c77d02614dae021910aa6d32a441408c269ac30eac1d792629a83120c0674d359a6a35026afc665055d34d669a8d5f057235841d683a906714d9e2dd9106a6cb16e43445363807e4d7a250c4f709414d862e583faa6bf038c0864d638b82135c1f34d3587560eb415792d30cca34d416e8d62a6bb010c883535b8dee0e629acc5bb07cd07d61d683af00a207d28a9c48122a54d5e1d186b50f294d563d887c8a6a71d1c0e282992405127e2ca83f9093d19b60ee81db04ed127e24f850c8cd319b433453518d2e0a7418d82f4a0d71ad436d4ef99df241ac16e8f74a69f19fc3409172a69b068c29a5279812a49e29a5c53b0d661cec0de926907164b3296fc1c701264b7c2bf5349839606029a3c1550d9214c2967c73b259d4d1604b809900514d0e09d86b506914d0639d853b0af94a0e0e3847125054cfe0e384770afd4cf613d924b0e4243da933c38d0442499a99dc54902d54ce608c869509e54cde3da87c0904f1efc41347bba6661eec4105335898a14328fbc1bd027a14f48fb91ce81d70c8407553338642045c34b82f8a6634cc472c82491c594cc612a824f1e8d4cbe73c82471ef943b6876932f04aa0924731532fa09a091c74b532d8c121b72995c1250a194ca629d8ad4a64f1acc91153258d2a1aa2075c1172639039e07580e703654c8e02080769f5f093c7d75321892614128bec18122fa051c116531f801e005c03b531d8e8249460e19250a63707041bf873d064a0eda98cc3ab029206ca98bc14906c54c5600c801b003a005c0e5868d0132032a989c74f222543f638e86c30d8e43f42d3527d80ce49f2988c55f249a4b74014528d845618bc946530f8c6e029c231530d84763512907c1470142483a985cf491cb608ec7e152b782364ada984c369260f0884917530582ea03728ffc22106d21adc0a091ff06961efc3e553038bee08aa8a5d14b04cd4c061158083019d4bfe6598469192d4bf60e491fea5f74be455b846d19994be623b846915354bde0a4918aa5eb199434445e7a562055442c83628bcb17942c485e6a503024c0dc8471244f49a43c2d103017d0a863a281c725010a7e150829f0eb21d6c247412d838e489a057c4930a1102b609d83a3037202bc0b280ad01621dfc3bc812c815f1e143c087790eba02bc09652e3a5c6053c15652f38b7a1a1295dc63725754b8e89892e3055d4bc62ff822ca5df19f482952ed831e0d2a975c0f5036e05a2974c6b30db54b9e3be87b8a5cb0b1c6fe52e38cda14c2970c03f00e54b7e22487f38fe6206a96ec145020605fa96dd01720120ae47aa52d9853a44e296bc54503864b3a965c11b25954b560f08f5aa5a7038415652d1824a142a967d1cf259b464c36c52cb8ada0e8c34c829d25930bdc38dc7bb0e354b1e049809118614b161f28044a58737ec2009036a4471cec91152c1a37a09ea95ad2b509261c9429852bf87ba0f6c29752bd853a400a95dc0a704f54ae609a819301814ade34c82f6a56b124c29785090836440294bc11708ee4a5a959c46122f61f7a958c41b02a614ca957c03f00e64ab600c8106a4b7104c95651e5a3ca05928aac7390372182404591548fe3496c3f852ad8e3a1c84955c533255306943cc52a7866a0f2c38f8721253d4a963c5816aa5471efc3d051ad8ef21dfa86bc609052a) (ReplayFast.packedGroup 6 0x50ca069c0d31f411e4614182950526296431b8a8508d61df67d0824f1c6d1d5e33d80fb1e39050ea4280fb0f2103e60e180d58d2e47fa040c1a528ce09d2031c6790e6e024c2b781bf0d52211c41e877d0fea065c9ab8795026204d422480d501021acc07a80f900c6050c3ab549d82aa052c1ce549ba936293c13e8a62a9370a041468bb6a933287c1408afaa92f016c27e83faa92b0c4419d434f869e0acaa49cb73291b070ca464d15850231446068afb2926312a547cd15151e09fc5315493838e523634b81170e825232a48c28b04fa3092a1bd437109e293aa47c5510926138aa46c57f1032522e3bc87b510824fc409882c90d51522614e93f0a90f47ec28b548581f619ec1725483a8a201e2a40c7370cf21aa2a3fd31f0455500e0e49402a8fb1c1c0d954538382500e23494529baf500c71b80b11bad51ee3a09479838615fa791c2c91e4551de10d85e4a8eb045c92854339f1a50cc6ed547383865122a38c7310e5e18dc81e80170146016c925882904e951ae398872f002e45d4a35942ea8df085c10d872b289951b6228805d07f151ae1a9924a9f2b37647c784011f2d034e6eb80d308023e52a34cf91043a376c20084051f323e84228935580ba40f2422d33326aa0eda3f1c6ad0fc62112a33c353010a492aa32c3530459518e3a09448a8c30704a29545fa39215faa2ec3eb09e9516e1c882b2a8b304c40c78164a8af0724a295447a88e51560d580c8a27b408489e87d4a8a71d2492187d4a8a3073c1e5544f8cf241c2a26d42f0136032419c819b03964e54188544b8aba1bf2a24d1a50afd511e2c585890e62507c0648575013618e2a22c4d30a2d510e2538516a8834b242bf543f8d2e1ab2964c8190d2e4b22a1ec6970e3550ee0aa8534a873014c81e543785220a345ea543588023e0aa19c4011f3150c64208830a85f026c13a542d903620cc31f542ba84e50a619383251681509e65b832d163550961c48c28a8470a4c1418c26a843026c0e580d08eb301fc3ac541f83320694064541d81ca0ac2a0dc1cb02f9506602983f8a82f18dc9f1541588fe18e2a09c4a70d0d5046a08824d049638faa08ce2f049e3e22a06c58b0b125032a07c1cb0191503613781f9002e08aaa05c085045550261378228a6770a54521515f88f2457a1b5c29106d51d660ec8758a38f070c8e350fd8e4e43f20f9c1df03e549ae144926aa44b06fc9124771852e1dc2901c1c524050aa62d082a8a3ff1cdc8ff53278a764c9a96fc47125bd4cb639c932c854311cc15052d7837a4cea93ec73b25ad494e0df927c8bcf1b242f352318e8e48c2416c377105948de0e2923690bb11dc929478386e61e0a0fac1f510b950061409400a7cb171c9f2480f837a203a3c2c1c70f094f2e29e93ca9a8f12b46a3510d87564432a03c03707c14dee1d3937aa49b157c92651fb8aba47ea91ec38d2479479e23591e68af715a42bd485b8506216a9fac21927e94f7e3a783caa79f04849ef48c38d46230a904c38124114d0e23f93cea25b1704896526986f24d0a250c4c7094149660de9268a423155c908516d8ab249621e7c3cf22d91f563a487d4a2a702748a950ff8ae243faa02c199034a033a7f0c24504623f82a01c0b5016e36a2485c27f04fa242aa00c27d10e54ffe0ef81dd07320e7c9fec14906c94fee0098015234d4fe69258226821f037408753f7807e0432968c6a325a14fd62dc91a8a7e7171c2e48732a16b155485a53f18d2e0bda9f7c57d0fe6112a85ac4932163052c29850a9a16a42c428d90a8a7db4fb423b846d198d4fb6556846915294fa639587270ce2469a844c5970b1e1772705c6c127d13826704840508064222704ce0b07fe38229f5c1a3033605fa9f4c14b093a1564298449f8032047c24f4a9995324fa4236847919954fa654c8a9708d62ad29f3c5f9083d4f962f885b70b4d2a6623b847508d22a629f1c5cf07f14f8602b81b2a7bf07c418753dd88da324a226c0950c4a1132830d06127ba02cc05b8e62a7bb36dc05a8df8a0c3410470680b11d25417e0e5809903653bc677882c505ba4182778cf13058e3bc2777ceef058e0b147864eef9dde0b7482f53db8cd20aca2bac575013a06ca995c1c10261230e9958125098a142a407c53d239d197646088c30b4d153e28d865d0a9e203c3fc4b9795a603ec5cb4b81970203fc07a8b1297032b1c07d8b80a7b306fc0e18ab6a7af0a74171515f8c42457a9eac62f0b4d21462418850a2a31c9c3cc47858512024423d878522a14f4e30487390c8948261499208a7a31c8439386fca79f072c2d953cd839a0f1a9e5c13d27894f260de8168a78f071c2389340a78b06f40b5522b863e0c7459e436b8376022c049922b06d54c963a093249a8f03646a353c38cca1a129e0c34d06194efe3a091f68b0b146c2c28d32a77b0e4c38053bb842a46429dcc05126454ede0bd810aa20b071c88253b5864a04c48f0d1e1076d4ec69d88ba6a767007c08753b18a7a33f29d7c0e1020d4db62fb822c8f5f00448834791a6da1eba004c51b07a634cc3f4875f0eb61e44004848e8eb30f4c32e80db0eb14eb62b98514a757010c9d4c5bf220d4e9e2fb861ca3c71d148f151dba3b6191232ec51b0cb94e9633293a381c20aca6b8c2471ae14e86352884110451d663ad8758a34b4694356539f8232))) (q (q (ReplayFast.packedGroup 6 0x52345b54ef19de23e8c75882c91ec950ce8a493c49b7b36f4a195489a9920a046069489182d53265388a7f2913045ca445415a82a1b5a797caaf0502311a723cf2f1c5a08c47234f2f848e08d47974ab5956a0a0462554c7946e0a045af54c5846a38c21a7c34f0365530e141829514c92e5e07a8b96a9830deca2947f18fe2112aa5fc245049638ea413c827068d52f608c91e5225344a409a54bb8a920e1489e54b988de070c84f54b7848e3a4a8f2c11923c952d60d18310a967045c9f851e9837a0dd48f4546d8a6614b40a79186a89b0deca2b4e6d822e03d473651e587d63fb634a84f49fd71d142bf4f638e8a15da777ceef1ec539b60db91e50261383e76782311d7537b60c9844a88a30e1c5c340d38b6e11442c885e501a6091c124821b1c1d36e66dc828305262bba6dccb1b04fe2bea228c5911cda1144897859101a61794124823108a237b412382451cda1cac6dc944c9cf302040d94db9849208c410b8dec88a3162c2c486390b2239b40698247049216ec0668db908a23a32707c5b91cf20b4c74e4ded843a16ec13785891bda383c7f58ff3080251b47f654b188d6324aa26d44d1d0d52be34b83210d5946b68d68130a3c3070407a837d23c204caa56c51709261452a55c37d227951a6263850ca78313bc28a51178e823b0e09a91170d5139b6069858b0e4251a431b82491ca6091c54793c1045208ac87b834d001e007c73681071d8551a60698249048e16242dd8e8d28d2101403d941907fe3a42a54c125061d529e26a93b6a94b14dc2bc445188a2528e2008e90a9074fdca35c01900e551a62428e94888f10242235467878a0f2c0e6839c9c1f1014707542d8e4e1c841c98702a54b071c2bf9103a20602ea0f3c5c503cd47f60f583389d870b147104ebf9d7e0b1c76150b7903a1fd42bb857f0a6e062c8fe509f8e8a50b42bf4e0f8b763faa6ffc13d254a4ba26e3ce0f213e100485b4dbd9b7a371c1628dfea85311a492c416d82da061c0b75417a2f2505638886a6826f1d048e34133826e0624099540d81fe46caa04c18f02d14f06122932d849244261238e869f33213436b4f7d8a9249648c9932c97a3152492c914902dd1e0e39d8782840f0fe40518274836b51c402e941681a71c84395941101a606d410383cb28a2066c3f58bd11efa0c3c7124f7d8b161624395805104de50249e081fc9c4b375c14a8b0a840f081c0da858b0b123df40368e25282a50440da82071efa01b410c806f1c4a031c398872f018a02040d985bb0fd6163c393872121da145428b910123f6088c043839b0abe10ea712d1090b761fac2c585890efa389431b83f907fe3e627bec1b5151e18dca1c8f9922120ffc7be5109a2123e32712c22b010e10da5dfc5170a2a1304286463fa85218fa5dec293052a2a420a6c14d0d19081e0da80d328221c84a41872b109e2edc31b809b0fd62f44a068e25040e519c063946b00ee003c925834d06162efc1498bbca8cf2f447128207109e2edc04d877d019e519c4068bbea8cf0a4c14794a284273d741648ea6836b034ca08858b0b121c8439581b50796066c109821d0fd609bca04822b069a005c18681fca88f31441408aba9baf375c196831b1425375e53983191441084e0da872128a24cec31b807b17a2084ca238a4f090a375aa23c213052a2934522846f1efb12143be41b58b1252940da821d0b7601eca368f9908024424a34463f996e0c6c63041b586ce52944278bb7288e06d40e5807b0fd650344068e2504122f445df82930c7e2d1a5e8d3311ef918fe1498bd30e8a16e423387270e42187c2bf881b106618fc127946723ee1bf42ab8bd0a94b03344278a8f043a09bc3f54b41944e03d45084b0b96820cb418d8b0a9683320418c8b40a84f3e8c16a8eb0951f2a3c149829505062962a11d42705260a0ca115427a84e09fc1938c50a847508c1968aeea9472f3c2378bd2977b2ef418c8adaa8ef01640fd4bbf97aa0c545df4dc98426081c6e4546785260a3c3048bd881a751dc06947eba8ce1faa884c24f221149160e09244a943097c7504f9b85923a827b1cf9b1d5a0b247b1549b98a60a0455e543781da0c427c8d4371f2151be027850ca86f093c7184f999c663ca61278f989c4b3ca41278e24a677526c14a8283051e28f2427d437109e0a4c99d40d38b161624069946f0c7211fc066546f81a644bca0880d328de1792a4fc5570df92ede5db829305060a3c5d6549182aa0d925dbd49117aa09fc5db547180ba07e294ccc9508d232c2069d41101a643b27a0c7270e5e1c84395870704e5376e6ec82091e4d34567d582371e79034e7a080d308ce0c4c2f28d151576376c19a8a1f14e2523455a4ddb9e82034c94c8a8e9a2b17947a080d308ce0c4c6ed8a8f066a34527a0c0d305260a541418467062617946ed8a5914ca0cd45088a55291a29826edd29901a51fae7a082351c7d034e069877d153218dca3887ea9b97376c11b8dcaa8e31c9c390851728e247ec55d867915791fae2dc87eb080a3772a38c28108ee312aa33c24f046e389aa19cdbd1bb921163a181c110894ca67d082371e711e4699483b681a71e441de85b905060a5418985e5042e0cd4069863714ca2954508873f022e1a5c356883d0f624fc414e8a570722299c30486791f61034e2dd858b0b1218e4a3880d30c7a) (ReplayFast.packedGroup 6 0x33e6075857698f3119c2bb40eb9032205c420882b282d034e393872101a647ec075416fa86615e2075d4db17bd034e06980eb02de18b457f827d0bb62ba2521c469037a151c5214bc3810608aa075c0d3178603aa5efc51721d92f0e30a87270e42521c87640eb81d605bc069862d0bb604de09b827f04fa2f6209bcc2905162eea075d22901a604dc85281cf0c5618b42c6858901d618542ed91cb263a0d3e28a90ec81d703ac0b780d30c560d3c2ed827d17f611a45ef434f81a648a430b85db02de1c8409b945101d631e41f18313039e4294315862d0b1a1624a7a827d17f630045ef81c30e822eaca2488150d2e1fbc5e1834f29de49e263cc0d30a2e185ca7a434f8a2a130419a8125069e359a5d4ccf9291a31e25bbcba9291a2ddaa1bc5350346143298ec1cf0e4251443958391067604941a794370a1903ae069864f0c9604dc852816f0c5618b42c587270e42539407591fb29f103ae2c580d30c5a18ac09b816f214a192c32794e50e4e1c848fd80ea975b09245d640eb8b12034c3168137039e193c2ed864b0b761c84a288313214a05bc315858d0c3e1cac6198c551776313ca7a874100d6070c2bf80eb263a2054608819302261fbc1a794f0a9cb145ca7b94f9072208a468ad4e51a2953e66198469189d53de28b94f5a19209247cf54f3989e3154a468c108d33046c34c54ed8d6604f4a75c6d9219b1e2c0b44ff3984e19dc60e4fa18cf219f461c4bad9fe608c47d04add8706515a0b7c0d30bb605bc069862d15ba2b8c13e8af895bb034c0b792290c5618b42dc864b219a09f45738bad15b943365788afd175b11a433c90cc82df53ac069862d02de176c3f8cbad04fa1fc25d6cc2305162ed20b7d4eb2452034c2ed80d30c5618b4a74816f04fa09fc5d68bcea9cf1ad41a34bad8386185c2dd846929e62eaa0b7c62b0c5a05ba199c383066220d20b7c6170b7216ec5d68333051601ac60d8469219a05bc33b8b55183a157c21e4bad975a0cc4a7354eb81a604dc91494eb29da09f42ed872128a22fe419d87370cf218ac5ed85890c5a073c8e5872128a20c4c85283670b1a1cac3578847107e201c3d591e517d604941a783110a1a0a6c07682e321ee03d45a554ed8c5a313433c862d0c2e16e42ed94ed176953ae91494f529d54a46948906aa9eb04dc06985db04fa070c39d872128a20c4c069862b29ea185c2dd846917ba19e43578847103a473c29b843ca9eb09f40e1873b01a618ac2dc85bb0c96433433c8bdd0afe53ce40a87ef24f2102421b50cda19a09247d14c1f908220ac60f54eba45253aaa78c449177e53be2048432a9d7034c2ed81c30e4204dca28831301a642941b3862b0c5a185c2dc94eb08d230c45d7867929db078487554eb8e7615fc40c8817108220aca7582490ef953ae7d08c1f03c22ee2a30caf904fe2c62a0ac33128c1307e33c941497a742d460f47f184fe2f4a34cc3eb0d321fc2a74d4e9051609f461354e9977209fc5eb54e7975a2ebc5da838328a5539611882491ff50d3e398872f0e5651c41fc83110032015c1a754e386fe44f2a70c22b01060322a6fc4c30a1948a609b848301a5472e91491ca9ca708a43f5ce530fd553760e191ff0cee1c4493e54cd951a4f2613f8a60a70b284413f8a168ab7156c90c413781a6176c09b4fdb84420a747ed51c7a70a1aa27c6c34d0451372e605829d1829371607a94dc9b830cb43a091c697571d042bf4a43a35e15e251fc1171b8128f68e48578826f034c316813705df0bbc51e828b04fa296251ec2ef147a09fc52142ef851a0a441408bac82df1cdc1c681b724b2152498e9449102e063c38891472446093c96b413781a618b40b7828d04fa2844035832903c201e42c587210c2e04dc87b82291b9504de3168a11144e18ac52d8a6101ea04dc532416f81a618ac31687211756283c51e8a4502de49d487b915906ce29047fa82210d6a02542b7861f0e56533452684690e7615fc40a879f0f7a1fbc9ab826b068e112c0f182ef05360fac51f8a491b4f0494188416f81a62eac03c862b148a537c0b78617149a283c51281b701ea1c9c39093c914a647ec0858dc5049e369a0b7c617141e28940db862d01ea0e1c51e862b148a025439387210c3e3e3452991fb148e042c52684690a8e15e440b914702de093c1238eb89f1b3e34a6fc46914993e365078a25036e03d41c38a4d0e7615245e893ef049e091c2008f8c975718b4315872105022b5c5d7806708da024ca6f8b4324ea43dc8ac81cd06ce2eac7fa83cb06262ed4928c6b500ce06fc39d9251267e063c40a881b0f7a1db41a582350175537e04981bf0e4e187c1c3808b01ea02ec3b387690fde451c224816f02ca102429b8139027a14cc5d9413788d204da9e4c0f5071649642a48819102e1de48a3812f031e4f22a6ec38b17a1536e30b80d29feb2eec1408a529f7b3fd412f8fbca9b306dc39b854925224ddaa6bc34d055d535608d84f29efb0e1c33c8f7ca9a703d407d8b94a9a33aec1238e228e371a5c1d287210c3e43dc8ac8c8d19fa0a7435a87370e364fc28e3c387238d3e66390861f21ee456453e8ab90d6a4d5c33c8f98a38f070c2bf8817228e03d4a2f91c7031e02c40b2538b874a4e2a8d8d1b10af9533e7a182351c8153360e181bf149945268a491cea9971d045fe4f659726)) (q (ReplayFast.packedGroup 6 0x1d0487b83a50d2e305c35a8937a916208a07cc905126e03e25d9c54922924b5a49bc1b7126e2ec66278c0b0e6e19e45d7c697022e547a49bc9372a5e299a49bc62b2a5e24d6619847129e5241639089372b462ec40e683cb066a2414530828d176924160e180d30e422ec40e690f723820f2c1b38335126a1c9c33c890510f221dc52b91a70d6a5214967853b14bd24163158727051a24144818baf234e11c4a428cf90a762eca5d8c0d30e421cac46e88db2b42469c19a83cb078a066ca84839c926f034c0db80f90c4e18ac314893714c2313c14687370cf203d45da9387066a55c461e4937836e0564390872b126e0cd41e583c503360e74186834d1c8d24de3a09515126b2eec1468a6681f3312ca978c5281ab565431a87210c3e2ec4ace80f90c5624d406a91c106ce24dc5308c4f181606fc39b86772ac124de3a08c1081ab289c5b18b5116ba071c06a493594ba30d449a89371876301c61583a50d2e045c238806281f3312c6298c3701f23032aced59d2b2e313cac48c0a976318d4390959f1762569419a83cb078a07341b38b6329ba2d72ad2d5a123820d9c8e4828d14c255cc53351c9a3922ed2ad0ca27051a2d0a5d8ca5d16b20a340e695a11761568e5af933b039a568619a83caab3f18d40ac959d01ee1a1c085867b29a156760db8c352b3730ec3a09514ab33312c61b95978e82059aa18d4310d55565631d957eab272ed45d894c9168554162fd82289823070ca6e9505182147265d894dd1775059e0e18547299203dc8d191c90496205c0c7914702cd50261c080f70a825022ac8c1190d2a0cb4a7d558f827639b614e80f5022e06dc0988e6d0eee091c3d582deab1b1ad439b92ca8e371c840e683cb0626045c38d55898e6e5622710c249048e3882ac5c49f092a53baac4c1b701ee19dcaad558789324d1aa0bc117282e561c5158a3127e219ec07d87b30f564f5aac3d417053a28aaac2c6b3236d505e0db81170d2e03d4a7d813114f21dd414e9416ab07154489f5581a2b22292abfc0d32a2155f6331867f0a2e53d2abdc2471cdd4cbe998932ea99347240c791b2a90b1554a7f52ed83862eac40a87bd103221043d6832d0cf603eca4286a928be08c438892eca36703dc8d9536f94e20c8407a955b14e2045c3398679157a4564a8d8391146e532407a936ea917045c34b948aaaf32eac34a91a4aaef55dc4d4828b123955de1478293121955d629b84eaaae7070c39d8545239e205c41588190f5a0e2407d867d26ee092417255718e564f3c89381252adf4f8c337850ca8b7199434585a7004e516aab6c55d0a2155ae2e394188fe711a41f5857f0fe6490234cc09508d21a62778cef11b7a55a62018eeeaacf076c10e5565838e11c42bf5563841e3792a71c54529c552ae19394aaaac303ecaad46398b2a166c31c555f81ea0df4a04555daa96469aa04c1b728120eda1c2c0f703820e142a5883528131f343e887790f1250223c5c1690f1645e2aadc1170d2e471aaacc32528a546be3a48325235d555e2a9913e828b158c9a48147028a1a34a0f55558ac2072c2418619289610f4a0284e102fd554e24185630c3210f49ac80ccaaa3127487f554f8ac618649e855298e621c9c397872b234e42540ee81df2a51502e153835f28160d82aa6c1510455552e33f944b8e4e1c84a25539d8e764e72aa4c48325b9551e39d80f50a92545aaa2c125092a0c44a388d66a5bb157c06680cf280a4b740bf803f2689550e0d580cea8971864a2555418e4e1cac1539529aa520c42a9fc67327a154f631486270e560494188866f0a2e1422047c7750eba023c06751438e4e124c6b3852d0b9e104c8a1553b890603326a7c331263619e46a751af86fa46baa9cc371015954de0cc83c8aa6b18648b1553388e25232a75c54b29d554c606986290bc554be39b81bd2a2954b61fc8d66aa5704ec1b89164a73b070c07d8545273954a60d18364aa4f072ca9155258e4e1c842b0867f0df9548e04e847f019d4b9e14e813125ce4fc2a90c499082614b2a8fc0f5238d47fe0e191feaa3b17c430e5505822e5412a8dc7270e4254662ae8700aa2b0e2ca8a5517836e473c40c88170ef2451ca04d409026154562a4867901d703ac8e755138b8e177aa88c5c70bb9543e40c88410d551d5e28b8756aa1b0cd4a2851af838603d48e485472346063c8d7550b864252329eac63327a95426153830caa0f145c88e55058d2e53eaa81c5370e01540624e94f49e171cdc33b86a89b873c1478584011b8553fe24c90b0a9fb046ca2e470b8e164792a7dc0fb0cf6471aa7bc4990ce153d6284850502460fe2a78c3dd07b21412337c1df07ba19bc2d346358c5a18d406985dca9df0ab433852a7866a4a9ca72c1eb1019536e0c5844aa8e71a54a39532985923d9a8e4c1c301ee47248d1470b8d2a200441e86ac8d5f07740ed942e8d571abc38586aa9fe73fcc6144bad975a4ca2a19d4cd0502308a67cc6790e8233e2a12c5570a652f4e3a094db052250cca128c290cf24cfc40c80eb1082151429d9325183a2f4c61054db94ce2b7452c54338e820a44a128c2916aa19e499f854901d51a9e14e869705c21a9c3d4818f282d1a9e17087a90f561ef441f83490e121a9a413c29d104d505e3d893f0a63b4c74146827d14c94c765dc828114a148a633d867917d1) (q (ReplayFast.packedGroup 6 0xa0406987270e42187c51794670626290419a8823147622844518a8314ea169c1b78697022e4e2ca7d8ab3290a2a9a411c741038615a414083a7071255cc33c893701d61d040e185690a6e14ec53186972916208c35a8a7910fe22045258a7a94c721ec43e8a6b14da292ea7f85a6926f28ac51486b50d2e24da520c1c3050209f47fa83892ae619e45128873148e21d452085a70d6a5214967853b149528be3a081c30ad20a0413e83a70e42187c87b886f147628944388a2f0b4e0cb4ab98095028628c45148697022e522c40c88230efe473c35981390a6e44fc51940f98e8215a439080f914c643dca8280d32a3a1faa531d4510626070c13e8ba7169a19e4a868b7329261a5c08b8a5588ce445c155c061019903e614083a70e42187c51b8abd26760cb40e690f7079629fc19a86b5291250f453840d5815a09f4aca863501a61c8406a94510626565c07c82aa947f0554ac149358aa24d1a42cc5490e824efc12792e881f318ac0ac8721039e0f241ce836728a20c4c3a081c30e4e03d4a8a95170a6e14f442c950d120a24d48d380f92b0e2ea42348cc881f303e466c493583ba077ca4889f0920b0f749a389f290b324944918be917ea561c8d342ab82b21c840e783c9073a0d9ca2883130e82070c39380f52a2a545c5ff85372762543467b80f9a56205549a3885924650356140959501aa0cb414080d32b2e03e20a1c7210e560cd415383cb03360c3207cc74103861c841c380f52a2a545c55388a1114614dc29e91a7156644fc0cc949d079103563a081c3157a0cb4a8a40ad81aa4564aca863501a603e4625894112862d74313862b0c52169c0db832d070e03d4616856f015a302c08b814314c2455c1c88c151b9604ec9f887b90f661e243d58165048e0b7a0a1d15916ba03d41c387270e42022ca9c8c1507220f240cc918b06c60aac115800f020e386a056c63501f25654625862b01aa45645ae80f501a6250c31486271282169c390872b015a29848ab950d07222ed4a8281e12a9630d4085867b1d42383c11b86f71d7102b6616856f22b22d7407a8387065a0a345da8335279e0f2c1e2819b07220c3460a866f015a0464a968c3c81f303548ac95950c6a034c0e1874101f22d7c46e88db0c4e18a42d3832d02862d4434b811729f6552c5ac414381aa456431a80f92b2a2d7c3158b5701a62374314862711b6169c3a087270e42187c395890522ae54341c8950516a6552c5a181e106ce073c19688db0e82070c5ac810b0cf603ec97681431c1e119c089945b14a924168ac8a272b42559496f8335102a10241e583c50f7a06640cd836707220c345a9829b0cde44e429a8b5a81f30cb448286352b2a035407c80d3126a455c1b383912b2e1d0439380f52a2e14dc29e8bb1147e552c8d3892b2b1e249a51fc7410386301caad86192a7d24d606995970c561d04393838701ea545c29b853d176228fcaa591a7126224d443b4a3f980e2974a998c2a920b18d4aca80d501f21d040e18b0b181a03d4acc81172ab604c433987752a361ec41c893f1053a305a07cd15901a61c8407c81cf28a2455ca86831306ce0e44a8289050e821c9c07a95170a6e14f4531954b27f62ec48d380251206041c51f4bb187ba0f6c296893e94c7564c0858a3f83c23a8430c82371d7124163a081c30ad2566460b80f5074604eca8b85370a7a311c8a18c3f023251cc047c13108ce023a07cc0f9065a241249ac4711b8124163a0838701ea545c29b89050722541430c87ea920b1c9ca9a40f98e424cec531833501160e1c6e083cb277e11c40cc8f2f242230ba06ac6352b2a035407c89050c561c84a2883130c3e2ec46278b5d185a1cdc87b856f182a0e8c35a89351816372c51f493581a618d4aca80d501f224145d8894312822d740e787212a1a2ed40f09549189e19e431486870c9e24d25d8c6352b2a035407c89050c561c840e783c906ce514418987411762304467c81cf28a20c4c8a48c092a9224c46028926a2932d446028b5699f3301c6158c0588d252325d8c6352b2a035407c89050e42073c1e4836728a20c4c069950d17621c84a8681cf07921cac6028c092a9231260ed81df0622310e241954298130f6c1eb855f090610d2602c6290c4e237446d839d1777169c2419301239655025d8c741038618a48e48687176230ecac88c430c9e472ca9e4bb18c5219e432781e1126b472ca9e85131f59241639080d316be547487b95050fd503e639080d5039e0f241b394512b2a18d407c8935036e05641b383130c6a034c1ce8bb1036e241249ac629036e056439081cf0792514418980d30e5654341ce89351282250c62791a70e6e03d433c82a7270e30f452bc483024a29568e58310926b05641ce81b706ce034c482c7412b2e566ca97894f129a469c07a95170a6e14f4ac38c4881f30c4c625954718a5035619695950c6a034c39387210c3e035448280f9177618ac49a89411286313c5ae8c2d1816469c39b90f7238215bc34b9485182a0d9c9c58c44926b18ac52a893514cd29563a081c30e4e1c84602887910ee289c52a91a70712522c87b94850f82295c96c8a5e980b18ac390914923820d9c60281170d2e070c33c948d016e445a602c62b0e4e249c4948c05234e11c4a428cf90a7630228a4cb512a662d5a5ddcc4b16be314c60685690386) (ReplayFast.packedGroup 6 0x9f4069950d04d62d1446b88d90442469c17080fb2a962d22170d54b16920a96085867b1d42383c12486f71d9909ae3a0827d0e4e565c07a95170a6e14f4135822105c2552c15283dd07b614b448a42a5a7f6469c012810705490b8608582a59d4218641248ecc84d7241c484955d178903e6047862b0c4e035405682810c6a03e454b856f012a45641408a35036e09f452683a7065a0e1c13583912a0a29f4110813b1c8e0cd45378117053a065c3e2834484d7456451a838701ea0e9c3938721078a0f2419a819914de09aca828a7d04420a7476392d31fa109ae5378117065a06dc1b1918b0456021c14d91310a6a52cc55687b9027a065a12dc26b25460d1207cc741011e03548ac80ad050218d4069832d01f2096c1b38391054a28a443788712aba505a152c32d0502565c0ad887b10fa5574535425b8c6a02b406a808f01f20cb43a0862722b20a0406987310e4e1cbc390872b0792066412d9505054a28a4437887114560a748d3822106de3f443329519282d0a96196874105021c9c390959701ea0e1ca8b815b0a6e21ec43e8a6b054a1c0212dc363231608ac00f82b10cca448437f40f9865a18a43139159050209f406987310e4e1cbc390872b01f2541412d836705c20cd41e5819903360c34187866f0e1221c45159095044219947ef867b289628c2384c32d0e821cc4393872f0e56565c07a95170a6e14f42988893153e552c84a42e1865a18a43138a2510e621d4acb85a72a96291a12dc32d0e8245641e28335144a21cc43a959701ea0e1c2d38a472a2e19fca8140f98c4e1c9c3908391078a502c19a88752a51023e06a9159015a0a0413e95950c6a034c39080f928a2455c18983670722023c5fb8ba1191a5434110813b18f60a74a5993370689023e3a081c30ad2455c1c883670e425144189915904fa0e9c30f808f05c21c2434b948b0f8220648e7853702b62df4110829d271652cc1a28b9f0f7204e44038111090e124c99c8b9a82b7070c3a0948b1032473c29b879b022e1a5c2b483a701ea1ea409886730eea4f443d88605266652cc12f8261058e1dfc0ad825a8e131d04393872b12ce25a45b980f52a2e14dc29e8c7725c61c2463493d50cfe53da384c1c30c3e1cac23487f30afe517c63988150226124c3f7850d07d24902170c74103860b8434b811729f62e54ac78c8885c32dccacb8c6e811f1d040e185690e42514418981cf2a1a2d345e4959701ea04ec5f295170a6e14f45f8914317da0464047945e81f32ad43a09159146e06dc99d87210e560cb407a83872b2e545c55185370a7a4dbc557833507960f140cc819b07220444076830c81ab1c6c31a80ad01aa03e485283670e42514418981cf01a60b843ab90f70c561c9c41f8ccf18fe323c34b811704420a74a5987b90f66201c3df91e5068e4b641a28ceb0e1233cc0c390b529f6337a41fc6352a0a034c33c8a2f108e552401385a112ca261c15a883e908f077c2d18963130a20fe3428fda8eaf0c4c3158627074e1c9c1ce8757174627f44ff8ccf18fe06dc07a91a70ade025408b81310eea1ec4400875d2966479409c813d053633ac6798365093a4a5429a4757874e1cdc1b383130c5218ac30f872b0cf21d5c5b888f311ea2e3c34b91a70ade1aa4423883d100e1ec43ca91e529661acc5cc829b173a12749a393e922ce53d23abc727036e03d43c5883f0eae0f741ed943b13d120fe0ee81df2922279a3abc73701ea19e40db91a70eae556c51f8c748f171acc2a1813d0f151ea607a81b70d52471c423883f031e1e243d58165048e0b923abc73701ea19e40db86870216556c3ab8c6c85c31c84a288313214a073c314827d01a61caca868bfb122e246433c91a705c243dca828bc7044255243438a4a85c32fec39b8679073a2d2c15381b701ea4e1c52b8bea81f30a0413e8a4d0c562a5c2b780d3112e22548d38ab90e6e1c8430f832d071219e44118a6f0d2e03e47cc90f7049229f414e93570f520b8207cc679065a1cdc07c8a3490471c8419a814328cd1c6e06a80ad04fa565431a8721156a2fdc0e794512a1a0c4c63d88230e3615bca918cca9047565467e86790e6e2e8407cc1b7175d035606a80ad2b2a18d439080f90c4e18ac3148823039e5144852831306ce24dca82839d122229543158a6314da55244b78c05138d29b64b88c051391298e517867b18e230146614a558c6a541431587410386034c393867901d614dc29d8a2f14aa552400d81df0b464f8c3428a630d2e045ca46955b222e03c4ab44a6383b6256424184691f7929561ee80270b4242c415a868512c23f6c4c14a2f8d0e145c7fe82311f59244631a9595015a035407c86270c5618a441190a5126e0e74a8281cf04fa034c390950d12222f341108a2f0d0e48a4525cf43048e3952517c923124a5522488c72128a20c4c852836729ba54340e781c30e4e1cac33c80eb0a6e14ec4888c492a920f74858891492231a1c5e2891312222f8411091a71c16144c7fe49378c6a565407c86270c5618a441190a506ce1c84a28831304fa034c39390f7126e28bc5c8846916ed28bea6e81c30cf203ac5178697022e2954a464a4188ce0aaa517c8df11c22dac51785a681d719e43a080ea945f14dc29d8b6f02aa126429849378e4243dc0e786290c4e543446b88d91775208e3a081c30ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x308c5ae8941185a250c0e0833103964b7406780cd0a2e50640d58061297a142c61e433384b618ac0a1863501a61c9c199838506620e0c89e85370a762ec4384866f234d1c26a0189308cdf1c9c89e853b0a6e2ec431585a306c6500c5ab4385925a24bc5aa836383965522199c25b0c56050c31a80d306660cc41c194dd280630aa199c4830c4e1c9c496892f1fe630745aa91a703964c04a0280cf019a025c1708c13262e48d41b283670d1a0a9c63194dc85c31ad41bb927c84b718d412d81b71846313c198838106661f343e487ad05c230d43de80d31282250c8d381b701ea19e43c582e5188a08c451f926518290b86198838484b718ac31a825b186630a419883812805096e3a081b702b2034c1c68549239e205c410914710561f4c42c8333184224b449791a704b628fc2a8839b2a0a304c7f291e9048641aa12dc1b70e8215248e788210fa60ccc40b9147071a3fcc60e94d901ee093c0b641438c6a034c12d82a505c20a041418a2110d621b450f91a7028628748ac8a0d070e18641b18a1502765034aa58a1a82870b8412d82810506287c069886b10da469c13e8a0f144218d41528a230cde28340a18a1c8cdf288c39b862b143215bc1d387210c3e43dc93a8a1506ce208c35a822114261a5c413414384b60b841408a210e6e0a0c50f80d310d621b48d3827d141e18d4152866f142a050c6eb952e8cdf1524933866f0f8a093c3c491e885c318d412d8afd15f2034c45488ab14220a5457d91a7051a2b5c15282e122b22b0c1c3861906c62bb409d940d2a962bca1b1c7270e420e4437f92730cca06648c542e18c562bc43a0856f115222ac8d387210c3e2bfc1708ac3039a43dc93a93df15da0d9c41183130d6a2bac965869715ea4e2c7058af685c3071c3158af108e2024c45488ab234e1c9c30f838d011649645e88815102e1fbc8a3844927964b5c2048af7027214d424c80ff15e50a969c2828105222bba12dc0d304b618d415280f905c20a0444e9595288e227c8d38abf0c562a6c98e87210c3e4f6455b873b06c628e40e690f724ea4f7c540836710460c4c35a822114e64b2c08b829d15560d1c70587c5156205049bd436384b618d415280f905c20a0455f8ab70e76034c44e9595288e227c8d3931d071a15241b18aa501ee468ca8b88150f7a499c54081431bad0d8e1408ab70c564be41b1466f871a499c87a906a86c70e340698281156e4f6444e889f234e496440a87bd24ce2a0451f8ab11b8a093c99342e18c6a565412d82a501f2511c53286350c564b1c62a8c310e42313423882e116c2073487b927527be30641b3831324a10b863158c3108e206fc0458dc4854b09ac152828104fe2a34069828104fe220c5478885234e2a4c0e182e1145a0e241b18a87065a53721b1c72701a6220c5478885234e0e24a428a8b0d6614ec33c92ce85c3070c39b827f05020e342a491cf102a205c3de91471056499c42c8a77151628fc54380f70cee05b41279376854b2a3c13580d30e4e0a9443c8a5910ee299c8d3838314c20cc4a5d94dd227a289c52e853b290a297a152c291184609ac1488a8f0c56306c3938471065a2f4a12dc63501a6096c547826b054a0b84148892d125e469ca1987410c560a4460d84710e4e1c846e08b550c32158c3819525285a0d9c60e92ed18250b86152863504b609ac547862b14b6533452c833129810a9631a825b04d60a0413f8a8d01a609fc1408883151e22148d382e1145a0a9419681c30e8219ecac88a892aa22a2c29c950f0af50b861969597054b552c543426b84d629941488c2684d70a0413f8a9084b7565431a87210c3e1cac8ac80f9288e18ac9ec825b16c229946188c4d01160e1c07a92c70ade11c413593df078a066c1c88c19074604ec0b287810fde1d742258119022e0fa46208c0f224e03b4286426b94ca18ac6188471263a45645b080f501a625244a591a706260cd46078117054a552c61c425b81a603e4140889d0c6a5654a23889f234e18ac54d809522b228e498e87210c3e1cac1c3826b27be0f140cd83912a0a2a0409d82211c8e375c187830d03c60a6c12d426ba2b228e407a8313066a09ac53942a58a8e28f2135c1170c562a6c55b93d90c52187c39592f90d3228f455585472afa512c55240f984d618d406a80f922ae0e44a8283670e425144189808f0c5218ac8ac80ad01a61c9c39582a505c22dc447988f5171e2dec34b829d234e52cc3dc87b3100e1efca7e92d917322e7424f957d093a53ba170c0f505c204ec11080f506c639b44b189652ab90b860db862b074e31644c28987190a045c8d3856f012a04c43ba87b10eba4ccc09c813d04be322caab8362854b455c1c8915904fa034c390950d122e24645a58bc7234e03d4110954b054a2f8a135c741038618d406a80f922ae0e44a8283670e425144189808f0c56456405680d304d60b8433782210e3603ec3ab8709053a52cc3d8883d287d1d5e7b2846917191c6e315866f0e82070c1b18709022e4b9a384c62b0e4e187c39588df11c22da48d387f30cfe562c5b6466f96ca30145bc42e18e821c9cacb815b01ea545c29b853d05c208841b1954b0cde0f741ed852d12c119be31593fb234e00944ac8107090611a476443638216145c76542e192a62544aae8c5684d7455c1c8950506ce1c84a28831322b2) (ReplayFast.packedGroup 6 0x508c6588741038603ecaad8c612b2232941c995051906088428b911d1ffa34543319168811f035409780ad04fe565431a8261011e32dca118b87196206dc07a83870e82056ca8b8c610a6e14f46559143194a04649c381310ce61dd4a8d8801072e4ce4243934684c304bc056827f2b2a18d40478cb728462e1c64e95971961023e06a812f2b2a050c39081cf28a20f24a86808f06260d9c1c88ba51902563c64840d5825e02b413e95950c6a035407ccbb701f22ff206ac12f015a09fcaca81430c6a1c9c30f80d5197232dca118737071209840e582f31962070c075853b2a4632ac64a90b50fe63292179ccb9071232dc64e94dd1961098665c8cb7170e54bc65840d5825e02b41d3959502861c9c390861f039e51441e4950d06260d9c1c290f70d32035467d8d01190232442b481c30e761ad408b829d04424b2c1a38ced0f821f1485a87b519ea0bcc0a08261032d1a66390814328a20c4c097959501aa33ec680957319c10e163908143039e0f241b39451062604bcaca80f91a022e94aa38cfa825f02b413e81430c6a1c84097838503961a64a748921123e51448ac831318022fe4ab9954917cd1a661c281430d3255541c286992aa6050a34cc12f02860e140e580ad04fe1a644d689ab2a9204bc056827f0d3232ec1c48687193e19f407d8cb30a2e15148418f1d276e435234cc0d3070a050c09780ad0e42543438581cb0c56187c39584830abe4c54067866f27c606ac3bf850b0f021e2c34287a90d3255223d4c3dd07ae138a34cc9e313861a644b5478b839616842d195488f03072c4fc89fb25b91dfea3485148e17050c39083850c6a43dca82812f0c56145c517870b0efe120c384477f8efe19f42348cd08eff11a4660470b99fe19f466e4385825e02b413e81430c6a034c39083850e1653a4490891f28a242948d383130676552c5a780f5123e24848d386290e5630041ce8bf9054e15249cf954517dd1c2e0978385015a09fc0a180d30e161e04241877e8f0326b44d5955c8eff0e1438581430e4251440e7862b0e561864a25821b01a206ac04c93e30eaf43b499a85148e1704bc31580ad04fe050c3858b89073e0e1c97f84831f0a091c741470b8286120c0a181cf0c6a189c98087eb0e621c9c397872b22410e160978b9707090fa631386290c561c9c39581a503560264ab78364825f04bc1f481432aaa050c097955307d3050c241812f0e1604bc1f4871b8c32512c2ae84d708791c2e30c90ec8e1352dc7cf468d8d1a1bec5d6468d9fc23e141198f3887d303e4056827f17020e16085851706c73ad41238e1e825f02b413f8143025e0fa407c8385136226bc1b18b8a8cdf072ca02817e870b050c1f480d3015a09f413f812f01f20e14337870909061a32384c1cb04fe09f4485890d2a911a360a183e901f21c9c0e59315280a033c9a4809727fe4c441ed83d7086919be0a183e901a602b413e827f025e03e42af83858e4e2d1c47288e7234e2e140e188e711ca0e2419680eb0a6e14ec241838517050fa607c812f015a09fc0a1866f1716072c3158c990c3e1cac65a85170e82070c3f98469194e2eac40a87ef24820fa4621850a8cdf0e240a180ad04fe19bc0e586270c6a120c9808679145d19be1cf86871702042c33c8f00825f034c31a80ad04fe03541c381b702861c9c241812f0cde32d44d189a50fe2469c07a878b195215441c2466f8286120c0698635015a09fc1c387270e820cb4aa389b1135e04dc8d380f52a2e14dc29e8caf070b44fc958868c855707740ef899f292225ca12dc5510a5904be0a1848301aa06dc056827f01a604bc65a89a3134a326c39b854b0cee469c07b94ed19520cb4ac4938718be328c24e9506825f09fc0978ca102cf0cb4a97412f8e8206dc07b91a3236620640c78779055604ba056c14302ce18d4aca825b16be072c4a3894518a2548c61780ad189630945db8331070a314c0a2836728050e1619881cb128e251456e838308ce537496e8c3684b70e140b395950c6a096c62981b7128e251462881430e4e15740568c4b184a2edc3a0833107020edca2b913d0f9a119c29e8805188e4ac433781110d1b06640d2814f0d1a0342337c48709264ce461f4385ab2a18d40b38c51015a56641988c2484b7565431a816718a202b46258c25066252ea0b3c63504b6059c1c2915916c2050c8528391183204ec07a80d3129625248d3862b18620d9caa58c4d148630e21c2c25b0286059c31a8c551292252c0e78721070a2d8487b954918323e8462682e118710e1685283670e42514462683132a8d096e07c8167828618d4069825b02ce252c4a48c27234e18ac61883252a963134aa98b610702514a0b3c25b0c56050c31a80d302ce19bc1c283310e125554aa588db11ba469a384c6190906554c5ab851728a611a412690c8870b2d541c2955282cf096c314862b0c6a034c39581671846250461689430e860cc48d3954b0a2e30d43859409187a54046224167836e186439387210e82059c1988381076e44f43e6853710821bf433986aa82cf034c496892f234e552c60e8741065a059a12dc63504b6315461383830c5630c4aac8c4c8667066caa1425b8286120c12d86270c5618d43378333129e30cc614894d16c60cc40e5930125ba53e428b940304663fc2337c143090618a431586350e56)) (q (ReplayFast.packedGroup 6 0x2e0610e8b7d8b9a17725bdc5950bb92de62e585dc95770a4455d4b77977a32da5bac59502612dce2c485930c392dc603a804d00a6118a5b7c3f507f6015c3cc4b6d83720e340458dfe96d70dfc39e926126352da62ae870496cb1cfc23a91ec96c7072452b4b618e4e1c7432b4b5fa4e249e43fa87a496bb17642ed86b88bc3172c2f04b5b842e17925acd3df033a439a5a9c745037a4e3a0b1c15f02c63b52576c3d915d92d463a2873b19712d2e0e48d1c905b0a0c4164b4989064662431c53910c52c0e3f58b028b5f18142d7477f8e7e1dfa5a2c32129652cf63129240893f1a6c24f4b398d8252122adc6bd0ab52cd635194a8964f175ca384b1587264bda1ead2bf249d0a7e1ea829e852f0a5c9094b0ba57e4ad2537c05328dd17465378fea836b17440da4aa58c962a92584c50d0a292bb62e785a694cb2bb45324b03a1de2bbc878823b1ccd2bfe2e385bb0bc12bee4f089ed09122752576d0d915da38bc11e8e4895db09545764add810a0d5c0748156958745ec21a41f980a207e252ccac314b2412a548ca9115b92be632780cc95ef1d148ed8f6295eb026c0644af18e8a47743224aefa1de08f48784aed8486095c7984a9195223cf41218e3a95bb3fec74b823b1f55296e903883914b52b567428f8704763f8a569c2391b55002e025800a959f08446ef41f98ba207e2564c5030a692b167e5823d20992b0e82584b3097640aa55ecdfb156b373411e8de695072a0c8148ab51be52a0e5418ab507fe37d2541ca831bed2ad62018405204d2ac66fc8fb5040a3d52557d035205a10046fc4a8995124102555d045047a3f220b7c1bd02dd2a962e3916a953f359c28a4a9d9c023de41028fba95370c7c5814a91847a48b2544cdf9080a40b2543ce31080238ca2d7c5ad0b5d2a0e200903294ff404480984011be129ee961902e8efb1df41248e95048e1df2538cf5104aa398251bca3714e129e67e2823d1e9529ce7a6823d1f8d28de86c8fcd04723d62179ca3705e529c67e19023047a3d22537c74522c129b61908c5a94d7145c515d4df0a292006190955a8eeb200451542f38eea0bca532ce871fce08ec7c44a6383820cc404cc69501312006198880094c307240e088c6945348ac51483311611297e94c8475296129764cb88b7135252e44d24a5b8e8e191252cd10f1dbd295e921913a94ab0cc418f88ac94970724523c749248d290e8d5954d231528f626a8516946f1dd40e081bb159d28be28b84970a2928b686686da94572dd418e8ad2945348ac63e4349a7e2063c1a44a278aa61bf2512c6770a8a4b3a355cd490d55018e19686950232018a50fc04b03d1286644a89a3050a250250ac31b18c9284e29d8b82941b07242bf49e38cfa12f24e1d1030af924de3a09578922f245c548832d142d245e19283271441245648a937906620c8453449159522288418e8a7292231cec9f7490d838e1d0423b9448921722641438882915706dc07a945884c3192c130487988d22a7242cd3dd1519211e6ec84031f2d20fe07184e289cb03b49d284e4905311b44dd4827967a0c9c58c48238e4e1caca1b4801958e0c7c56247f187b60f5c3d4c483086d05462a49290829b05440a647918d121bf23c5ceb905923da23c0c09d08bd1dfe3a08743196102663a1879080bf026402f4775839206f40e18ac68eaf1714004471b8bf608ba385ce091c1a424c20090ac8d3316e4a88466f8b76544231ac5cf07e90fa60cd945483e3006c00b800d03e2047402f43858cf619e459942a9a79e0aa21a3d0df135a0cb445b42f3963206dc5c242618b6e54420adc7310e5e09bc1388e78828b1cc43979505178620a20a1ca4d08d22912098c05707f104be34a83eb1bda13d207cc5fb0455035604281b281a711a44cb408faafe54c40a18483011e18645ef871b21d9023e31a8143011e120c39387310e5e1cac31381cb260244843f5408f81aa023c31a946101a603e431386290c56187c0978313160255c4098832715dd04c63a0827f16222b1c58a81bd0fe504be097827f15e20deca01412f963e54bc56340f995fa09fc58e40d58286035439081cf28a218ac241821b01a206ac04c93e30c321cac5ef87572895035631a81430c56023c06a8b25167a11a40e786270e621c9c397872b09064c0409840d58e42034c0a181cf2a1a5144189808f01aa03e487b86270c5218ac30f872b09061e2c2af9315019e1a1433793e303561dfc28587a90cba4b7446988b12b1a22b207cc143214a0e740698635039e189c315808f0c3e120c98080f9164e2bfc59f8ad50e8206f43f98b3507d2033a07cc0d30c6a023c39081432a1a42941b380d528a20e7407c81cf0c4e120c98083130c561cc4393872f0e5604bc098d121175904bea978469159103e639b862b0c3e2c8c57c88c9118e2c242b783a7234e1a5c51f8acd166e1acc8db917881ab050c24186350286073c28b86270c56023c9808a2f167219e459384690e1102b60cc928e811f04bc056827d2b2a18d407c80d5025e02b413f95950286023c8ac8cb7134e26a4098814522b209fc1c98c8304420d9c65881c30e8226a44d381cb0e4e187ca9192dd192a119c3f98bab194a205485a87bd245e32aa098c12f015a09fcaca80d5011e45644d489a702860514aca812f01aa023c8ac80ad04fe32dc31a8c9d0cf6) (ReplayFast.packedGroup 6 0x119c230805707e23154280881107ba0f841e785670ad2340c6c284051a2e31043cc819d013a17742f1821b27be35bc50c86c1224210da02bc81107c2104c24c80570b964dcc62b40579022104c24c83cf08ce172c02b44998ada15a42338aa880af0fec0068057220e12643cc4c559022104c62a4c579b0a101468b4c558ada15a462b8811079e30f42338c5518b614d40d28799093219f46694c5b88ce20442b6856918ae27744ef83cf0e4e486c3604c59834606ac8a8853498af20441f084671726315c395872708aa4d342844c5788ce204462b81ab18a5315e23383e11726204428487251896314e20987989897069422b85349727141c28281ab0e56118a33dc56b0ad215bc6208cc68b6710542d343e18ad615a41f085b3187a19ec6784aa188ba117c39581ab0a191f6e0d2853487c31f6c1f083cf0ada15a46298aa107ba315c5c98ceb13fa312a62bc56d0ad2119c3cc845d034a13dc9088cea9543314c3ed83e1079e15a42338c5510460f645508799188606944fe86bd0a6931562338c4f0ada15a42ab8cea98a716cc33e8c3c955311743c0862b155211e46744c5188ba117c39392a0989f14b42978727255131362e5850c8fb715bc2b48c3d0b662e4c3ed4c4782aa48ea5c9c3e10aae1af4a56852c8b670f842b7856d0ad216cc4088b93198a32f466784930aa636225c9c56d0ad22e4c6234c498aae14b25c9c467079e0f8440885b30ad2145ca568b930f3211740d283d90a5e310c2a989fc97272044a568aa18a2e0f84393825a8b6730f42b585690b6619e467845b3987a15bc2b485b30cf233322d9c467079e0f8462485690b661e6422e81a507b213dc621852f0e2b15444e745b387c2312439385b30926096a2d9c62b0e4e1cac23383cf07c2312438a870f0ad2273c4e88cdb27aa11e424e8aa10a5a35fc29a86710a6e2e4c0cc81550536321c93483790f7a16cc42683e70db6181421b4c4b893a4f52624c56d0ad2311e669856d0ad2119c1f0856f198a0f3c24c879908ba02949b044998ada15a44ee856f198a15ac67389df0e4e4f5424c825a988711743cc84f707e2069436085349047208c22e46c18d821b142d343e18ade15b42b48811082633141f08811082615bc2b48ccc87c30f3c1ed8811083215a42b78413137616c41f08c3d0ace19e46678c430cf632f2621c6bd092604440d181a70a1a172c2ee944b0e961cca408c56f0ad615a466383cf187a119c40885690ad633c4621867919e5310e2b4856b0ade497c663481199de54442ee84790b962ab4369c09d08c50f862128c430852361c408856b0ad20f8462184250852204461e856f0ad615a46638d871a4e06543878467262633c46548d6d222602d43a58aad19e603343698b3700c20cc49224c45aa2217742e5846287c30f846774c438ad220442b58405166e33c41968719031a06543879118988318aca884811987a15bc2b485570826154465e87db8cfa333a31ec00f276516c62e4869b0b4d15363a586568a0717cc2fa852c879f16ec1e744a187ea506468b84f71a25122e0708d78879f0f3c61e440d8ade15ac62043cf879e16dc6c38d4d04aa349a1f0c63d1ad90f3e2c8858f0b1a16a42c48567080a0ffc62283cf1a2e363c6818d572872014c01e854d1b36140c20683e10b62129c25a8d3f232e367c01f80e30a4e00a405081b302ee4712206c0530b22163c3eb87e1081a365c16e8d3f007e038c20b8028879f16342c4856b0ad20f3c6848d11007a153468984a109ee34141fd84bb0b6200643ed9187102213042458d188a9b15ac2b68c42879f15ac2b683cf1aa200f42a68d8b188712bc32d8c43103d153616e8d3b098e4d8a245c6d10a990f3e2c4937309ee0f3c6a9858926e613dc12a8d28879f16a42b5856d095e196c245875b0fb60f841e7803d1a4131162db85a90b1215ac2b68d911ab6346c6d19373007a13dc6ce84af0cb60f84621d1d3091510362b7856b0bd61032620c07f081d30fe0718028987b35d469882471ab930ce3a683c4986317ac2084c2f8e8a15f2615c48101364d548734c23a99e091c1188e549843436c0fe4c15982a0b741638eec983b1a7c2854c1987ba125c8de4c1786aa4bc260aceab05923d82609c62d21ce301e60382769823164c2c585e2981b19a41574c0b9816276433d8a0a981719f433c89d68cd751f487346678cd6199c3994c098d361ccc335850c980f027c116405da07a172c098805d21cd30162e681fa97f7198432f873297eb085c8d44bf183720e34045816a97df1b04a904bed8d7e0d925f5c6b30a7e1b525f4c38307712f8e081810523792f860e2829106d20ee25e9c73b0a8a19f435a92cd0aed2f462db85dc94af1d1c0e4847514ad2f3608c8fec978f1d145e346478e7e11ec5e388191036210441986a50e2e191a5e3c1c7247d2f160e58bbb890248125dace13059238aa5d8cf9b1e59140e281805b07f52ebe19291e0975317d420f4ba78ba61cca5d2d3f30bb91e462c5859b0f212e8e5c085e48c6b475c13d86370c691e4635d8790973f19b401491bd00a209ea52dc1c514b52e6ea188b8e97330f6c1eb843a972f07141dc4b91838a1d1c8af83b8971f1cfc32348318c3a10ea097c6210e7e191c4188837100a04ba5c6c5b90bba16549b2412f8fea04ba5c1c3db07ae16742c7861d0865))) (q (q (ReplayFast.packedGroup 6 0x2b2c1c686cd16621c5408586870cf219848128ee71f9e2c3c162834d20191c5659886cd0cf21a1c7ad470f8e9e5144189864115962cc4a978b2c8237044c08d9391036519063208b308ddb0e2486b46d7838e1dc2320d159166607343438679071219045828661161e05241c79275165e18248429025052a0a0c50d8af3269210bc8ad46418dda456459983890cf21a1c39b81cd07860f2c1c7874f161e2cbc35a86090dae2154419870f15be4a9c579862305061902387c32b051e406a376d159166619e4343833515be078433d8b2f1eb60a3413e8a1b10a22bca33dc28f1eb519861b9834881ab089c04180d4840b080c1028df08cbf2b3c7d946598e4e1cbc39093f3228118ce14486230e8a2f1c23d91608c5f06e48ae45b38eca02322bac435175210f22b3c5990b221772293cc1520ba0b1478344c98b26162c2ee44a1803e003c08341638382071450e416182c6385c0b08e5a8017075c005449d84324ee2248c73d064e20d43e68c1f0f95106632d848e86930c6c14e86970d6a0d2441e948086931ec43de834887cf2c9c053935484b715240de92ce832b14fc425418d83360f2a06dc80b1005032e6d78dbb058e36a2057c5cb07e902b60a980ca80af0634293856d0ad215bc06d8cc500ae119c057825b09ee06542698b230ade15ac2b48cc7268e4d544de89bb2872172c36085dd0a6214b4056805d152e30b49be80671a1a342c12f8d0e832b02bc28b825a815f036c0c68527015e441c006903c815f15a406d856f0a4e26f44dd856d198a15ac663805709ae137424983e508322c2c34f81a3015d0636293856f0ad2036c4de89bb0ada33142b58cc700ae063412d84a107ce44b426e849d264106362b480db0ade15b466280570ce61c640c681950e1e2c8c666851709ae230c319857518cd096e06d8c572872286206dc52708ce036c248825b00ae496c37685510d1512660e783c288ab16e42ee441d883a0cc418f8b06883b2c5c1908c5c84b715a412d856b01b61c64387840d19e21d2c3a78cf31952353c59b440d8b1a2dea12dc0570cc6036c390871d08ce104c22e8c4b0f31036e02b846701b6196412d858d0cc2198c2068aa1083a312c6208798883b015c2c687190ad6159c387856919aa19ec317440d80ae096c331840d0cb2036c38c856b0ace1c3c2b4846708263354269862f08aa2e4a12dc40d0cb2036c02b856908ce132420e825b09a6273c29393d50826310a12dc52708ce1964264841d081a036c2b385690e2a096a20ec3dd07b60f64411425ba7aa096c24c86c10b4e10743cc81af0b661cca264c40d0cb2036c02b856b0ace15a423389e919aa279c26484d317260fc429393d50b4e197c392872d174a1844888465f8a1206ac0d687990bfa1cca317c67f17f633cc6788b370752353c654440d881a12462b5856900ae19cc38c818d032a1c3c6788b37065a471c76180f500c2019c5ce93431559103632c80db00ae15a42338413189e31441ee866309260fc44e7840d25561b1436084910b7a10ca206c0570c5e103232cc65901b615a42b68cd313ba277c2b58ce700ae119c3988bef0826313c26684330b7a4f54954865e8e6315ac2b4856d19ce104c2b585690ada339c23385cb18a1197e36085a7083a14ca32cc56d0ad2036c669856b0aa2339a06dc4a700ae1a1c2b585690ada036c673805708ce155c2b585690ada339c35e84a7082651b43318c4e88b7172c9b940db88b6036c25380570b7206bc2b380570ad615a404e8aad08f233bc3158bfb23ea1a0a319c4050806360a2d9c7250a02312a22dc45b01b6069490881af0ace015c5fd84a707c1116e39580db0356116c28694ad0a1515d61908ec28923170488380130b4d10362dc8aec87c316e434143cf8c660fc423140dba886015c2b5856d08ce0f3c1f085750cb219943318b9308aa365c6cd8d7d01b612443fc87e7081a34b22bac72b29e2015c2ba85b927a90f861e780570ace119c3cc846307c20fc42ba85b907b616ca2bac56b0ad2279a1e7c467079e314a1f0cbfb0cc6197c0d68508879f149c02b846707c2198c39594f10c5e18cc1e785a68a4f16e402b43e18e562e4c284845518b10f3e3938467079e068c2098ac908bd0f3e00986370c5618bc39887270e56129c02b856908ce142c2848455220e45b44fa894111e611e444a83cf0aea149c0aa8433130a18741ba82830dee35aa1e7c5a3094e015c0cc92110d15096e2ca859907e21262065c14f0051015e40883e1079e15bc2b6856900ae33144dd89bd04b6286406584a107ce1544249849d8d3e1066360849d0b4e106429644a19b1e100c68b40cb87c215a42b7805704b628642b68cc510220f3c23393210a160f9c0cd81ab019634b468b80b3152d127624e8aa884b715a42b780570ada33141f085cb0942096c554c69b29e9096e2b4856f00ae26f44dd856d198a20441f083cf187a0fe436085a7001a1284554841904b52aa62b4856f197a441c6cd84af1b0912861fc800d10220f841e784870926441c25084051b0912669ea845d08c610740d58c1d0b4d015e62a881100ae127424983dd07c20f3c23384991432441c209801327aa117250ccd8507fe363a24cc8110826015c1f88c551022127424983dd07c20f3c2338499220e004c9ea86c10f32069429984311a5a355c12a8da28933) (ReplayFast.packedGroup 6 0xd6ea5f8f8683e712042f28b070f6a120458290fb0bca286c1d7939b0ba60d6c399874b0e9e0f9c98f83d9048a091c12481f326da0e6474341f38626449c0f9834d007e0b443c247b58bca286c24083af273643ec2e9835b0e661d3c5828b0f0bca286c24090fb26aa0f9c582847d224e4acc1a682452af50d6e50d83e70bfe286c1f38b050cda0ebc9cd83d906b50f9e84b83e704f10d6e1f385d721f6049498f822d21fa0d6c3da4b0fa29a1902585c36d14492c1e8dc8078960b475c95d937e95db3bfc7c482dd21092b7e56f82d90f352b7e56f8ebb05863a9256fc2c105b63daa568c55d09d514a6399852909451b9637886e50e652b3e0e181c91635120624080788947199c2514acb8cae2b262e591b495770c9ca2b4aa9861e174e2e986a326e52a5e0de853d236112062f285cb287246d4240809d263e4a343f54a1d8a9206f49114a1b8c5655aa293cc150a4d210e42183c894333c7475a82c71de5273e16982cb210524d6a6980ff15a117c62f885f72401230e2c59382917b305c1df873290a30c64607484b96ee2ef455d48358bee20d2421c19d04f5046e08d8b12906b4db4114808304f5208e08c91291799204604d827a9017027431584810f31200e0e38baa8ff30e9434b88248f870d9c3e1824528211f0e4218f5904a2399a3e0c6a31b4d1ede80682c51dcd149e2938f928f6b06cc06380788f63113c9aa47a3889e0fe23cec2c705b20b74775479b8f360b1416b905a8f373c0415f8ef48f2307ac13d416b82760de40b5478d8c560fcc23147859c363b541238ea88ee334ac3b88da104aa35523b8cd550f0a36041d583a926b61dc46d247858f1a1e1469e82c11a6e35ea3c6c7851a7a0b6c6d247859aaa0eac1d692d3057e35ea3b8c3ab075a0b741638d3d25a635ea3b2ce8f07fe3a2a398c57324f51c6610b827a8e2b16542c685e28e1f026c36bc1cb1a811ab604d821904f51a9e24989348cb3182457846478f7a152409d926506f241ac12192d68c8304943519127062207ac19f414f829e126c29740dd81ba04320c5c21904c209ea061c03f187d02f605e818b0185179e1d281170f19149619f830e85f315f49428524854307846e6411b82362cc212cc38723f1046e08d8a1b0c822b2c04586a7165e0a5459682a104b22b7c17c806922090be63538b2f0542096456f811b143619045658b2d247a2ccc3a682950cb2022c29b853d16561b5c35e86050dfa19cc32342a18236286c3538b2f0c822b2c596923d166619640458af30c5e1e1458785370a7a0e442f38b2a84b30964302811b14361a9c597864115962cb491e8b330e9a0a549538b05070e47e429b853d0f222cac35e870325620e44587822d25c60a747df823d1e89096608d8a1b0d4e2cbc3208acb165a1cfc14a8659011606e4150926b16422bcc0538637254e09ec3ef8b0503c6087c34b8387063609643cd879d0f6a1dbc17c8193017d1a9e32c811b14361904565808b03721a9c23e8b2d16421d045d580931032206c95288410eda01a433d8adf15e64a9c582869706361ab2353c6590236286c3208acb0116145c749467b8502024405f46598236286c23b8b2c878b1d3c1e243858d7e458a08dc11b043e073c32083a90cf6026c8f9942f04f2042c390808f07960e1456f833b03c20bec7518f450cb215c61648f5a870b19ec0e7811b043e026c13c872107920e141c88b0f07962cc48f98b2f011e187ca1781e3254e0854582914526a2119c3db8833171d0e1633d811b043e026c13c808f16621a1c1c285708cf719ec8ab864115960e1c579867b214a2cbc1418b310d0e0e14812467b82362bcc1108b0f16620e4459986870cf21c3c59782830ae339a411d8f5a83cb1d3ca28411b83ca2cc434381e5166619e42b88af3039e1904565811b07961d3c5968b2f1efa1824141846720a63f3c2fb9300823715c4579811b066a2b7c13e92d48ae30794599811b254e2cc4343867915be078433d8b49165d079608d874d2a1a2b7c0f2915703c20e44353808f0ae23caa353d50d013609e42b8d12f0a2e4c7c9b690ec83cb046c3a6950d15be07940f08af304fa15c459790a507225414795457182361d34a868adf03ca2cc430f8af304fa2cb423a8641159606f439f91ec85eb20747f541e582361d34a868adf15e609f43208acb03ca2cbc31182f50ae24e5c5958b2d0a7a2d4a17acb3103ca2cbc08d874d2a1a2b7c579862304fa190456583a906562cb40de82f516a624dc29e8b2924422caa17ac1cf08ce11bc9028b2083cb046c3a6950d15be2bcc13e90a5072207847958c110451046e0e7864115960ea445e88bf160a046c599874d0e2a2cbc852945102160d9c1c88313161e04ec14e83450f821f0c3da87a3256e2ca42b9871905ee0bd40c9811303c646e457980d503ca2b7c5988b5d0e621ccc34f869b237e0abc14e8fbf1fb209245d886a68e63187c04782668e332c1434b8b308e2b073c08d8b330e9a2cc41e58313160a1c54587829d0c822b2c09d8375068a1f04420873f287d1c5608d8b33029b1d340e783910791046e38c870f165e1ce458281cf0c822b2c1d488bd117e0e343048715051e0a0c56f8af301362cc404786970636198433c827b161e078c36e88530f6a0be408d814d283d1c66320871915951c5638a8b048e33152459647158c82)) (q (ReplayFast.packedGroup 6 0x8c2ce8597012603ac452813503420e3c1168b030c3a304c8ec855903621b2c10b9121060607ea0d0c5a10b1e22bc95388d5114e234434283890cf207847c54135839a163c2ce93df0c3a008c2ce9177071e08b458140ebab02024e04980eb22b223f2075c09301ee06fc29b83d907ba03ac6b392a722b223b446c832d0232019409a8779103215ec47a40eba2b22382049c0f7143616842c781a10d0a024c33c80eb254e23844ad8389074a49d4812829512d10e96011859d07b20f6c1c7822d1606308c217903881d7465419681bf0a6e0e94032838901d624621d2c6790b42009c6ee838903c2381c46c817b071e0e92049c32d037e286c1ec83db07ba27244b880931ace4a9c4f29195124a046403281e1051a04d44118dd50ef610fc8f741a183424a9c4b641a181ee46548cf8921051a0a820b5c24d164206840b543a5856636f214bc117074a1e3c975416b81ee286c0b58297164e246214bc08b002a06e429b801d00ea0a5c04984710db601a403388a68db736b44e1828d0e76249214bcb23121d05ae07b808b037214dc50d92a7052e05ac4e488bb071a1cec23b8067176606444e14297937a25944648647012611b403380bb0ed61de409a832113f505ae0dc8297071a024c045853707b60f74238873b24b2270c40b914702d64f2c033868d918a311c4594297a54e25c44ff88d508e2282c3a08321288106860ac824d164203dc0d0808b0d1a465414b89f71192246414a80651b590a5e07b868d232a286c0ac81a116ee1a3404581b90a6e2e4c2be88171036451c41991e9052e0e441c387ba852f24244c5829712f11a360458159034214dc50d85a1004e008c2ce92a705622c141168b030aba10bc36d8b770d1a39823ddc08b23f236cc466806512391e1e3c393ca8343008c2ce81a127be0f140ce8391045a47620d0c5a1004e16740d092a705622c145bd41a18e9a008c2ce83db07ba06841e483910dd208b459687db23b1068631683af033a068459b90e70e660c0c2d246db837226f44c388c913a215bc04983a30276191c3c792868c8f0f641ee8117023205a64b28d6713bd03de44b864711361d3c5ce80230b3a03dc11691d9033a0f2458186fb073903de323889b173a21c42c7859707b60f74623889301ee205c0b485e3254e21f43dd889e82d32e744388a1b11120e44a1488a281ef2e74438838707ba0f6c6238893027a06f429b9147105605a49e280f711461cec35986db0db2181412a824f1e920b24581834d1e89191e323889e81ef157444580f710d91fe643e8d67111d191e3fc888107461d1429b8b9d10e206f450d888908de15f440b882b228e207440a86210ade2d4c43a92a710fa191c34b88a3104a155c35b88928ff31d1429b8b9d10e206f450d888908de15f440e86210ade2eac5a98875254e1fe443e4b53851e2d4a5d5c3dd07b6311c449813d0d66228c1c3940d0aba222a5ceca1b111215bc29b83db07ba2eac43e83a5113e1d0434b8b9d113618842378bbd102a1e543588d7f11261acc2b188a2977b1d042bb4b9d8e9e456487b91c1173a228a5d5c89f07b20f746b3888f0d2a1d049538875143622241958bab113611bc8d2857697574a9c43a832b22b249d4451836710da070c07547bb912e1d04939819d10da439c0f187bb101d2e761b3887d069222025c9cb9313f61d145014b938e7e1d044fb48318b1e16741eb83db10612e3e0e6839523112dee10b8c1296ef11c423d89c096db23f4a8588a4969323846b388ec96430f6c1eb84351732194c5904ad39b662b4c6d44b2187b60f5c5908434966f008c2ce87270d7e08b413c4b2d804e0074011859d0b2e304c116815703f647640ce81b103560f2c1818272965718848f14b27851a022c0f08e28960b1d341c89537231511ce239854b0a922742239c8eb0a8a23d212bc3d907ba1a5c34a89571ace2672126c473134a0f6c1eb824d110a286c4cb84710876071c302861913621cec58288171056095c47385d7134214ec59342578a92095a582d25926822c12594c5d71341093650d8997110a11cc4d28471038e14dc12686050c3226c439d857d102e20ac12b88e70ab22684593c38925d1095e0e3873b0afa205c8a383db07ba0e345f88b6d143a04e44d086b10a69093659385631362269444281c71436265c238855913424d0440d876d102e20ac359873b0abe26644d68677144a2fac12b824d25052c9e29b88e71436265c44289a508e2071c04983d707b20f6c1ee808b135a1d04952857d102e206c8a3876d23d24a0c4ba8c4713424f2c12694a31d192c8e034828d1b592c5e07f867d29d511ce4428b1708e52c8650d8484962f0a544d446d58cfa1b52239c88508e6019c45b4473910a26a450d899708e6024c4d281c701821db440d8bc696270f6c1ee86bd18912c3e2ac85d6943718dc50d4b0792ea1acc62389a0960b26842eb88e694370f641ed80a708c91ed62d0858f07ae0f743418517219e427425790d489e3088427847238c5611722ebc14b257d174e23e845c89e34a0c9249270890f0f641ee81170232111a240c7232381111e4ae8d6713950f9e16c8f66854f0fac234945d09e215fc38b8487102a14bc3f7844683e712042f28a1b00f2026c58283e7237243ec2eb8c2b26aa1e64565874f256607cc19f9127054e0d348cd86172821) (q (ReplayFast.packedGroup 6 0x456405d48858a7a06f439d94ec90fb0e841d38093128521d61f58b3c90e327a4623898690ab188431189bd1436250a418c56311e9208e4f090a5111d1f6e31189c08f773dfc7ef823b1cf51e3e3c78251047239423c7ce3b047e3cf23c0c7191ea91d765628f548e331c6472882471f951c66118823b1cc506a60d487328dab0434175468b812624e22f3c14906b9169688f852c8afb0f641eb8f950e1615f42cb8d390492371a2bec3d707b22aba2bccddb0402558a240c6230c42271450d894a889719e482744498b8a287a175c3d707ba3c548508f1d0962434212bc7250dfd09364b88d6713c9055e12780d38c0a2bba05dc58f0b2e02ec06984830bb9034e4d283d901760f6c3c0899708d2024c49780950c4a15a406989b1074e0f745898157049a2684473853d037a15e440a87ef0eba112c1f585a513390936589802307ae158c2ba415781a626c458989a1017604e409e814111ce25d42b18393269102ee4d28157110a0bac0e38093125e02ec4d4862321ba2e6430291e282af221405d89a9012624bc31190dd0a6e4e3205dc093125e221404880d313620e9c1eb83d907b60f740ab8619049a158c2ab88e7134226940dc813d0ad60bac21b847d132e529440a881b103a1fbc3ae876d0896112408983eb133a143434789ad0e82209428f808b07ae0f7405d84011d11093606989b1034318645cc40eb8c320932069c25701a6120407581a111ce157c33e8998897b11f436d4481934a068447385370a762ca2069c0d30c0a0f5c1ed8467086d0bae233847b08e226a436d899681d7034c3028b99134a1cec0758885038e15f440c87791042205425e87ef134a22140e38093125e024406986050e7615a40d088e709020e9c00e83d70b2e00541ec83db07ba055c2ac84370f2a268423e899708921fcc4ce8d6703fa255c45b807324a6179c03382eb0a42378a25ec0d30c1226a2075c68b1332034c30289a50e7615a40d088e70902024c49783a707ae0f641ed83dd0daa26a431180eb0ab210dc4d0847f132e15dc85b8819102a215c41287ff0fde45bc34791e7242e0d9c4ce850d116e044c0d181c30eba506c29080f109791b5606986050fe11a2e0d088e70abe095e06986051731034e049892f074e12044d2815701a61a2c0d088e70bae268429d86d504ae26b236ac73b0ad24954412468b934a1cec0d088e7090214dc2af89990daa14dc06989a50e76495a069c68b1352269423380d30db70f641ed87228d1718ec1ed86db134a1c6429b868b07b21e04049892f0c46297236dc9a50e3214dc34586db012624bc311873b0342239c24083d708fe157c2178997133242dc42b86d48e3318ec36688308db70f641ed846708de1e044cb468b812624bc311863b110a43742e9c1c708f62bc20d0c1a1134916966b38957022e22da240c3db07ba1ad458341a182ae26b439b8257012624bc1d383db07ba15a40de8549239e205440e882526ae2c1a0abc093125e0f641ed861f0c4618944d485d3132d03ae049892f07b20f6c0488095110a265c068c47f0f01024e04980d11436265c4d28469012603ac0ab80d111ce0f741ed81a1188e268409e89b1134a1cec1c581bd0a8646c407a88b68343024c075815701a225d44d888e71436265c011859d134a1e0c23789a9045a47ca068c48101a2026c0d087188903073c9ef908884e7281c4fb8a03119a059c47c40d18136068413d81cf002a4e24068848321110686316858f2a21055e075809303422c4c8ab83910046167411692010136492c3a69451039e009c0ab8f40834303ac47389a50342286c4cb81bd0c0a11a430c89a90c42427a0d0c1a1133209362ae8b988343269407588e70a8e06f404983d707b62e643d484370aae26a423389a1185e04f440b9147070e45920b5d1472a5503ae049809b0dae024c07581a1136205ac50d89970396026c2c780230b3a0f6c1ee89a90c3a188439c8609049a07ac408924b188e26845cc83890a6e4ba442a80cf1066119c04793d2849b024c07581a1136226a43048a1b132e18842c7859d0c3a55dc5cc853707ae0f6c21b846715ee26920d0c09301d60f641ee816b1ace267450d89970136008c07b824d2302492c0f59577034109363878092834326a43108605134a1d142378645106e0fac3fa94db213d05ae049809b0dae024c07589a912ae072c04d80c9019e269403084670e8a22dc18c947481ef0f5c1ed8563087503ae2d08027004616748ac80eb01ee0ac41d2816a81ef03ac8ac80230b3a4a9c07b838f02d708b48f9883081ef026c011933d039600742ce859707920f0c3908d7724020e9411640eb81d64a9c0e5809b003a008c2ce8597267a03dc900822d071e0e946bb83c281ef072c39587210e5e1c9ca2891c1060205cc13940eb8136168401380230b3a165c158933d074a08b4900872128a24eec8974093849a2c840b5809301d603dc0d043a5871e120207bc5630b1e03dc2d0859d0c3a15642af85a50d160e922d2ca0713ee27b44ea8389038e1acc5128a02874b14dc1eb83dd052a0e944ec87c314b2302c0bd9024874b0a54304838921ae4bbc4e841b18f3a1e6a0d0c0f701d623e447a874511ea4a5c45240eb85ce03dc50d80eb11d223d42388b6c81d71d3c2ce81cd21ee4f7c60982170b49024e0b5824d16420ebc2d0801d0b1e) (ReplayFast.packedGroup 6 0x24c46e84478c4a1e5440a84690aed06863a081a082d714e408a81bd02d61482175d1a302d705ac40b4241891253520d0c31f259240820bbc6950d2e111a0a8c6210c4a251a08ac9fb022a280c0bb894b02a218cc44f415182ee252c0d082eb103620cc40a879f02a227bc08a8a0309022e4c4fd80d1138a193432292710c0a18241208243141647dc07b88fc8c9b05dc4a581150506280a0bbc2eb022a2e4c50184810342206c419809302ee0a4c3224177822a280c17588210fa6024c3048a0b02ee482447e41778ac605da0d0c115140627ec23d81a085d727ec07589d702a227bc29c81151726280c5e385770343227c23780d1138905de4fd80eb13ae05444f78539022a2e4c501802307ae05dc5e38577113e119c068857482ef2e6440d88330c0a04545018481172627ec2c7859d0c3a05dc44f80d1138a11bc3228293113505de23d82950c8905460a88b0f11f905464fd8b1314160f741ed8c47131e04545018b93037a0de43048150822b27ec07589d707b60f7408a8c471626263c50586b50e7605dc2ac88fd037a0de409d8b1682ef27ec08a8b13141603ac4eb85450f6904564f7817713f6045407589d70a721ed20bbc1a1022b03ac2d0858f02ee158c34480eb13ae045432682ea8b5f10fc2d7464d81d6145a0bbc0eb13de16842c78683141615940bb8a0b0b42163c075868313f6275c29c80230b3a0f5c1ed83dd0f52181425f8093017608ac852817b14b2302c61144bf8e760e0c810919325d105de4fd80eb13ae14e425e89c5113e4f1c40c87ff02ee193407589d701e2278a0bbc4bd138a27ec9e388190ffe1acc07589d70a7219740bb817b13f6071c07589d7097e12bc96792730d230dfc05d44bf81e203ac4eb867d097d197607589d70c9b145c17545af87ae0f6478684af1e0504560758027002a0422075c11501d642222cbc1c328bd15f62348475138115862b084ea8a431d04407449180e615f21e6c74d28a10d1e1eb83db08ce10d2126c3d907ba1a544664115822a282c46a832d049a16842c7868507ae0f741a380bb0e8607041bd83b7276a1f44078881d09d614dc81089fe868f163c08a8a0b11aa0cb42d08685004e0f5c1ee834709220cd44b882b10a4213ac29b83cd13fe1d042bd948b103115567508ec5058e3b3a290c0230b3a0ec4049822b129e005401381070aaa27cc32685210442264c2b6c38f0bcd14861ed83dd0a42165c2d7851b0ad9193626a817b0f1e2b522d7cff7058e3f522cbcfef058e3f4a2b6cfd7058e3ffa290c3db07ba3cf479d8f3709aa1482248c347004616741d88093045604544a7858f1416235419685a10d0a249419d827d03c2124479545218a363cfa248c0230b3a0ec4049822b129e005446a80270442264c2488107071e243a248c3dd07b60ec4049894f0442264c62389f307b2359c4f2856d124a07848dd824d07ae13ac1e6849101ea157c4804491874e0f6c1ee8eaf1d3e3acc290826323590f360e189fe868f008c2ce83b1012608ac08a8a0b11aa0cb4172ce4712310b8e7e08f47047a4062151c6db08ea281a139c37f064e1f5209ac3db07ba1e549ab86b310e1045609a80bb0e7a0d1c1c4858f0b421a1408a88d126361f4440e827311fa15544fd89ef0a764082139c02707ae00541ee81592abe041caba4115822a0754a4088490fa61f5446441d58b42163c2ce859707b20f7434a86970cba359c45741158cf21cf41e683d707ba4c6c0e08d4f0f9a1f2424887110d221a4c34b87790f5a1ef430385af16d614dc27580f126560b94171818f022a075411e858706961e9c1514135826a0e2413983130c9a1b744fd954711f91b7639b827306260f5c2d0858f0d0a0f7400a8027026a041c2758537071219e443686050dba214c42094810e22096c0b4486d804616741d880930f7708ac581464d826a2344452952f119109ce1eb85a10b1e1a141ee8015004e04d408384eb0a6e16741c483db0c9a0e7462387bb0c3a09cc43688d10cf241c478f82d11f6121b62d0858f0d0a231443642738c1209ca462c32d289d21b647c88fd13de280c0db80f50d6604f43048a2c8f7704d4011874f28a20f741ed864d073a311c2d0858f0d0a16741d8809304560e2448e87bb114a2314464886d01164efa3ddc32d0cf21eea48ec8fd13de27ec44f808b0e7647da48ccfc11e8e08ec72c464d878a16842c78685002a009c09a81070b3a0e24139861d0c122bb209ac1350712008c2ce83b1012608ac48c891d077e2c0c2d0858f0d0a16742aa838f0d9607341d880930752007401183d707b60f7430e855f097a13ac21a81710c9a120c28a80a90ae606cc27f8732923b0e24011859d0762024c1158a650b1e167493a861c923316842c7868507ae0f7427484e302f62b52487d3170e3a43da3c8c09b0f211b6e23384690db627223f9c6250fe524260b4887d10aa4e822aac5550bad191e4fd81691192191c1ec83dd0906225c28a81bf00ce359c761832112c905a61ec83dd0d2a1a5c0b448f98e721cdc50148e78ada15ac4ed40d187b20f6c068468d87b60f7434648d987b20f744ad8d67136d1fe61ec83dd0ff109361ec83dd0232045c12646a98e820f641ee86a9264a233634b824c916f0f641ee89291ace24ea459c3d907ba1a5434b8b48914f18946a5425b84b64b3c0e188a49137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215c426881d0f2a1a5c0b4847108de40843fc80bb214a208c6b38968834306840ea855901d6302c2d0858f01d61a0c1eb83dd21360f6c23383d9211a096c24481150483090425e8151939223644de81511175090607582410afa26f2120c46707b20f6c1ee80d11542223c12089de84b7119c07583d907b60f744dc80d1097a2a844f48893048311ec57d41d5834205dc23385a10b1e03ac34183d707b20f6c1ee85d7032a428c846909b0a3626e425e8b82834305dc23385a10b1e03ac341811507ae0f641ed83dd03420754120825b0cee240448285412132422c244843f13ca2a844e4425b87ae0f74851909b0a3623c42a58904848316842c780eb0d06008c08a83d71326260c33b853f214507562d0858f01d61a0c011811507ae0f641ed83dd188e31444c989790cee42320d0c1770b42163c0758683022a0f5c1ec83dd0342426c8438677087e272406884bd114611e450341a188ce16842c780eb0d06008c1eb83d907b60f740d0908d0aca311c4bc898701a212f4440847b131506860bb84670b42163c075868300460454013801507b20f6c1ee86770966264c62389f30912279455089c9021216ba0bbc5a10b1e03ac34183d707b605dc605909082ef16842c780eb0d060f6c1ee8177032a430425480f70ab216842c780eb0d060f6c0ca83dd218212a425883d921563664861846707ae10dc302805708ce045407583d907b60f742898d671542068439b824102d227a40ea89bc8483045439b8241115e25840e18beb232615ea120c1150e6e015c011869702a222ec34681d5888656145f541518d2e05420d0c9ff11aa25c43a081c3100106560758c0a82ef0f641ed83dd02ee12bc1ff90a682ef16842c780eb0d06009c00a83db07ba430425881091e1d03de1eb83db07ba423c85f84af2189036e39287008047068435a8177022a03ac01188f511d611cc33b837304b5008e0d080eb01b6175c01189d113d214fc0ca402381b6175c0d0811501d6008c4e6853b05ce19844ae40238bae04540d087370d6a16842c780eb01ee1a0c1a08027004616741eb83db0cee151417582e701260ad411790671ffe0d0c36c8857086a207463c4151864247fa06dc537022a068439b86b5074603ac2ac82e701b605ac4e8895d0ad209041bc80931366111c49c40db8a6e156406d8115034219dc0ca815105c207520a8c2eb012615641978151127e189431189b9097a27b2197c5690cee1cdc35a83a32741054617580bb012619dc29b87370d6a0f641ed83dd0c3e0cbc0a88aa108ca119c0d585770a1a206440b871f108220ac78586d906260d9c9e6415182a21f6c499432f82820bac05d81cd0a6e1ad425e832f06ce49ca197c74f0cee1cdc51286d9038e214c42b8841103a1f1c7858577242a0c4c220945111110bae35a81c9161509061b6831f227906560d0811505ce19844b241898cee1cdc48440db85ce068408a818905d6277c0b489e912ca090406d819485d7068408a82e703120bac330895e8313239c08a81a10e6e1ad41d180eb02d627444e689cb12ba0de40a089b303121f4441286251272024c1b6836a85cf04540d087370d6a0e8c07583d907ba359c47382e702d627444e689cb02820de44d981890f8a1f4441286251272024c1b687d5065e0d2c1898913043e4a720c4c81d100e1f1c8e78577242a062421f84f486f3286c06884bd1272222c4ea8bc70c464632173c3d907ba359c473811503421cdc35a85a10b1e03ac07b868307460f6c33b82e713be05a44f4819509121f1c86090b3104a111442a89bd097a27da173c1a1022a19dc1ec83dd1ace0b9c39b86b505d6276c0a08377144a1b640e4884d01261ef492e88b685d7239c0d0811506e6218c34a86770e6e1ad451286d9038e0724426889301264d5c068893f0c4a26e20d0c17701ee045407583d907ba276448081a11ace27944ff8863161e27ca0d0c0f713fe0de407b81771202068408a824d01d627641d185690e8212044f98539054620543ca84871392286c17544878c4a253c1b4809286f303dc0bb8901161e0de2240c0f702ee2c3c480437981ee27fc07b89f30ad625c40bb89010342045412680eb13b20e8c3a0853905462054410879505d61f4c049836b863e1f52175c36b129d0a8e3a082a30aed06861ed83dd0d621adc6bf89f282ef05dc07b811513fe06f43a080eb13b20684175436b8c4a188c4e484bd140d06862a389fe82ef0564075847301d605dc45f817702d60de408a87370d6a04ec1d180eb036e121c0d0893906d626cc24080d10122222a240c86513a10dae2b788a6834303ac08a8093066244f44e8417787ae0de408a86770b42163c07580f70d060f740138159002a042483b8341073903de58980f682d7045407583d907ba05da07bc115211203dc4f4874107ae0f6c30c84bd137205ac3d4889282d7559440a88210f3e1f4c5f08093127e0884140927081ef42241a080eb0046167430c81a101ee05ac241889708ce12f44de861907ae0f6c21d853706d620c20b5c61907ae0f6c21b40f78c3205ac07b811501d623ac29e8341295603ac011859d0343024c1178517152103de30c80f682d718641a080eb0046167429c816b0ac608b428b8ff91f5208f4869416b8a7204544318741097a1adc2b583a307b20f740b588b311d223b46b388e10342) (ReplayFast.packedGroup 6 0x23fc1c3818882d7077c0ed833506160c2438f819b078d04264698a09064227f423d948c817705442c8859f03ba500405d861d146d02ee05d810902d601a4151818882d705ac43941098176004c00d807502a250040ef81dd0212096c56982a106ba066493942a191c6022c43f425b83be07742b68013003601d408482a1120d04260a881dd06ee08846f440bb8026006c03a81512802096c0ef81dd114204240e3847701761d9c3cf82b50ada26441108deb24e211f44e342b59142077447f808b15a50a8e0ef81dd071a0ddc483856d11ad0a3e0ef81dd06e60e2c43f856d10dd096e4fe818903be07741b9838b130a15b4479424d86de0e1c471424187120dbc4c8415182a208f633681dd03b61c9c3978721212e0ebc2c88ba4846f076c0ee90968343077c0ee93fc82d701a4035886a82c326bc1bb897282bb181458141519282057446d8161046e05ac0a8892d233a291c29e847508ee11a449e894510ee43e4498415d915225040d0894502ba05840a88a57125906860ae816b02a224b411b8161076a1f4440e894102a224b43a4815d02d64cfca298877178a24c20b0c16102a224b40ee82930fd618644a2416182d6054449681df03b608f40d08291052621dc4a284832a4e0ccc49888a91282514c189831d02c106860d08151048224f4075839884832534120853b128109060a8892d02d646744a0423d9282054449688db129a06841cd80eb127a150c11e8605097d08f60ee8b02846f054449681c1115107561628164834305ac0c4c1dd031206340cace2f046a3cc20c6c231048e39220c4c1dd261505ae0a8837b125904ce07a806502650586184892682bb05444968325115105460c4816b124e22a44a4832102c205740a8892b053a19845a2894d0f660e543d588db01ea4f5a0c4c16b124e05840a8892b03be077414e8f5f1fa208c4801416b82d60cd40bbc5910b32178a0b5c1df03b605a618583090e3e06320b0c15112560dc41b98169129905760b0815d129905860b08169a2b2236a0b0c8a9129205744a681590ce6054449581df004a0774009832d01ea041c2aa816102d23a9414e8ea3124e08dc19a878b12061864147894482d307740ef86730aaa0b1c1188ed082c3077c77482c71d4d057633c894882a3077c0ee856d11b6054407a88a882ab077c3cd8f8a82a3077c0ee856d02aa46ac4a6815d11b60e2c07581511279057646d838b03be009400988a9020e03d43ce8ea882ab077c0ee856d11b603ac49e813d004a004c1b38391129a150c454810725d603d43c4885702aa19cc2aa89410e764ba411b823d1d450556075893d03be07742b688db02a322144a040eb82aa03aa09ac5cd0432464208ac04100e904264918069114103de0b0815c81d7077c0ee86c906c903463a383ba8177024414080c081271d245b1405788ca1212013c2050cbd008e3938700803b072c8ad4015802a008c00e8619211100763f89088802b03ac00e80150a2e1242011c02713fe024c08481150cee1cdc01380d10ade015c2d0858f01d61a0c01183d907b60f744c3887d02d2311c4f4853f17d602ec4268135088a03dc85e842f218d024e013810900460f6c1ee80930a7e21c2049c1510212045433b8737004e03442b7802307b60f744c3887d02d2311c4f486b30db2214c4268841026a3c2c3128943064e024a0a8c109022a19dc39b802701a215bc02b85a10b1e03ac34183d907b61b3c0b5815110fa05a44b288c903120c844fb8f0b0c8e20f485e90af088a04d20a8c3d907ba359c075850e817742e4857842f2175009e08a8057021205442a28bbd10421f4c40c8841032a008c2d0802707b60f7413980bb02ee0ac40d08953188e25849a583a511c1068634b831b1e1505de1ec83dd1ace04242d0858f01d61a0c01380150a261b520a8c1950212015c011811507b60f744c98c4713e614e45de881910821aa419688d481a3042408a81510cee272406889fe82a3054425e908881a3286c4a780d1097a228c3198a0682d7094c7d641518212015c011811507b60f744e48979137a311c2a28bbd1372206440a8805108220240a888d90d2a1224279818f0a45054639b86970d49042602b8023022a03ac1ed83dd02d625f44ec8c470e6e27342b586b3021205444d98a1b01a212f449c888b13aa0a2431187e482a303ac08489d907ba0f6c011897d188e2734359856b022a1cdc0b5805713a214ec5de881510421f4c3ca8625127209cc049410987420e9c34540578046045407583d707b60f742338057021205ac4be89d9188e1cdc4e686b313a205dc4d981510aca10d20bbca1b06f20e9c49c415187ba0f6c62389cd0a76119c1eb847108de222c4ea84370c0a12fc05d838f214904262d0858f01d61a0c0d0815102ee07541ff84b101d6009c00a83d902123c320eac1a107b205dc2d0858f01d61a0c1ee83ff216505de0a881a101d6009c00a83d907ba12bc25d83ff02123c220a8c34701d6302c0bb84670b42163c0758683022a0f641ed83dd03aa4344859843f0a2613bc550815083ab15640d081770b42163c0758683022a12c40ea825b091209020eac53708ce0f5c1ec83db087e364c786817b086e41f430281d513e627a4238846f112627b4852869083ab110402b851f0912075412689ff0e82463415141d580ae0f641ee873717d6)) (q (ReplayFast.packedGroup 6 0x539c14e89630f822774463806313f1011e05d838f039a0ea40ef81db008e25dc09f897f0f8225440a080c10d2e26320a0c1db03be1f044a885730d660a5c4c0897b029606cc458811306324e7209fc0bb071e011c4bb873b02a2071c3f940c182a2189439d8569074e1e5440a9564808f1cec0e38151012202ec1b386b5051e088428989b50afe2f4c40c8815103620143cf87bd0eda099c132834b29ce02fc0608717031e050409f802b008e076427945138e76077c0ed87c112b24a5c45c428f82a20a3c3d2822124e10a3e39d8522830f02ec1b38151110e225443f873b0d6a088493887a50f4220743df925d030e15fa0d0c2ed01760d9c0d088951496220a0d0c0bb02a20684121851f13fa26ec1c9898504422d7c93884090f42156c3df930913cd090e05d836702a226544d7839312e608845af927108121e842ad87bf260e267a0d0c15103be076c0d08243038e1cec28f899512aa1f043f9899a848702ec1b3815103be076c4d189bb12c61cf43e08b9713ba1f443fa8874834302ec1b38151074e144c4d189bb0e7a15bc3129237172e1f443e487cb0fea1e7c415927924e214844c281a101d61ac44f382430f2a4ba428e828e8a434d5c34b89f88a2702ec1b38a4b038e02ec1b38151132a144c4b980eb133e4d04993881510361e7c3b6927104864a0a289c3410d9a0e6405d42ed82aa13c40a881cd0e9e0bb41e58313066a0a0444a886b113a523443d44f182a2226427888f7050205444df89f50176144c502873b0a42269c1c78989044249c43d28523903a5592290c9f50a3f02ec1b38a4a8a2702ec1b38151072a0e4c4d3898925fa08848a544f1913227d44df80bb06ce144c28f8a0509e2292c4d344f1817605441c88989011613c228fc08b2501144e44c828102a1075671481d51cad143e416887e89eb20b44c241a7834e067c0bf44bf8ab2052c24844bd8b6e187202dc05b27c112ce0458291240512be1c1817e8953021c300822a8923072c0bf4489a352439a243cf8b05923d7a240c0a5005111e62309354822b014c08a42f9827a06f417c410d8a0a4b4434d82b080bf017c01440e38086038c267810c88e7198c266918688e3173c5d34015802a4b02061c0150185111e00a86c0888b00542d840ad802a02b2221c015173d110600a8be287bb005493f43db802a2d720f8c01503e10f6600a93d487af005496e43c7802a4f921ddc015269d0ed600a93448747005498843a1802a45ca1c5c01521f90e0e00a929286f300548df4377802a469a1b9c01510bd0d1600a86b8823b005408e42f7802a4402014c015005106de00a85a6822f04ec07a81b70d2e045c14e82f70f721ecc3c487ab0f7e059416f823b06890dc6a61944686df0dbc1188e4e86df3ce411a8e3686cb0d94875436d9c2a0b7472a436b976a39021b4c24704923a321b2c24704923a721afc5711e890d760ef81db05ba3c8a1a4c1df03b63afc74f4347867a318c17241a9834e06a214cc29917210d0e1b38ade840b0804102415b8d7a289a0a2c15b02890aa62d182a8865f1d24506431f814a1e3218ac6bd284907263a7912482c707240b142f18e922d42176d40102a10a7e00a825d02a246f20ecc1d9053d0bae0de91b085cf0ec43ba41458bf60512154c69d05510ad63a094c885470e2caa342a188ee4892131c31d1089096e0138f211e8e082c6e6424d95563d4211cc1dd0c322c0a0ddc5ad0c1906260a88189050a0a244d341899216054205dc0bb0311058672282391c5102ee0b080bb22b20dec0ef81dd017646ac1b78972832f295412d896a82d71d0c4fc416183be077405d91ab049a06220aac15104fe0a04441410982aa05ac47740bb8312042405d81df03ba0e0c1c681610bce2392084c0bb03be07744d7810906d20e044c885e711fd04260a885a303be16440ee8109132208847e88f31058e1a147f4410982a202ec4d7827f03ba3f0c1508313017626bc0a8827f03be07741ae814911fe06ec1da87d101d627c42b5810912de04e405d89af11fe06ec0a883a7004a076c00988d3020e045c07a819704c63b02150c151017626bc13f81df03ba0a8c110899101d60d74084814913e204e44b788ff0ad606ec18a82a10fa20ed2151c0bb135e07747ee8a090662234a150c151074e077c0ed81dd062a41547dc8fdd05da098c0cb42978d621acc35a90b513010a3e3e4879f0fa20e9c04881c510760bc40cb425b863a0c7c467424194c2268c0e188b482d714ec47941558a92150c4f3410983be076c0ee835f06ba1c94a5a40bb8176073c0ef81dd07921c741af8241031102ee0a881df0b22167c0ee80bb02d604240aa825b12ce0a3c2b689510c3a18241bb82211fcd0a3e0848155017605ac12d88df0b22167c0ee861d071a299212dc16b24ea0a8446f41558b22168c34281df004a0774009815515be041c2b6824082ab04242c885a30d0a096c0a8828f0512077c0ee81550ada0a5c33c9024852f077c95e898c82ab077c0128013020e055433c879d11f6233c07a8ea8851f077c01281dd00260a3c44e83490cf221fc0aa856d020d096e12d829711310a861c68188852f054404881df03ba096c4658a01037e19844c480eb0ada0d744f588f7027215ac2a1838b052d096e0ef8025002649d40838adf0311042605d816b114225bc0848a0524ea) (ReplayFast.packedGroup 6 0x1e2d585eb07a6146c32d87930b0e1f9c3ad8006815b0ed401484a5015a106c044450f87521d3c14e44f585ae0b6477344f394320b74162906289e338b47bd815f1d4d12be067940501de0ed203ac5bb09660104257842108fe11940528074896718aca89446d983a128a0a1c14308da11dc5ed44b18aba4d62243ce03080241e2197c475065d0a260e58288836306c42438ea8895f1b4c5b844a38b76178a239c5b70bc1016602c80550365011e32d804688e31afc1c88700826b173409a8651071606dc34e823888af0ea40e781e501360d048f990a506a60214608822c86030ea418183010706106604281b287bb06cc1ee80de82af195411c40bf82ae02fa02dc15700b5102e0ab8470880f055c25743d782ae30321d3c1570a510e960ab84a2872b055c372438382ae22f206ec15701b903560ab80d486bb055c604434b82ae4f6a1a4c15717490d060ab866a85f3055c33342f582ae2fea176c1571841043e0ab810e8557055c82f429d82ae4fca14cc15722190a5e0ab8668851f055c982428982ae4c62073c15701cd0a1e0ab8382850b055c93b426782ae45d2132c157231d07d60ab81f48487055c890424182ae44da06fc15701bd08e60ab87328367055c0d9422182ae16e432b8ba483b7072c1eb41d99ece0ba479341d582ae016c1fc41d389521c320e2c051043248720dcc595037104f609e8a96837316342ef41a18c22195a0abd3ad02ad063e2af839e8313007c1164187801a4ab20bbc4830bc905b6146827d14cd001e6188007083105ae51d8a330a7628d20abcd2f1ae235620aac325167d0506667846d157104fe3f18406821b04642cb40ff8e762172065c6110c2e06da038c00f00e102fe1d4874f0ccd026618981e518c5011e06c84b109190096086811f0a0d00862dc93c28027022c913400b82ee02640aa813f0036004c05f833900e6032c34b8021001621ac48688c68017019c05f800b02a2077c01281dd0026011c07f810710de03d42aa825f069103fe05d838f072a03fa010c00b017605440ef802503ba004c6de8021020e0e541408c230cf22282065c013003601cc0058151119e050444e40bf8036004c05f409982ae076c0ef87c1027e006c0098073001602ec1b38099110622744358a631119026605d83670196019c45a88cf1182071404c40cb82a2077c01082851356266c0658241134602d449b41578036004c19a80be82ab002c0a8801b002621ec45680730283019c1408020827f006c0098313017d045e16e8ee882131af4a4f4047862602ec1b3833510f621ac02388a107220e5443f811710dd011e00581df004a004c330867910fe3d6c1d2804681ff2284330887e81fb401c82382c71ea103ce7148e57058e39a2010c1df004103ae22b84348123406c7a382c72001002e00585670c5611f404840bf80e6559a054c1c7017d024605d85a30b2245a42a68684804337349728dee801700840058477001620a4010c00b110e11a444a400b8152002c010815105121d143118091241902a6054800b004202ec0a88887114203ac4418395072221bc43f81bd0506088493882f50f4903ae0108151001602ec1b380f28153002c010815101760d9c07580a901e70a1c52540a982a2220c054886f24b2206c419885a81d700840e3800b02a2182414480d38c46478a048c81d178d00860a8800b0c4602ec1b388950512024401089a313fa182452d40218122008400580bb02a227f4479838f09e9024601080bb01220e54479409182a22254048800b0512188c05d836703ba034c4ca8a5b02ae4d4a069c8950016008405d836701a60a6447240d38d9a0544005828901760d9c14c8242815302ec0a8838f0a1d008644a800b00420544317898480c73b9c76882c71d45011e08387b68043002c01080470372054414480eb01760d9c045867b0ed2451c03189f1027a059407a88d280c702ec1b381df03ba2fb409c81d4808f18ec05d836702a2077445083910312220c06992308043002c07581510c460084144809122a9008639c80bb06ce054444886b30a861824417885a801705440058047004202ec1b380a901e6018c47282811495018e0e380bb06ce05440318281011619ec3b6881b0f9e496497e89af12e61afc15540f382a2024405d836711e6268c0b584b28153002c023802101760544054898511e6022c0758391037219ec4f389fd0ed204f408480c1a28e2fc2054c02102a2002c02384f101760d9c0ee81c70152238c14080eb072223bc47f80d3264d02a60e3874f02a20094031808b0cf61d9c3b4876d0fde451c40d9259015225dc4c8898124f21af420480c10a6e151c296897b092618640ad84730875030635e80bb06ce4f140b6813901fe14cc2a9897a815302ec075839113e1018e0e380bb06ce054404587870cf5002e023802101760d9c0a883a710de221c433889510fe06f42b780950c4a03ac448813d0a7a018c1c888a124b21cec99386b312224d2c40a82f9152e182c30387950cea0d7420580fd01e6170c005406381760d9c0aa91f11105011e01084f101760d0411c839c804302ec0a882ed03420e3c1ca8021114226444e389fd0442071c93887a50ede44d403388d2804302ec0d0838f05da00840a8825d003602a41b383a703be074c0ed8187008e26ec43489850c4a088493887a10f7e))) (q (q (ReplayFast.packedGroup 6 0x14542e686f1166a38f420e8c5f0a7a2d9a1e9cc27050632da1afc1ff06be1f0c2fb82292606021404783c3817617642db8651050a06da1afc7c30bee2a3c61984bc83ff0bbc1e2933a81af035c122824b1c59075e5a3827f1685035eabd8f6c80ff01fc1af405185a20b547ad401b8a2a2cd458040158082014400d8313093a00542dd81d701ae0f149ef9123033a0f0c1e993f9069a0e440ff43d38b76127400d83130552014402085d903ae002c06b874f07860ddc32b8421036e4f7c0e683c50c061aec363839c8787010400d831301ae127402881d722462d642cd87ba81af127406b41db9eb643a482941d78626120c0f28333160208bc1874041893a010406bc05100360c4c5808b35069d01ce3be8a71208901062dd85dd0b92014400d831328724d640208499090a076a020c5bb0bba01cc00d866f00a20aa424e801528724d6406b83c300da20440eb842b0842031402083c189ae02b616882d521d501062dd85dd26b201041d4829d078216542c980ad1f1a07fe34281fe81cf38f47d78f56815b16ec2ee859507a616642ca80e7005202b404481a318390f4e07885bb0d0a139a0ebc3c3075216ec2ee80d7053a0f0400d85c900a20054a1c93590082075c22480cf012e50142cc8593084a107c1e98530889310e426e824e878712142dd85dd0b9201449ac943903b7075c87640d780360c4c028871d28a2448c60b8b0280e7006c18983a90b260144258874d28a20a7424291230a39014600d831300a218645e8807307521d3461986e7053901ce028861917a2172402085bb093a006c18980d703d210b4a1c9359153224540eb863f052a4102028c5bb06120054078801b0552035c028800b00820d8c189912303b501460058431085a4d642dd804107520c24328864b06c602fc03982f500a2139a184cb730bb9035e00d831301ae0794a2881cf07862f443798b7281af10b4199801b0626127406b81df06122c0206bc42d0666006c189849d0b762c0418780d70b921a74065440f833e06bc06743ef832e26ac45a832112a90f46044802886c7176406542a980360c4c03c82a9093a010425185c910c2318a154c1e50bc9097e223852c849f0b4416a8fac845f1c7c395865683ff0b4416a82bb1ed507a606b804f00e5076616882d51f45075e02084c30a2a1434537833300e505de64b831d18d5035e18785c90bb902368278f55058e402200dc01b043601e400d821b264601340bb80cf039e0cfa03fc2dd0f6d012e53990368037006c2138033a65e07a200dc1d9002a00cc16e8f4700363dd2019c1ff03b2127400a9439045e00cc16e8f72806710fc1e880f105ba3c9471684f11e8e075c02585c5006601fc05a808d0ec61d543f0875307de103c06c80d709de14647bb914f1eb907fe0ec801526b213440ff422f85ba3dc20ffc2dd1ef107a6998901883b301040ec901b1a0e405a0ecc04102a6341c73b82471ef1054e7bf82471cf5006e216932e802b005400d821b26b2054c75384d91ef1054e00d82a9048e005410d815326d638620a9c01b0552091c00a821b1ced00560a99359002a138426c82a905a6091c74c41a19606148c8bd4153a6b2005426c81531f3a109c8764153a6b2005426c8e3b002a054c9ac84cf09be1364154801b0432129ca1c81a11f523e5c0ec824f1f4d076632d8fab1e4e17ac2d58756834300540a99359099e137c26c82a9003608640ff84a7287210b47d48f971f4a3c9c02585c50342160469987ed0ec207a40f381d904ba097c79e853906b506862e2804b00fe146c32d80090bd217bc7cf8f3d087e103c3f6876103d2079c0ec825d1f1a0d6a0a9d35909c213647d640158552005421682e8802b4d641b184d70986005478b82d31d650056a1c9359094e006c0ff821905520d8c26b84d1098611240d084cd001601042578eb71d5a3a7c75d8eaf087e075c2e2851b000e3ae41308e13016a01fc54a852b029e14bc38685030f2e00540a9822f2942079a257d35905520d8c26b8247095d133621382e99c420ba2257c2d31c4511261b18eb108924d621b1c363055106869ac81a11d623c44224c4d704430b4c78941a1a6b206840208d07099a006c15485bb1d6a11240ee87710666086c1108b01039e5144257874d2785088610c821b061e0c2438f87250e56172434e93c306920de41104449848e08c470a41a18a52068416982a905d33ae41278e12834314a40d0801b055208640ff943926b2109c1698eb71d5a384c74f8eaf00fe14ac3cb844903ce0ba412e8ea504be3a842fb8f8d059e3aa229cc5f71f1914ae21f875f081e146c75a84c31d6514a6a6882a883430aa49ac843109a20682154c01b04364d64020852905521364827901705a63d52154c5291d460aa476945299a0e1384770446d9d460aa61698ee680a34d642dd84c30a2a29bc38f80510889076e1548b008037006c03c41a19e36093c70f40518c4e068200dd323009a05dc00d935903b650e4027846d00a214a400b81871822145411587191d6911b69ac85bb08da178c26185c90a1914a68738aff04f509365d6824c86df48e41b78f5104763f22291d3472731148614b82b08a3f17f420f41a98a5606a228ec4390d7a107a0a0c14108ee21e2289c4470a6505de0bb807889373044115441b8cb6351a1e9c0cf0872025c1da849b083d) (ReplayFast.packedGroup 6 0xdb6364949086d7308c1b6836b046a2ec22b4c5690462091c72645ad8b7a230c30e45a78c36184c28e45a385ea4bca1afc35f0549049e00b81268ad715ac11882471c9516861aa82288b3f0be48c3459d882e1e622ccd43305224f220cfc19f035e03222c8c74b073d0a56a4d82950506299a2c7d4d3126a2cba2c3d499052a0a0c50845818b02526407a94c68b030a541418b408afb12fc365457b848e3ca22bbc72506a20c42294c6e90a5107d63a585770dce07d22bbc62d04ba05441d7860f0e96185437385738a3a08e22b8c05503f515be33c8364832b005c0ca421384263dfa180d2bb014e0c02281d2bb0a050c061de83008adb0cf4631932e804b44c4012456ba98a3cca2b4ce33046a3cd205ac0b5016e36a41188daa8acb17cc2adc6c3036d065600681948aab1cc434f81b689e7286427993291f591536580932e8a97166c1164547942a32ea2a0c35507310d8662f8361196514fe0e18a168a730be4275452fa2f610ea258c31b064e12c2295c47f2732148a294c6f50471148e2ae843a881712ec25c909c87f3102c1fc451d8d421a740db4519a54e3892281c48515321df2278c5fd04710da61b48f9089df39d41238f7484ef20d413b44dd8bee06da093c01f024d133638c8e3b046a3cf2258ca69052a31821b6c231048e0db2257c4ff0a290a8e55f8ab7054628e2251c25d02a20ebc11682f7088511e6147817502e20802224c35504710d4e1a9808526d9110e1a981b2887f1b9c379823887a713ec11c43c387b61c0a1b0c32116310d6e6d88e71080239ca18ecb350a290a4e2688438849709fc69a8c0f063a2bf20f3c1e71b710916a0f941a83cf18fc14983d305060c8460141958032110a03bc14305160a3442c84691509006e12281950906006c122809b00ee079ca084195848a01dc0ca941100360ebc05d80cd049618b40ff91b88497092c03b9411048a006c04d80cf019a04dc1d992bb04f6297c5528293043620341bd863f1ed9092e03b8f85049638da122c0772822006c122865307660a1695d8484848b0a1412580772822006c71b835b1c6208cc6d4836108060914719436180ee0a14125801b1c6e50441d992bb153108ce00a823325750d6e03b8285049638dc1ad84051b510d6e03b8285049638dca08819500360ebc05d83610c5a07fc1ad436187660d6e95d943907fe38ca142c0772822006c1ad92bb050a194c242428580ee006c1ad92bb1f0a0d846e9828515310d86a1c80151f060ffc7c0435b80ee0654a08801b075e02ec13783b303fe374c329828580ee504400d8f85080a100c7c08f83048b109c230805c8467086400a81f300e901de124824500ee4422100c1270365075e83482dd1ded01de00d81d70c5a01dc2fb8247048a02ec11991b91826439c95d8e43044606940ce820124e616dc328865307860a140db85c90b9644cc5d4843f148a0a445e742338036075c03b8245048e194c741862d075e02ec0ff8db3080a100c73e8e7f084e11e20ffc5b70bee194c10c8135263e08b20ebc01b03ae026c0f3c5b716fa023c13d41d780ee17dc123824500360ecc95d85b70c3a07fc0eb85b7048a091c721820100364aec12e82331cde0874a1c8e7f03ce1e5c3ee85b505a2129c15c8e1b251639aa119c247048a086c6d9840116f239fa0ffcaa5109e1d3442141d79cfa10b454c8e82831b1bac17a4077848a063200dc35b2822006c03b9273033a42940eb835b0c96194c0ff84a926061e6400b903d0466092c71b8da9080638ca119cdd308923e120ffc35b032901de1ad941100360d6c0ca930306c20a64007801700ee0bba00dc35b0036128c2db8233032a07fc8ab93a689470d6ca0842338466092c00d8bb704362a3c1ad8195019a36a49818017085a11fc81e8a8684670d6c00d8bb70436374c5478195019a4c0c00b842d08fe3e0481e943483af006c10d835b282206540389302832b065411981d686b7091412482471d0e0d6c2db84a3214a455c18444a386b6006c1238245031a4c0c007801700ee086c0668db3085a11fc73e903d080239fa03bc077176e194c066435b848e09241228e8700360d6c2db8247048a0634254930306c2020c721820103fe194c32582991d061e640a141ff8bee08a4981801f267607fc9d3435b848a006c1778a8f042e063414cc64b260617dc41a8085078507fe19a808f07521d342908b04826f073c06740d789b61a1a00dc01b026e07fc24c8299095e504200dc13703fe126406b81c500360d6a09bc4a3048e09240ff8499053204dc74384af819a0d84329821d176d128e1238249053204dc74393030bee003c00b8085045201dc251864b0785128e0ff84992846035a0ffc299026e07fc251821d06c2504499683618b9a02ec98185f70b6e005c0428229036e415c36183608947128c14c912326065042251c137053209241238e8722464c0a21fce811cfe10fc741449d85aa3e2a224c4031f050ece2e68bd086f3172c5e8435f864a0cb49b44299826e065409b818c83af092c7134137849608cc1228e2706be112424c87c30bee08a498180850106035c04783c3011e0ecc05d81370e960a6414285c906f104de09b838d0dae2d5413e81d688930d7c24c87c3260636e42fb8229010a3584254824b01ae0ecc12283d3064216dc30e91810d7e0c541ad8bd10692)) (q (ReplayFast.packedGroup 6 0x133432586510ca616dc00585f726062f0c25481b7001e005c891879905ea0be481e870b275210c4273416d80160d8a0abc3a9017e0bd4275411195961c2a06fc1ab0e0e09ea056c67902da3fd203bc04100ed01ee042946480d7037c2f290ed0fd6023c03d806b075e037c00d8bdf0a2a02b419d8301024a1a8c02e8383177e28ac043843a815b01ac03d90ed0a2a037c38a87eb00364cbc08885b902ae02b41744157a7be067487381cd030e3014245912682234f7c0ce848880f701ec06f833e80f7037c088804100f201ec9978067122d01ae3f5804101be4cec177874f00f24c740ab83a90036168414e807b182247ac114806700d60d941c8867914a5055e0208157051a09f450841f380ce29420abc04115ae0a04507411182220a441468ada8223010450b828b141d03be098833881bf037c07780410222085c2814131844a0d34094c51d0621044608880ef00824cbc28c80de8223037c0778041022208642814111a65e0104077884b01be08740f584b081bf01040778a8f0752006c08883bd077e1fac09491590722035411381ab001e037c2c082e8825301041b8808f151e0ea414a85c30add044602080ef06e216c42c340ef82520104077821921ce027c0ce801b0102023c0ca800b21da14ac094804101de08cc2ec85db0432086c5ac92bb21ce04c40d590970036020400585150a2e04449cc843b0a462efc2bd839a81df04a42ec801b02ae085c87392bb0102425c09885b517be010400d90ed09b203ba0abc2a50252055c17490ed26d60aa20abcbdf265e01ec09590ed07820a940948b590bb2176c0e4824927be066403d90ed05920a0c28a874f075e023c020800b0b6a055c3d881f307b62b32164c2a502522f7c26882a98b6a4c4c02e42a582521764020801b21da0a9410b87eb21ce4aec09880812576002c28a851701de110422340ef8a2e14540d5800b258a0a7c60c80ef093e359ca6b42a5a1da04a404785150a9a1a8c94f42a385ea14e2135cdd1080a3dba0b4c6a3067104a6094821b0fd64cbc135821b0432010400d9123044e0d340b481f484d704a410d932f00820d7a0abc3690a8e101427d81570ef904a62ed85d9025201ec876801b0fd61684047851504d60ea43a7838f039a08e425780d484d7006c3f585a117be42d4254821f011e0104005836704d60a942cc80670e820a8c3be941528f619545458819102a21043de94af245e29a453b86a304810a8e233855f087109260e693de825343b43f584a90036168404785db0bb201040058bdf0a2a04a415283a90e9e08e425784fb09f216d415484d109b2135c1de825f21020ba41b280d5159a0d3407382c904924192094d0ed0a2a2f7c00d87eb0b4201ec047804100ce0aa41898217088e0ea43a783bd0cae08e4233868f095e13ec06a85b50722136426b82e906ca04a415194630cf22ae2223c39706720d343e042a980361fac2d0808f00824cbc10e835f03ea4dd43a7921e83eb01046eb828103ea0cb442841f58b5e2bf20f9c4470a6a140411c41518bb6176439283db04820e6a04cc2ed043901060a88041003602641d7809b0d5e46e431681f30b6e194c2f89199019a033c09a81f503960e6a0f9c09923e6010400d8457182254ec2b6931f045a43b41a686410a29026604c8653019a01040f9915305524c7c24d85688133120c0478041019a0ccc4098657038a1c7c2ef830f01324cba2efc041067d05462f280418082086c06681510752006c24185de8083054404785e1039e0ea400d93df00820e3c00d84c9069e394a020c151039e4f7c04785e100820ea400d84c9069e1fac1158bc3001e037a2efc4c9069e179a020c5df02a20ea400d84c9069e01042f3c151011e17840e7821b29c22c0a020c151011e01042f0c6ad225d01060a8801b0bbe0ea41a784c9039e1fac174932f09522f0c09b80c908fe0104876843b288a02b22efc1510baf07942e7c21b2a7517162dc86e30691170e2dc82f50d0916d62a3807a85db1734176424b97120c6c5b3415184960544224c01b04620d3e2db8bd116e61bcc373834883cf09bc10e419f812e0e8a0a8c34f03ce43b422481cb049605441f4941f033e032415580970a570e8c28b44498496054400d808f03ce03341f4941f033e43b408885170fd601ec2da85bb0a56151c1cd875109f611222dac5170992177422285cb1456151a0f3c08f0496086410d8b351022079c99741118a2e52b4353855102220e6a2bdc2250889156e2e58c1c84830eac11c82410ab506b639681ad0a1515ae2b287308497092ca9d454786d210042bd836908022a1c1248e9081df28bc077424b8496023c10c88110fd612a4405827f802a1ea2125c6530666103c302808f0432204410d85db003615aca1c845b1552202c5dd84a903960b941258361099a13ec12186e7073a151c364873b04fd15ae329840f0036454c00a856903ba16842fb8243088a14543848765048e3e3c1ff8f968ad315a42b583ff06dd110e22180d4883b4c0c1a98d61012e06ca118cd6104610a0e0738249048e3a6a13fc2f3049609fc2a383610a92284a13fc01b06ce092c2a38361239e205c41592e9083a32b211ac51714562efc21a423184fe08c411a8d1e84ff350c1238d2282a30544141827e8b630cb499745af86362baa2d0c5ff0b4109fe0a8827f134d) (q (ReplayFast.packedGroup 6 0x3d2c81782551cb90aae00d8ea31dca095470b42a9a13a428425c8f04854b3b5c7a582c520090a668188f4b05ba3b5a020c0411df10a5621b841f0aa210f2148ceef0a4e0ffc77c428d865a327a144c327064a2cc2141c2f90a110a06514836084e703a40d9420fa6aa172c59a83f4841b155411c42098cf21aac139407f81e201fa102c0271e8e37441048f2481970eb432886110196147414b8310804f009c102820f041a37820dac1b5150509fe2bc8ab084fb145428b84c71acd09ae1a8834a84cb0e7c144839884a70b747694221873e403a108c2f526c9080e35e823883ff14543518a6a826b08441018de4819f1fec132406baa76033c09a8161016a02ec03584830c9607fc110424786b2498a0cfc2ab033d08fe1ae8c1d036d08d6194832306562c720fcc62d03f107167a59031058e401209ac0cf0c961944329806b019a0ccc2078235026a4664a2881c5048e43dc11f87250be652541a5829701c215f2123c23f019e194c0668135233207143289451046a0ccc035839d0aee0cea09ac235019e194c19980cd00d604d48f981c5047e1c942928346847f033c329806b0ca2103c1414135819e194c1998135019e072c387841c826b033c2db85f703ba01ac32980cd081e192c1cd8135044346e411042358c32033a119c4d70d0d08c63e08514844b00548ea8074819f120c0a98b0300d608848cc912501361d2c06781cb073d08860668c1128fd08068078f4704a640620fec01b1a4a35cc12a8d4483eb0cfc18e41ed95b60c9c57341e595d20cb4600415180362af2025c01b009629ec0a88401156907663a586fe83ab37342028f4a834741341298f5482db37347a684011e9501aea9d806b02a605b40b0419786f60e1c1c48b8a82db08648dc829882c3006c0b6816104a208fc7954161803605820cacf49204a0b7476a40b59ac202d20b6c01b2615055e3078615068a15ca0a9c01b0f863d2472d82552045054600d8a7881d7410481683ff206901ae035953a816b006c6b2930d1a4901ae05a806b23e6006c2ec8d3904360714207833303ca2464075821b03ca176469c8333081e192c32885db22a6202c5dd845b155217d40e583ef02a206da075c01b043624642ec8d3906de192c328943901d602fc28a835d06c6065c1b08469132903ae59a8515017f006c3c040b580d62c0a056c01b05c501aea9d821b00d500ee01d8ea280d701ac2fb8d6103ba006c2ed85d91a72194432581b7019a0a5c10c88110b421cc428a92da80d701ac8dc821700d646e40f2821909064494a10859080d7175c2e784a9101616840198b0104fe0eb40668af90caa08e487686a30a290106a1381d90441006e00d844900d5006e00d80ad00d6192c32886530082002c05a91b5159617242b48427046a145c28a8077834606ac08f812307ca0f4200dc077003602fc1de80b500d6194c2ec80770752192c32880410036145c28a816d0e621b9c361839d0abe054c0d281ab02fe0d749b580eb03a9054e035864b0ca201dc1d482f5052e02b40a9936b06d5054e28b806b0036192c32880770752145439886e70d860e742af80ad0ca6055c0b881b309fa15a2077d4f503561e6205fc06b0b6e006c020800b00ee0ea41248651016a184432585150bb206dc39886e7088a09041ce40b5899a02b6035864b00ee010400585b70bee006c1d480ef015a0d4c1de83410106305c28781b7017e0e0c22283fd26da0e4432885a3071e0d3406f826d0262029c329833b0436145438484f3021628fc9cc93ed1c12211c2188247016a42a2077c077015a4f7c020800b00d6067487385cd033616dc2fb81b7236a439c2e68077075201ac32586510ca60104005818b04620d7428a8709108e091c74780b5880636da056c06b0bee006c1a98077075216dc020800b2606498c5e185a1002e007c1c882430a1e147422281fd015a0ef410040ad80ee0ea4035864b0ca2168c02081f502a602d4056931c816b448c10e407780d6006c112865300ee01ac1128653008203bc84b836f042e08640f580b481df01ac00d82250c9616dc020800b01de0104005806b044a17642db85f7036e08c4119864b0ca6065410e81ed03d64dac58084ef06b6091c1354195832a4b820f6c041001601ac11285d90b6e17dc0db823100360d4c1198653043a07b43858043275218641cf839902ea088c1d14233844a01ac329801b046601de14687df00ee0dba119c225008209f4119806b0ca60a0484b821703d60dbc05ace47016a2452077c21701be03bc13b42818082002c035822504fa194c2ec85b70bee06dc1188651075e192c17a829704663bc213ec22500d6194c00d827d05020a3614686e70a810a361d7828b8ca20a0e14e91b484fb0894035865304fa0a063ef805d0ad109f62ec8225075e01ac32586510b6e0104005801b0bee06dc1408041001601ac11285d90b6e17dc0db8651075e192c17a829709e508c61d7864b0ca2194c2db805d014e4acc2b58634844b0894118806a844b01ac328864b00820bbc112827d0bb216dc005801b0a2a1cc4373856507310a0614082a30a2d0a0632586510a2e14542af815182a21cc213ec04105de05b403542258bb201ac32586510b6e0104005801b0ee2089426685f72606498c5e185a1036e003c00b801f04821cc434e8479020d08963b8806b0082) (ReplayFast.packedGroup 6 0xf060b181c716310eb65458a8d0a762a4a012d2d100490afe15f8ed0875707ac95d43a39b7e14246fe435f8c260832082c39f02ea041422083dc838f071c29f42c99daa0e8c7a4427187561482135c613089508f61de81d084072a6c58841fd816238720bbc01b0591055e1d6815682df14940bb40138036004a030c23d06bd00d638e826a805f0e3c937402b8752080a003c73d02dd001605a81fc800717ec1384001805e00ac0188e3100c200d471b83c109c239042678e390cb6129c00184211c6a137c71e851b091e1d6c0008005085a38fc00385830fd2104226ec1dd09b914ae005806b13a5149e005806b1235032e17780ca87ab08f41ea44a3894608aa0abc74b02ad0c9e37785c48263077409840078956001a104c327041109ae393826a856f2fcc29e8bf8828f051c87982b68a4b0cc4536451d8046547228cc27b04ee06948c5424b8496006c07b4507820a040c014449d870e0dec5c242e3811e09dc54742cf8a0e3eda072c5f724c62f0c0728a4281d30ac415780e922fd09c61388bc283af17dc5e1414783ae051c167849d1d510b3e16782cd1d75075e0eb82e31efe0b6c753414785a20b2c1698f008113051c044450f9b7e142616e8dcc8a0f3af416e8f208093141c6fb8f512066410c803903b1cc240fc01780490eb1141e8239043095640fa281c21b06b914062638a9e84cf05d40b8826689e70044a3544ed85fe0d4411c43ab87560ab2252c029090216721e8c3d11dc10fde1df8750853f138c27684a4840f1f7c10340a38c6a028c05383f6840f0a7c9aa8589040d13c636f86eb069113b641f84ec89df407482382d91ea10d066008bf90a922d3a160c2c107463d12049c0f701250a7e3ef935506822dd413a417d834a06740be4279853e09e2049c093170e06c48f1448181421202011c7210045036e38f80da86230d14380411d823a0c42274c71f09d1015e211805689d31c94395820c87cf20e432142c389d213bc16183e689df418c15f8fac89d3420c82c82c71f0d05ee0bd90808027071c00943fd87fa47aa200ce05080241ea1e1c74b078510660418418896303841a5448b96620c9c08d4489896a1b440dd43c380d6002c1e14487811e195a1edc3db22550e9e27c83a687a712a421d41118ca6192c32881108403019c5664135843a04d20ddc1bb103d04d610080690a2a2cd409a42e79c2e02cc76e42018036080432982e684030804244864f0caa006c80b8d690a2a121c1e9448980360b9a243d2bb00ba29fa1e9c01b015a16841e98a7e85cf40446f884052029092e173824a88f3245423b828088db0674220817e88d741bc77d82dd1ef5115e413832d064a32ca18bc6bf072d04d618b813483771f640dd444b8cfe1a040db42838ab606dc2228282878b121c83943c18b764d72072c0e505610cae2e5846484b7438c22b846b2049081685b8836804f096c10280271b910c6e14e81b6849f13a42768551229d082e2db91a883cb37ec6e682551b5905be00d8be8826b04d4573831b15b104d619683c08153150c5564069841604d400d80690a6e11c40f684890bca01ac2458ae715c6283c3a08477267e206c3b6844b03ca2e3c5608387011605bc0c880a88417082c09ac13500d211c40f685e509621d3c573831b15b201ac0058c110e2a47342dc83770dc20daa09ac069065604d41e287150df24732105c47100d20784236824f09123ad410593b70996137c79384791f29133600d837b233911e623c91d6896301ac00d848b1bf111e688e90fb0a0a141c2ea947680d301a42f287150b7247342f1874b0ee20a7436f8478826b13342588134899b37641058f27096316e48d044798dc6068a034c06908e10cae83691a9153901a61958479083a01a223cc41d0912122c57385e5089618640f2432b883a11e4034c329065612240348a2088f3107423c81ed06ce12242458a0f15ce2b8c23b8803102e451c2f2844b03ca44ac5c786bd15822b8424dc08b2795112e00d844a89170cb40f944899c220b4c6ec4483857a3d1223dc09b178511e623684718036405a1e2c3c503d911b64e78f87059e3eb20ebc1d71ed911ae1698f4888b7039415942018036080222bd0e3201d0c5e194832b062d11261ec845c888f2fe423d8a5086c3166c1b0434388de2caa0d8c6230c422d5a0bcc343036105ce0bc81730365107603585e487fb1b8c14e43f58b12470a139c2b30c720d2a129c2531d450396072827287df1c3407643d185ba3d5218bc31716190f06194831917810e8e16b83a2876b2c0c1a6815287470b14801423585ba3b72028c05104690e6e7a38ed3058a4002101c74d04050e262fc84f080a301442364383844e2c0a129c2db1eb508d67a38253203507b611a81ed064a0cb45eb435d86ba17921b9cf5106e33b7416e904680c701fc031423f8c9208fa0d6c1ad04190dae1d68572806f00f401b4137876a04da1b4c72b0e4e19c41ec436589522c0a1b1c0b5087e05821b0c58d0c390d7e1d0827a806f00dc714425180363d547318251203d0d76035807886b7407c82782db1dc1076e1b281da86b30bbc1b14237846e0f6a097c46b025d0d1e00d93d2868308f41b94323837a446a03ac07500290c063a6847085df01ac00540cf83c6033a174c3af068102e600d80b885c70b5c16c8efc8347006c0d1901e8593))))) (q (q (q (ReplayFast.packedGroup 6 0xa0e2d681dd1ac204fa106c5cb016a46d20d6c61b068a08320d3c365086d063615c81148197006c77340b5802a032c51e80b50ca2192c1ac82f5052e0bda065c0150c961944065800f06b2069c9b58d070319069e32580cb0036005c035800b0ca6007c00784a5207a448c541418d8036001414b80628197184406585d90b6e192c328801500d6002c28a8445048208b41418160819717641ac81ad0ca2192c00a865316720b0c0d3842705464fac1f284d70c2216dc035800b0a2a111424a8241031a4d5424f80cb055a0bde00d8062858701ac005936b0a0e15d418f85148547192c329806b00161c8c3cc8b6f07e606940ce850702fd069e0d382a285070e5c1ce83a9087d09fe2228514835b145c00a419f8a2a063617b844a815315240544157aa220cac2ee40e78036039c732825520a104fe2de818d09e1049e2db83088223130428b40ef8106103a001c45d0006117a075cc3b19be338c3198aa6819f011419f40bf824e1062051c7250e3e033c0cf40758e3e0bfc138404983c62cd200ac64b0ca21dc403a85d90b6e02fc26e82f5052e0be400a8217106a028c10d865301d610c4213934716de1c8c088801b009103ae32586510ee201d42ec85b7017e137417c80a3002a086c10b865301d610a42548087038e4aec2ba40eb96de1c2a051c075002a086c3b886530ca2192c2db806b00160d6430882f90d360a0c03c4015814601d43b886530ca2192c2db806b00160d6430882f9002a13a40778504802b192c03a80a30bb2194c5b780150862006c075411180d64fb400d90a9080637e200ac0a30ca601d42ec864b16de1c8c088806b086a005423890611bad028e03a85d90ee2194c328864b0b6e01ac00585f5036e0be405f917b0952021c1c5820d01464c3c21481c7083d044603a85d90ca2192c2db806b001604441ac869d04824a7c93180be822301ac005864b00ea17640ab87710ca2170c19a85b706b20a5c34e824107320b0a03cc4e90a0901d60358079022201ac03a8ac90ca641841ef85b700d20c4c0d691a904fe109c5248a4d14a21c8c0a18741027e29120d6c06b00ea2b243b886510c9616dc96880690016304411f81ad067a066c06f80bf0b420f22141c0ef084e1422077c5cb16de03bc14145098ca6006c54445018b96115227ec4d70a2d13d62f291a90269045600d900c80eb045403a4253842a0d720cac19509ea094a245c5f729c10a3624582890519095e38f825683b32d840ec44f780d646a4251c079026907c619c81f1067d125e03d817e838b071407980370b66501a247c20f1acd103e60b800304710c6e01f9482831b1d2c2dc86df0c1e192c0c6831a83274aec02e412d84620cea07fc73b01fe064c09643f786ba01a21e3c35d225d0cce199874529950cce5fb873f17f10a56263935e85230fd422a418b87521a1c022418996060ed40c482ac826f0ab4157801f0a9503167c68062813b0c9459d406d86ba01b4037806b081a159c06284a3013a007c09b84a5082e0f1c21b4137818a04dc28b840f00d609441a790ec826f031404e84a3026e062c20783f6826f50e404e80c506660d74037806b0ace007c09b84a3081a086410d8515166a062c07284c5098e0ac458082908317123c21b409d818a128c035856709920d74036806f0052125c28b851505ee062c27b809d052913de035856706ba01bc0368029018a128c24b851505ee062c28b84c9052a01ac2b3835d00de01b401480c5092e145417b818b04324aec9468b02894701ac00a85bb013a311224bd0ed0ee20fde035834f04a10fae51e843c831701ac5e880e5145e156a072c567099216dc5e8844518990316072847f002a031c062806b09920d74037821b0316145c28a801b1606054c251808708760344a228050831743b4072c0c7018a01ac20684c906ba086410d818b097a0fac6b0834f04a2358428a8b3501c90fae03584c9097a2f442e4826106c50c5603c80688607172c3d1413f8d2a0fac09f426384720bfc1eb42458ac6060a0fbc3f10a1506c653a8a93157e098c511419f860607da06ac3e90192026c06a418f89fa1452082c0e104e1017e2b18704808b0334022806b081a132402f842f084610b41a78bd1097a507c18a93490b96455c08583390a024b4414f405f80d613240228105031e017ca07418f808a041403584c909421eea082c06b081a159c23f821701362044030940f0e421c9c047810b030e47ec81e83e9225e041419c81970a02407a07bc3e9283e072c0cf940e81a3135426c843a808b011410b831300d6063c30280cd048a119c23f842f0992098425e881122ae0bcc049c01b01ee024c5c28ba1036203420c7c153008b01ac1a78045039e01ac89780c90992017e5e18b02808b01ac1a790ed019a0fa40c783f7008a01ac2b382170a2e017c291848f810e2c0a1fbc06b0b7610ac2ee90810b9629ac876418f87d2507c10b90ed0a2e063c03583f70922123a02fc5170a2a1574275849709ee017a270c71728c50a4e149843686bf1bcc373835e810b0bf404281b289bf148c084851f0df9123e19c8397073e15dc37e42b7856e2d3a1abc41f0b364e8a18bc6fd062e1c12042c08506ae152c22d444b888a1432074c66501d110469b08aae838f4d1c8bd822d0d8a14b20b1c163038d0f060b183c1037e2a321eec2410961) (ReplayFast.packedGroup 6 0x1861a583da80bf0034122405b8a2e079a014c56321010036014805f0726158c006843b22f62c0a006c0290ac64564006805f072607b406a93d10016085c1ed85bb099210349d182c3151e0232006d36b0052158c8ac833900be05c40ba839300c20354005843b00f2020c006801700b601640f88295023a029487f8356810700a42b1843d0876456419c830304f901e613392e080c305ec12b404f809e4b82014c6190692158c06a8083004600a4211939304a61192014c563005210d404181610ac6008c8ac8ac309522c54870827a80534eac041842d084e186421880d509b200a40118799153241fc7cf82d9219500a6267808309b21864213842d0052184c2df81ed01aa002c1c9817502e21bcc373936d24c606cc00b92b3068a01e405f81eb05fa169c33880608053010c06a800b01120dbc0b0817502e20a3c0148a9900b60992041c083086203548ac861921ca0e4c379842d0086069400593a9020611040668a8f153209cc07e40838036186c30986190ac6035400590e507261bcc0418275086a0dbc54c8459069e0d8c13f808c84eb1b9c379861b0c26035400591592726114c1b5833884a718641bc41ed850e09d48ac825305120aa41c9817502e20d3c176835d036601a427f81ed26da20d418380be85db0aa41c9828704a6456404181ed83da0b92041c08326d90aa6129828b8036096a144caa5050f094c8ac81ed006509d61d48253a2b20cfa120c06305f6014206ac563039601ac036940f21ca0e4c06a8b030de608a6373829d17a1079e1548229050e3c62057c5150629017602e860502ed01762e5864f0caa1814035800b0b76444c81e80af00ba005c27d8239048249b40ae41bf8b720bd40db418ba6aa359a087c0b50515037631f85d10501031e0368af505d9026e1ae84f480fb019c0df881910361de43b692b880df016c81e401d883a062c00e806b00de079c0f7845480df01ac10b8699102100760c580dd012601f404d83b1051201140378253018e09d400d810f003a054c1cb83b500c50a26144811b8036046a197c0450439079e04d881103ce09d2146c7d1103a0cba0c5c0dd00d630dc5798325186a11d4a26411b8a2e405a06ec11b051a037461c832d083a01b41d386871876062c33c801b20350e9e036806b079a2e3402240dd851a073c04d83a701ba00fc06443a7851a0e9c34383a50753006c02843a7879a026c0e780c90136094c28b8275003a43b21d2c06b00da01142f2428d993e0a340358c9d0236006c64d81c305810e7600d865884231d2c10843958dee02ec09f438b9eaa413412a8e628427087403441178426045c06582c50229045e163811681570dbc6c68072800b0014055424b800a092a05fc005017d033e00280ce827f001409f4267800a099a1c4c00508310a2e002828a80f3001403c435f800a0d7a022c0050089098e0028262810b001404240d5800a035207bc00501ed02660028098870b0014276437d800a0f720e2c00503890d8e00284b08423001410841ad800a06b21b0c0050b3d05ce002817284e700141394359800a0e221a7c005087d0d2e0028528864f001419342ed800a0bb21a4c005069d0d1600283f880b3001402c405b800a016a19ec005080d0cde00283d6865700141d240dd800a037218fc00506950c26002834885f3001417c42f5800a0bd2087c005021d0a76002829c851f00141474243800a090a11cc005047106ce00281b285ef1c541f04287896e0a1a161cc0700c10b065b2847509c10ab604583871155079e03681e6813f00143a7862d21ce210c04f840e85470df45d78a4128ad0a5e00285bb220e0844007862d0e350516002814504f6110a001d30f0952000a143c4b501950a0e02193ae8407022c5a6416f82de080c592426f88421192132c48108bd02ce73380b32089094605880b71d29092e32a864f0b8508fe0358ae4845b10f421d847d273108a6154840b096e43520d7c4a726e22962077c1af01dd088e05a83c280eb1cac03a41f787220e120f4c69f03ed058e0b183c0806b1ca401a401d80d600720eec06d03d107161d3859e835b1bbc1fe418586c62c0a099c3290265037e1b382c0819b06749268480815708a411680df08310076036801d0bee11ec0e281851ac20774064819b04ca186c37386f3015608ac066801708fe10b41fc823f0263006c20840ab838a17dc23d81850192066c132861b03960e5c05581ad04de04c2055c01d0bee11ec0c282831ac2088c05580688447011419b41c5803a09420d6c01d04f607ac19f806881cb32e42a48b86803b01b407280ab003903961d9801d154a2042055c3af05060114055401d8bee007425e40ab8b6e2e02049c06d0199007603680cd035a0a0c0559263060217dc5e184a91ac20074245819b08ce145428b82f30c0a16dc1a780e502ae131c1258092835b498c14180ab060235840d68b5b008a07d20d6c40d0b6e13742e6831c815755b42ae8d610bee08ac37d801d050618f40558395011e0652055c6f10bee0774395869f0359007600e807d2302498a03ec1cb00da2bd200ec2830bee0a5c15193a700f60d842d485bf00fa10bc00e407d8136503c04d83af09220a3c0e5815901560774143807d04460ab4253845b00360712156c3af051e4fda151c1cb0bee45f42af8516852f17dc0368bc3281d)) (q (ReplayFast.packedGroup 6 0x17a402740319b2a000600880b501ce176405a85db00e600c400086550c9e006c0ed82dd058e0aac01d900b00830954079403b80d6002c082807906f9000605a803900e60004126840502a1000600480b5002210cc2548009003601cc2ed8a8303262fd400080508063006c05a806b0016004401c800900e6176c2ec863b1b9a3d647ad8031091217a42f585ed036e3d3c7958089095218b4043865505f2071c1164039801202d40bb402d8022008401d82228023145c26a80b50556004428b84d3016a0b740ed4011816a002428b84d309821354253801b00723d2c7ac8ea31eb63d4c40f87d70fee4f040234009816a004400480e68023134428b4009814e002425c80b500d6002c29b867307b6020c0408011005a1b4402084c300ce2cca020c0b5002214dc21c8041034100b612880b28023029c004808300d6002c29b80810bb6176432a864f00220b7405893c100120364053865b0102020c035800b0bb2176c29b86550c9e0044210825f016a12e433983db091a1ff43b98201005a056403381008023130c3d7808e8013020c040853726d6176c2ec806b0016002426191070152004432a864f011d002628b84a7016a01ac0058537014e19cc1ed808301024dac1ef85db0bb202a4210847d04be006c76f8ee51c2e3b6c32d805d0da216ac2f5851b00123b641f68cc881530b9c05b81fc814f145c26b80b503b5020e9b5807309fa020c00d8dfc8107006c2874081810202fc28b84d7016a020c36881da810702d4035800b0a6e145c26b83db014e4dac1ef85db0bb22afc04184670842017412f80a9157205ac9f58a2303fe542c53a4083a24a020a05fc655014e14dc05a8439008202d429b81a08103029c040408f838a0d84195851309f206a2040d36b016a023c05f84d70102399a05fc0b501a902a60548ab30a7a2ae2047d36b016a02fc04780d580363b94066d05305ba3d62047d36b016a01ac26b80811dca057c2568687001a28c2040c08f010102fe00d904881633d4c0588e3880830104053c4c30a2d010605a80a700822c0a053c0b522221d2c1194041816a44443a5874f0e6a2d84117936b00e6176c2ec806b017e4aec1d580a7261e477c23081e317ea525c8cd84250ce2010414d821f08f245c4066818306ce0d340b181b108d60eb41db87c90f7a539c53e82091501033656e81d1036502fe05a84a90526145a01fc03f25c2099c08340738a2a086410d8b35013202d40398b01006501ce0358249255e0ea2000c0a10a2e02849b585db17ea086405a84db09aa006c31d8033015a05dc07381db080a000403982d31eb205b424487b10bd63d3a056c01b03c9028605a90ec809f00e415281bb009d026604c80a1016a054a050d3f50a060c740358099016a4fd428180a1015a448c5808b5907220e0a056c517013202d42698d63049610f2050c099016a140c01940999ac6140c2dc84f6811307547a8408184221a1a03cc2ff060a087202fc5b90dee020402f807881031bdc37c803b0cca1a2404084e480bf01ac193403b8112017c01d806b0d3102266af8391069a1bdc044403b8dee00ec34085168077077c33286e30dde1be403c843b013200ec21e80a106ee1212050c05f0133357c1a6839101130ce458080ac80f301e433280810b821bbc37181df06ee00f415786a1060a077c1bb82630566178c279821c80f3170403c4081869a2c0a03cc6ef0dc60c2201dc3d9082a0daa006c00d00760354030c00b027d013e8058f59058a3b9201dc03b001a456402790ed02a62c0402fc5150d4600f2027d0ed02a600cc28a8169007b1bbc37182388077035401d803d0c9e121201ec563087a158ca168721001a035401e804f052e2c0a027c5b90016013c041403d80160eeca828b02807700342dc8c40807300e401d8f4a807300f401c8ed6809f10341d040298592037c15f8ea2801b158c03c804f005200340f680d500164564382908127a201845478050809f013c03c80d50052017c2428082809f01e4382817502e203540f6800d27a242040148081009e026410e85cd011202849078389082e119409283fa811300a403c870521020e4c9e882270309013e005804f09e60cf2027d20f009e0e2203cc07900be0d22040c17502e2099c9e7809880f300a406a915900be2a3c006825a80bf07b406a800b016a0f6a014c563001a07b4014872b0e424f443168631004601e402f929d29ca07ac9b684970616003c9d1821d0b1a077202fc029001a023c31b862d01aa456430f8163090a2a6406e90148053158c0f6805f0052020411b912a8103017c30c802880f31afc9de405f8ac600340f6929f03d6420406d839304ed00a6006856301aa456401483931602017c03c84851532006c80a40798fbe4aec29785bb16f9017e8ac8b010052003406a800b069e186c309827f08e100a62b181ed0e0a00a42ca81ef0a3209ec879817c8053158c5e88704801b00a403c805f001a07b48ac856327a202040ce91fd04f502060bf91fd010100a62b1802900f2020e1b284388053017c8ac833901aa00a454780790726003403180ed05fe0bf48768029001a035428b8561090a29ac28a83e307e2177203cc05f0726003437986e700f21cac131806300be00a41c981ed01aa456417191fd151d01e602f8261069d00a630c802900be07b406a800b2a9e) (q (ReplayFast.packedGroup 6 0x6c048861b001600ac2178429081a01ec224402b817a037c03e8061017a037c03e800d003602443a6861b0692036c01183c9016a00ac0cd859503d20a7c085835a817b01f430c8c330e9a08a205dc32d08e101f600a812680cb000407f4013802601941968ae480cb02ec5ff801b17ee1cec0328a4f00fa2b9205dcae517ee0ccc0328a4f00360a84006820280cb2fdc0328b4d01762ffc11f81670025019605d8bff00ca2f5411f8527017a0e3c5e4835d17ee031407b8be4818b19f417040bd80ca2f5424c806501be2f5205dc065017a2f52032c0bb00ca2f9205dcbf7047e0c9411f91af29c62d340068bfe80cb08fc5fb8749064a149c1ae82a301ee2d32008c065070e04cc07a801080b7129c02d402181da006c06280bb020e008407cd36b07d503160628001041601cc1218161048e04b205dc1070c3202ec0ec40ed802a054a062c62d0002054c32880ed10860cfa05dc0bb018a054c3a585b901431b8c05040c5a39a000438a40bb808e0e541fa403f89e600fa004c4a901f2002205ac0bb0621028e0358b1b01ea2e1a03fc0b5030d01ee2e5806880e71724034402f822e00bc1698072807b011c1fa85c90b8e00f2020c1e102850086014802103290016083804100960e941a48b5b016600142dd84211606121495d8bc302ad0016002807b020e01041a48b03020e01041a4804b074a2d6c24292bb07a501ee08380410dea1ba4a438308800b041c020804b074a0d245ad80b300360014a538b03090a4aec0624005820e01041a48b5b000a0e6419c83b50461001602085e5066a041c1df807b0036012c1d2834916b602cc581818900fe0aac00280a321ee14ba051c4a1050a03e2002c041020e0efc1de804b074a2d6c059800521ee1284142822a80f7041c020804b06922d6c2b380b30b764dac337842b160601ec1de83bf000a0d54050407b8ea20e64080833927d60e14094404b864e0a42020c107000201040d6824a8083041c28180a70146012c059807b0226304c1a681930036194c53d804102d9044e000826d05d20ef419f404b8ca6081c02540a38146194c58140a38002194c32a80a70c9e01ac08380b30b422f0c2548239014610ec2578173047a0512083c1070ca6054a083c01b16b6041c1d2828502a6049c0068107032a12849818160820f054c07fc395024d032e036831a818311dc07f408f8c360d7a045c271060a023a039c2bd05aa3a92017c0cb022a0aec08b401397f200bc039834118022d3c0458bfd00d6294408e801324b206440608816811701cc600802f169e11d40824073811601cc1998bfd005e2d3c0de801b020e14dc15b920b17ba11bc1a1857f0c0a20840fb87d324122f5a083c07317fa00bc5a7810704b22942083c08b00e60ccc5fe802f169e06f40838821239d041e3e99209029a2f5a045c02f169e2f2c1ba801b00e62ff40458bd7051a4bf2045c0bd005e2d3c528808b003601cc19982a115cd02f606f83cc80e701ac528802f169e022c00d925f17ba4a0c3b4914700e62fcc1c3849a80e701ac528802f169e022c00d925f17ba4a0c3b687cf0ed2451c30c874b037a1af42ab870306ce4bf45eb81f7179604ec0838164805f02f45fe806b14a211dc0178bd7003601ca05ec02f17ae006c05e844700e502f60178bd7003604fc039c00d029e3002017c11d005e2ff405e8248805f0494573814917720f1c5288745039a247c37685370a8a14ec0178be717e601cc0a581b302fe493408980f107aa460c18985968293182400d882d10b62f2c41b8149071e20740a88a5126922b9c29b81c3185d054631185d30a6e00ba0a7c37f1495047608e813f80d611d45fe40bd95ce01ac0f9831314a2006c09f8ae700d629445a7808b03e6006c5fc8477017a1dac3b48779228e0ab209fcbf908ee03fc092c00d1801047623b8a50820f2b9c07a8b4e820b0e340de85490c120e743898a1c81570e6400683968123121405540838122020c2418f5a820714542384101862e0e7a03ac00b00ea121203ec47700fa4cfa07ec3f5008d037e035840d074a4734193915681bb090416740ab953200d204cc01b0069014e04c85e48013014c0044075890209ba027c14f0b4900d682080ab006a411c26d84d71dba013c06e403581563d4401a84d9046900d633980ab06e613547a882d3202a19cc07e84ef01c200d403a843d04860d22055c0df1ea20dc406f80ab01f903b62db8bf48157037c27780ab001e4a2206fc0df1b2a3b7206fc5b91ea20b1497a900681bb2a0c7a8850305a2405206ac05708c501a62db8068817f065c11040b98b9601a205bc5cd00d102d60b88175036502ce2c9858b00d102c62ac81d306d902a6a69810b0f09029e9b5801b085a054c2dd864f0caa028439280a71a0e02a400f808f00c502a62dd8001014e441c2618c1123aa0bbc0cf40a787ca145a050c29d00d1027e12a8f4e811f08e41a8831e81070b4c0c640818b7619bc90d85dc80f312cc22e403980020d7401c4073834a11b2034c5dd0002178a02ec2ef0acd013e2e58046809b006c769404788aa00048f5403b813e425a01cc00100d100c61968c96805b000403585bb094500463bb877b228e1db405c4009809a1192000c0a1007200240188001002202d42ec806b001618ec016801b0556039c25b843d0caa193c12581bf0d9a) (ReplayFast.packedGroup 6 0x32cc353812f194500ae0358057003e32c423f8c930c42006c03684670626033c3398b9b1965008e00b800d002e015c085801f1632326c07d849d0f0a008c29b801d00d60c9c02d402380ae007c58c8c9b021603ec24e8785003a01b401185171b85008e00d8017003a3b8c77086f9035d007e00d801700ae119c035801f163611fc5888621001a0bcc2e8401f803e005c02b806d08ce01ac011942b196e1dfc0158cab001a11445c380a3056a04340038ca52536124c23f818b091e01140fa402b8046005c02b806b196e1dfc006805708ce01ac2288b87014604f2011c47f0386119c00d8057004600ac01840238386119c00d8057058200ac64b401f8386006c02b846700d6008c23f801f005718842e84023996e542c63040178036015c0308017007a115c23f805700d60bc401181cb0626015c036846700d600ac31f8b1b159e3254a3c8af5102a30943cf80950c4a1fcc1348049194900ae02b8027003a119c304802b1622188410283468057070c02b806d08ce2bd4015402380ae119c0358cb519722c7c23f8c990c42008a01ec37b00c2015c2338a4b08ad005e02b819705e6018400b803d00a6012c0aa405380d6027201ec01708ce015c0cb8a4a802f015c0cb839f00c20c4c013801d00da01ac00b8281196a32c423f8609041e100483a401780ae065c1cf82f300c20c4c00e806d08ce01ac178803d002e18fc58d8cb901ca02a4051847f28f21e0c175813d192a083c40c8c83027232ac1e288050d4e014a00bc03d00ae01842338105002e0ca418c8bd918ca0164011403d80ae01ac5c3803d1715012e304804a80c3009c23f806700da507c02b801d00c202fa033c00521d9018653f81cb00dd01660358cb90c3e188c3c88c2880af01ac2f2802717be0184036804500ae16e410e94510e3e073c00e847f26aa016408884cb07d2507c28580c7049e0c3202cc06d008a015c10e847f00c216e42c581cf004e0074a0f80c90876016404b841f295a523c098406180da011402b85b9043a514438f801d08fe4d5403084e301021452030c06d008a087423f935528a21c7c0e7801d07d2507c2868bbf00b204c2022c0130089015e036806b01be2e02013c00900da16dc013405380d6329428881190aa20a9a01ec6090079012e233874707ce0ee201ec46705e611fc01e81050686326201ec34316fd00ee059807d0895007e035816f192a0b0464b401d883a007c00e402b81a60d0c60d4029a6d64132013c06b1745007e2dd80b6803b01b419780130439005e58f8105158d004e00980110012068a009c04b0b72000419f83bf014203f2008c01100ca00f40a9401189fa004402985b90bca13d417b81ad0041004602985b909ae179427a803d0041003e00785cd00d2000400d800f00221d2c8d485bb0cae00040fc81b4801f00443a580130012449432b8629008e512c0d3874b0cae189c8929367001e1eea009c61900221d2c32b8629008e00443a58657222200040848013044a1d2c888806b004e050c2438034802701ac09a843700e24f9a008c06b000200440538013000a128a009c0110002173402380a70ca6193c3a5847d0212145c2ae84df045a003c00b801f04f24872008c65321d9001e597801d002600a45ca800700222a8a00eccdb000e2a8c23b8ce100522e541c3801d1576327200ec029165e042c2c7832d2a160074026402999b6006c670800d19c6001c5518b2f00ce0cb4060401d866a31ba003c007165e037c67085170175001e015800d0056072c014814b0ab2060400d8b2f193a0704671800707321f243cf87d10fea1f343d681cb029615640c08367097e03c400e825d165e14ac36480b124164d1c38692b127020a6c65f80e30186102419282df24e2113493c823b08060ffc6da402b965e32740e08b950056338c00387d1103a0c8c66d402b993a2e541c0802900362cbc66d8a4b005611a465f402b8aae482c1cb80a88053006c64e8cd700522e541c08cdb0a7a4672014ccd7193a00a4644918119c6336c29d84cc805300745a58cda8047070c2e8400980760004004400b8e1a48641cb4009807601941a4805700c200242df8427011e2a6423084310a3a05840eb87988013015c00d809100ae006c01d800b042a4aec0ca92e1224600240b0400b80c2006c544802300160ce2011c01b032a01ec13e400b801600ac6ca8023024d002e1a48057011e2a6401585170a2a0184005801b0052000c1f880a50b5a0652014c03b066a006c0ca8079005102961358022811f018404c407981d216b2030c03b0436015c211842d090a00ec10b85b7000a4aec0308a8f02ae01ec03981ab014a142c2084057807601b40328044804701e430d86190e9a037c01583c90036145428b819d0122157405a802307e2015c1e740798c36186403c80df001600ec19a86fb072200ac00d85150a2e024404783d9092a13ac969836880f301e428b806080f318641a4807909b2018203cc74d08620c0401d833500460cdc0bc403b8076179403bc653013100ee233841d0b6e00ec54c8079084e02f201dc01b083a002c10680150416043c01080730a2a145c19f803b0b4202e4213807714d502f600d80b98bca194c1ae820d150502061f4850c80fb16ec05c407988e601e2030c015005702f406f801b012200ac213842d010100ae05e80df00fa)))) (q (q (ReplayFast.packedGroup 5 0x2b442ae84e3087a0344000805b0056113c00d827d002e2c047a340238046006c010402380b6148c2ae843d0016008c013914f0036020a013c4c70052006c01340298002113c0154027804a020a011c01b098e1574004843d0a46008c00e844f007e2aba011c05b16d1002e2a9800b00b61c12005c05b004e006c011800b098e1d72013c6bd0aa64d1c29880ab03321d341e5800902b5002e2a9800b04b60024382400b8d7a154c013853300160d4c3a6815a804f008c2a9910b010e071c263808c8047154c031804f08260072010c021001e0a6402883a3080a00d400283d08043140c028400f80a23d6c004800f1eb60954734401d8002016200cc05b00364dac0448017802a095400881db05a603cc00c9330802b3d648268015003a136c82980171bf60b6401f9022803b005c6fd80cb00290066000815316060ed4055813727460cd40dc4017802a005c014902e802f101482680351eb2004482982d3000a406200acee5002a004c066400f802a3b94009800e802b406477282d11eb1003e16e90528003000400780210e2a17340238015067607eca3b8571003201fc0114015802e18b4000800f0b9a011c00a801b0482007419f806700ad007601c801d0caa019200bc001001e173402381e30042006c90e91850242015403f80dc801f003c00080b30e2a0d74016804b07ee04d4013804900822cd403e8a6b283a00ba007c00f0002006c009833f0e9e018400b8099000a006c00a838a8043000438a800f239a008414540699b9e106a013c013004d019600a80f880c300548894057802a0722020d36b0135005e0208057002e19e47ad405d89c60a0c273405b80ba00540048349081a01a4039807b04c201942e6801b00b2016c0d5830f028d017600a85e4809f0fbc027403b80ba00ea00bc0170281016e00b80d4807f005c01f4041802e010202cc0170121015e00b92fa80a7005c03a404b802e02ba024c05d04fd011600b80ea807b01742524031802e4aba015c0170909009e008821280470ac4017401f80363d2200ac01500120004008835d0036007c9b58050803f006c03b846700f62a0a00ec25b00a2020c070808a802f024c011801f0036119c00b853706f647c200bc0170046007c00d802708ce0074525836700221c1200ec0170046007c00d8027003a01b4233806b14960d9c3828501155d008e02b80230056115c08d402b8046015c036806b171a033a011c02300ae01b400980ce8047005c2ae847f00ae009c00e8457020610ec17280230d4e45ea011c43b27320b9200fc01b002e015c013801d00d6007c658802308fe157421d802b08ae324c172939922f6) (ReplayFast.packedGroup 4 0x474400b816c8033104c00d801c80270aac25d817680233d1412a8e568007006c00a800321da10ac07380090466076c3688421001e004426c80432512005c071810b1e8a3d4c0ac84ab0a9d004600d80150006108400785eb21da10ac07380090466076c1558bdf09860b7471480691ea5003e00d809f1cbd000e00d8002801b2ccc30480008017016c876400980b60024078801b0016003c16d8023001a007c028806316060ed49ca81370e9a0ef417f80ef0109002e00d8009001600440098f468023006c004801100160b5c009900e8023006c004800b01e2017c009839a80170aec16682d11e92017c7a24009801a0024008810b0032002c34080288023002400d804d00223a8c15c82cb1da2017c3c240118752002600880090555004600680130021006600691150023002c0854007800e000e00e805b160601f4001400795120064008802080030004003402580020112011c2dd001d002e01380230aba002c00d8063003a00ac273914f00fa0092015c00107c60f942ae805b27a2130c28a802b023e048c0c78053007900ae01d8514805300041fb80311701009e01184d9099e1574006801b00ba0232011c55d00b6008c271843d000a016c2ae802309c62b44068908100160034013874d07960d64250819b23a22c22013c05b0046)) (q (ReplayFast.packedGroup 2 0x32849538024801f504c004868702a6002400580d70556006c0018177006e005458184d3098a039c40f82d10fae38a47a987e10fee0aec06c85850022442c007400782a6000c00d8016800b002c00d8005000d005e00b80148033529c00540118036004200bc43b0c0a43b400c8605003605740438601007e) (q (ReplayFast.packedGroup 1 0x1401980030036005400482ab00260004006835d025602b2005c0050036014400584d5000d001628180048003002400680010c123394190833118e2) (ReplayFast.packedGroup 0 0x16c00480050066003c000800702a60064000c00b03b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31667 : (runProg 6 (evenMask 217) (s31667,get4 s31667 0) p31667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R Z7489 u88 88),(R u1 Z4 1)⟩,⟨Z971,(R Z4722 u124 124),Z971,Z971⟩,⟨(R u36 Z1822 36),(R Z5312 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R Z6824 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4004,Z7722,(R u1 Z212 1)⟩,⟨(R u22 Z1185 22),(R Z4847 u124 124),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2066,(R Z5650 u124 124),Z2066,Z2066⟩,⟨Z3008,(R Z6984 u70 70),Z3008,Z3008⟩⟩,⟨⟨Z481,Z4188,Z481,Z481⟩,⟨Z1375,(R Z4980 u76 76),Z1375,Z1375⟩,⟨Z2229,(R Z5872 u124 124),Z2229,Z2229⟩,⟨Z3226,Z7127,Z3226,Z3226⟩⟩,⟨⟨(R Z721 u70 70),Z4494,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1514 22),Z5141,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2510 49),(R Z6514 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7238 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7518 u88 88),(R u65 Z29 65)⟩,⟨(R u22 Z1025 22),(R (R Z4749 u76 76) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z1951 102),Z5459,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2814 63),(R Z6899 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4046,(R Z7762 u44 44),(R u79 Z341 79)⟩,⟨(R u26 Z1242 26),(R Z4885 u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2133,Z5737,Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R Z7038 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4248 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z5029 u76 76),Z1404,Z1404⟩,⟨Z2313,(R (R Z6035 u70 70) u82 82),Z2313,Z2313⟩,⟨(R u127 Z3250 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4536,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6682 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R Z7276 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R (R Z7547 u44 44) u88 88),(R u65 Z65 65)⟩,⟨(R u22 Z1085 22),Z4772,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1980,(R Z5497 u124 124),Z1980,Z1980⟩,⟨(R Z2881 u52 52),(R (R Z6916 u70 70) u82 82),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z378,(R Z4098 u76 76),Z7807,Z378⟩,⟨(R u26 Z1294 26),(R Z4904 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2163,(R Z5821 u124 124),Z2163,Z2163⟩,⟨(R u127 Z3162 127),Z7057,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4354 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5054 u76 76) u124 124),Z1447,Z1447⟩,⟨Z2355,(R Z6170 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R Z7200 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4640,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1648,(R Z5245 u124 124),Z1648,Z1648⟩,⟨(R u113 Z2575 113),Z6735,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,(R Z7399 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7617,Z141⟩,⟨Z1135,(R Z4809 u112 112),Z1135,Z1135⟩,⟨Z2027,Z5605,Z2027,Z2027⟩,⟨(R u113 Z2943 113),(R (R Z6952 u70 70) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1310 26),(R Z4932 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2182,(R Z5850 u124 124),Z2182,Z2182⟩,⟨Z3209,(R (R Z7090 u44 44) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z690,Z4452,Z690,Z690⟩,⟨Z1496,(R Z5100 u124 124),Z1496,Z1496⟩,⟨Z2393,Z6246,Z2393,Z2393⟩,⟨Z3328,(R Z7217 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4684,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R Z1737 u38 38),Z5293,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6767,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3642,Z7437,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R (R Z7496 u44 44) u88 88),(R u1 Z15 1)⟩,⟨Z976,(R Z4730 u124 124),Z976,Z976⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨(R u22 Z2768 22),(R Z6843 u44 44),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z244 u70 70),Z4020,(R Z7736 u44 44),(R Z244 u70 70)⟩,⟨Z1192,Z4853,Z1192,Z1192⟩,⟨Z2084,Z5690,Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6995 u70 70),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4208,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z4987 u76 76) u112 112),Z1388,Z1388⟩,⟨Z2238,(R Z5963 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3232 63),Z7139,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4502,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z5146 u124 124),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2525 113),Z6566,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7246 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7524 u88 88),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z4755,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1958 102),Z5463,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,(R Z4062 u76 76),(R Z7771 u44 44),Z349⟩,⟨Z1277,(R Z4890 u112 112),Z1277,Z1277⟩,⟨Z2141,(R Z5743 u112 112),Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z7042 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z576,Z4320,Z576,Z576⟩,⟨(R u26 Z1408 26),(R Z5036 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2338,(R Z6079 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R Z7186 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4544,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5192 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z6714 u70 70) u82 82),Z2541,Z2541⟩,⟨Z3563,(R (R Z7283 u44 44) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7555 u88 88),(R u1 Z92 1)⟩,⟨(R u22 Z1089 22),Z4778,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2001,Z5502,Z2001,Z2001⟩,⟨(R Z2885 u52 52),(R Z6935 u70 70),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4108 u76 76) u112 112),(R Z7825 u44 44),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1298 26),(R Z4913 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2168,Z5831,Z2168,Z2168⟩,⟨(R u127 Z3166 127),Z7075,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4362 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z5066,Z1470,Z1470⟩,⟨Z2364,(R Z6186 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4648,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),Z5255,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6748 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3614,(R Z7404 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3959 u112 112),Z7642,(R u36 Z160 36)⟩,⟨Z1154,Z4827,Z1154,Z1154⟩,⟨(R u36 Z2035 36),Z5629,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2953 113),(R (R Z6958 u70 70) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R Z4936 u76 76),Z1343,Z1343⟩,⟨Z2186,(R Z5857 u112 112),Z2186,Z2186⟩,⟨Z3213,Z7095,Z3213,Z3213⟩⟩,⟨⟨Z694,Z4460,Z694,Z694⟩,⟨(R u22 Z1502 22),Z5119,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z7225 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z941,(R Z4696 u112 112),Z941,Z941⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨Z2700,Z6782,Z2700,Z2700⟩,⟨Z3666,Z7443,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z7502 u88 88),(R u65 Z21 65)⟩,⟨Z984,(R Z4736 u76 76),Z984,Z984⟩,⟨(R Z1896 u38 38),Z5442,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R Z6877 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z308 15),Z4030,Z7747,(R u15 Z308 15)⟩,⟨(R u22 Z1196 22),(R Z4857 u124 124),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2109,(R Z5705 u124 124),Z2109,Z2109⟩,⟨(R u63 Z3019 63),(R Z7007 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4226,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R Z5004 u76 76),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5995,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7153 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4510,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7255 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R Z7530 u88 88),(R u1 Z39 1)⟩,⟨(R u22 Z1077 22),Z4761,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u102 Z1967 102),(R Z5486 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),(R (R Z6907 u70 70) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,(R Z4074 u76 76),(R Z7782 u44 44),Z365⟩,⟨(R Z1285 u90 90),(R Z4896 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,(R Z5747 u112 112),Z2145,Z2145⟩,⟨Z3124,(R Z7046 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),Z4338,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1413,(R (R Z5040 u76 76) u124 124),Z1413,Z1413⟩,⟨Z2344,(R Z6099 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7191 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4552,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6719 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,(R Z7292 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R Z7562 u88 88),(R u65 Z117 65)⟩,⟨(R u22 Z1093 22),(R Z4782 u124 124),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2009,(R Z5506 u124 124),Z2009,Z2009⟩,⟨(R u116 Z2896 116),(R (R Z6941 u44 44) u70 70),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4116 u76 76) u124 124),(R Z7836 u44 44),(R Z404 u88 88)⟩,⟨(R u26 Z1302 26),(R Z4918 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2173,(R Z5837 u124 124),Z2173,Z2173⟩,⟨Z3194,(R Z7082 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,Z5089,Z1480,Z1480⟩,⟨(R u102 Z2379 102),(R Z6199 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7208 u82 82) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4660 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6752 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7412,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3980,Z7687,(R Z188 u76 76)⟩,⟨Z1171,Z4835,Z1171,Z1171⟩,⟨Z2039,Z5637,Z2039,Z2039⟩,⟨Z2961,(R Z6972 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨Z1361,(R Z4958 u76 76),Z1361,Z1361⟩,⟨(R Z2211 u44 44),(R (R Z5864 u112 112) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3217,Z7100,Z3217,Z3217⟩⟩,⟨⟨Z703,Z4468,Z703,Z703⟩,⟨(R u26 Z1506 26),(R Z5123 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6384 u44 44) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R Z7229 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z951,Z4706,Z951,Z951⟩,⟨Z1808,Z5304,Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z6794 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3683,(R Z7469 u44 44),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7510 u88 88),(R u65 Z25 65)⟩,⟨(R u116 Z1006 116),(R Z4743 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u102 Z1905 102),(R Z5452 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R Z6889 u70 70),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,Z7755,(R u79 Z331 79)⟩,⟨Z1202,Z4880,Z1202,Z1202⟩,⟨Z2115,Z5731,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R (R Z7030 u44 44) u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4240 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1397 26),(R (R Z5008 u76 76) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2295,Z6015,Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z7163 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4528,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5179 u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6625,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,(R Z7263 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7538 u88 88),(R u1 Z43 1)⟩,⟨(R u22 Z1081 22),(R Z4766 u124 124),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z5492 u124 124),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨Z2855,(R (R Z6911 u70 70) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z374,(R Z4090 u76 76),Z7793,Z374⟩,⟨(R u26 Z1290 26),(R Z4900 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z7051 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4344,Z618,Z618⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5050 u76 76),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2349,Z6122,Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R Z7195 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1630,(R Z5220 u124 124),Z1630,Z1630⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6729 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3578,Z7332,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R Z7583 u44 44),(R u65 Z128 65)⟩,⟨(R u22 Z1100 22),Z4802,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2019,(R Z5594 u112 112),Z2019,Z2019⟩,⟨Z2912,(R (R Z6947 u70 70) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4124,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),(R Z4924 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2177,Z5846,Z2177,Z2177⟩,⟨Z3200,(R Z7086 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4438,Z671,Z671⟩,⟨Z1491,Z5095,Z1491,Z1491⟩,⟨(R u102 Z2383 102),(R (R Z6216 u44 44) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3323,(R (R Z7213 u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4672,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5267,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2680 116),(R (R Z6759 u44 44) u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3635,Z7421,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3992,(R Z7700 u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z4842,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2049 36),Z5646,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u26 Z2978 26),(R Z6980 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z473 26),Z4180,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1366,(R (R Z4962 u76 76) u112 112),Z1366,Z1366⟩,⟨Z2218,(R Z5868 u124 124),Z2218,Z2218⟩,⟨Z3222,Z7111,Z3222,Z3222⟩⟩,⟨⟨Z713,Z4484,Z713,Z713⟩,⟨Z1510,Z5130,Z1510,Z1510⟩,⟨(R Z2476 u44 44),Z6410,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3434,(R (R Z7233 u44 44) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z966,(R (R Z4714 u112 112) u124 124),Z966,Z966⟩,⟨(R Z1814 u100 100),(R (R Z5308 u112 112) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6801 u44 44) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,(R Z7479 u44 44),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7490 u88 88),(R u1 Z5 1)⟩,⟨Z972,(R Z4724 u124 124),Z972,Z972⟩,⟨(R u36 Z1825 36),Z5432,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,(R Z6834 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R Z7726 u44 44),(R u65 Z232 65)⟩,⟨(R u22 Z1186 22),Z4848,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u102 Z2072 102),Z5660,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3012 u124 124),(R Z6985 u70 70),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨Z1376,(R Z4983 u76 76),Z1376,Z1376⟩,⟨Z2230,(R Z5935 u44 44),Z2230,Z2230⟩,⟨Z3227,Z7128,Z3227,Z3227⟩⟩,⟨⟨(R Z722 u70 70),Z4496,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u22 Z1515 22),Z5143,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7239 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R Z7520 u88 88),(R u65 Z30 65)⟩,⟨Z1063,(R Z4750 u76 76),Z1063,Z1063⟩,⟨(R u102 Z1953 102),(R Z5460 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2815 63),(R Z6900 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,Z7765,(R u79 Z343 79)⟩,⟨Z1261,Z4886,Z1261,Z1261⟩,⟨Z2134,(R Z5739 u112 112),Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1405 26),(R (R Z5032 u76 76) u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2318,(R Z6042 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z7175 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4538 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5189 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6683 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R Z7277 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7548 u88 88),(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),Z4773,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1983,Z5498,Z1983,Z1983⟩,⟨(R Z2882 u52 52),(R Z6921 u70 70),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z379,(R Z4100 u76 76),(R Z7811 u44 44),Z379⟩,⟨(R u26 Z1295 26),(R Z4906 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2164,Z5822,Z2164,Z2164⟩,⟨(R u127 Z3163 127),Z7067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z643,(R Z4356 u112 112),Z643,Z643⟩,⟨Z1452,Z5058,Z1452,Z1452⟩,⟨Z2358,(R Z6174 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z7201 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4642 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1653 u88 88),Z5246,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6743 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3594,(R Z7400 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z146,Z3885,(R Z7626 u44 44),Z146⟩,⟨Z1141,Z4810,Z1141,Z1141⟩,⟨Z2028,(R Z5606 u124 124),Z2028,Z2028⟩,⟨(R u113 Z2946 113),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1311 26),(R (R Z4933 u76 76) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2183,Z5851,Z2183,Z2183⟩,⟨Z3210,(R Z7091 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z691,(R Z4454 u112 112),Z691,Z691⟩,⟨Z1497,Z5101,Z1497,Z1497⟩,⟨(R u102 Z2394 102),Z6290,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3372,(R Z7218 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z917,(R Z4686 u124 124),Z917,Z917⟩,⟨(R u102 Z1755 102),(R Z5294 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6773,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3656,(R Z7439 u44 44),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7499 u88 88),(R u1 Z18 1)⟩,⟨Z978,(R Z4732 u124 124),Z978,Z978⟩,⟨Z1886,(R Z5439 u112 112),Z1886,Z1886⟩,⟨(R u22 Z2771 22),(R Z6851 u44 44),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u22 Z261 22),Z4024,Z7737,(R u22 Z261 22)⟩,⟨(R u22 Z1193 22),Z4854,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2104,(R Z5698 u112 112),Z2104,Z2104⟩,⟨(R Z3016 u90 90),(R (R Z6996 u44 44) u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4210,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z4988 u76 76),Z1389,Z1389⟩,⟨Z2240,Z5967,Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R Z7140 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4504,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),Z5147,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7247 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7525 u88 88),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),Z4756,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1961 102),Z5481,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2840 127),(R (R Z6904 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,(R Z4064 u76 76),Z7775,Z353⟩,⟨Z1280,(R Z4892 u124 124),Z1280,Z1280⟩,⟨Z2142,Z5744,Z2142,Z2142⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7043 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z579,Z4322,Z579,Z579⟩,⟨(R u26 Z1409 26),(R Z5037 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2340,(R (R Z6082 u44 44) u70 70),Z2340,Z2340⟩,⟨(R u127 Z3257 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4546 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5210,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6716 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3564,(R (R Z7285 u44 44) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R Z7556 u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1090 22),Z4779,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2002,(R Z5503 u112 112),Z2002,Z2002⟩,⟨(R u116 Z2886 116),(R Z6936 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4110 u76 76),(R Z7826 u44 44),(R Z401 u70 70)⟩,⟨(R u26 Z1299 26),(R Z4914 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2169,(R Z5832 u112 112),Z2169,Z2169⟩,⟨Z3175,(R Z7077 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),(R Z4364 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z5069 u112 112),Z1471,Z1471⟩,⟨Z2367,(R Z6194 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4652,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1657 u88 88),(R Z5256 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6749 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3615,(R (R Z7406 u44 44) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3974 u76 76),Z7672,(R u36 Z161 36)⟩,⟨Z1155,Z4831,Z1155,Z1155⟩,⟨(R u36 Z2036 36),(R Z5630 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2955 113),(R Z6960 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,(R Z4953 u76 76),Z1350,Z1350⟩,⟨Z2187,(R Z5859 u112 112),Z2187,Z2187⟩,⟨Z3214,Z7096,Z3214,Z3214⟩⟩,⟨⟨Z695,(R Z4462 u124 124),Z695,Z695⟩,⟨Z1503,Z5120,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6359 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R Z7226 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z948,Z4698,Z948,Z948⟩,⟨(R u36 Z1770 36),(R Z5299 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z6786,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,Z7451,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7503 u88 88),(R u65 Z22 65)⟩,⟨Z987,(R Z4738 u76 76),Z987,Z987⟩,⟨(R u102 Z1899 102),Z5443,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),(R (R Z6884 u70 70) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z309 15),Z4032,(R Z7749 u44 44),(R u15 Z309 15)⟩,⟨(R u22 Z1197 22),Z4858,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2110,(R Z5728 u112 112),Z2110,Z2110⟩,⟨(R u63 Z3023 63),(R (R Z7017 u44 44) u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨Z1394,(R Z5005 u76 76),Z1394,Z1394⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6007,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u63 Z3238 63),Z7157,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4512,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1536,(R Z5174 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6597,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7256 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R Z7532 u88 88),(R u1 Z40 1)⟩,⟨(R u22 Z1078 22),Z4763,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u102 Z1971 102),Z5487,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2849 127),(R (R Z6908 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,(R Z4076 u76 76),Z7786,Z366⟩,⟨(R Z1286 u90 90),Z4897,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,(R (R Z5748 u112 112) u124 124),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R Z7047 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4340,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1414,(R Z5041 u76 76),Z1414,Z1414⟩,⟨Z2345,(R Z6102 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7192 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4624,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1617,Z5217,Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R Z6720 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3574,(R Z7308 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R Z7566 u88 88),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),Z4783,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2013,Z5507,Z2013,Z2013⟩,⟨(R u116 Z2897 116),(R Z6944 u70 70),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4118 u76 76),(R Z7844 u44 44),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1303 26),(R (R Z4919 u76 76) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2174,(R Z5839 u112 112),Z2174,Z2174⟩,⟨Z3195,(R Z7083 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z5090,Z1481,Z1481⟩,⟨Z2380,(R Z6211 u82 82),Z2380,Z2380⟩,⟨Z3317,(R (R Z7209 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z811,Z4662,Z811,Z811⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5264 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6753 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,Z7415,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3982,(R Z7692 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨Z1174,(R Z4836 u124 124),Z1174,Z1174⟩,⟨Z2040,Z5640,Z2040,Z2040⟩,⟨Z2965,(R Z6973 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z465 26),(R Z4174 u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1362,(R Z4959 u76 76),Z1362,Z1362⟩,⟨(R Z2212 u44 44),(R Z5865 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3218,(R Z7102 u44 44),Z3218,Z3218⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨(R u26 Z1507 26),Z5124,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6394 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7230 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z960,Z4708,Z960,Z960⟩,⟨Z1809,(R Z5305 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2731 113),(R Z6796 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3684,Z7472,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7511 u88 88),(R u65 Z26 65)⟩,⟨(R u116 Z1016 116),(R Z4744 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u102 Z1906 102),Z5456,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R Z6890 u70 70),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,Z7758,(R u79 Z334 79)⟩,⟨Z1235,(R Z4881 u124 124),Z1235,Z1235⟩,⟨Z2116,(R Z5734 u112 112),Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R Z7032 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4242,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1398 26),(R Z5009 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2300,Z6023,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7165 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4530,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1550 u86 86),Z5180,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6655 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3530,(R Z7264 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7539 u88 88),(R u1 Z44 1)⟩,⟨(R u22 Z1082 22),Z4767,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5493,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2859,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z375,(R Z4092 u76 76),Z7796,Z375⟩,⟨(R u26 Z1291 26),(R Z4901 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2156,(R Z5752 u124 124),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z7052 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5051 u76 76) u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2351,Z6135,Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7196 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4634 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1631,Z5221,Z1631,Z1631⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6730 u70 70),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3579,(R Z7338 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7587,(R u65 Z129 65)⟩,⟨(R u22 Z1101 22),Z4805,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2022,Z5600,Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z6948 u70 70) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),(R Z4926 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2178,(R Z5847 u112 112),Z2178,Z2178⟩,⟨Z3201,(R Z7087 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z680,Z4440,Z680,Z680⟩,⟨Z1493,Z5097,Z1493,Z1493⟩,⟨Z2384,(R Z6227 u82 82),Z2384,Z2384⟩,⟨Z3324,(R (R Z7214 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2686 116),(R Z6762 u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3637,Z7422,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3998,Z7703,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z4844,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2050,(R Z5647 u112 112),Z2050,Z2050⟩,⟨(R u26 Z2981 26),(R Z6981 u70 70),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4182 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1369,(R Z4963 u76 76),Z1369,Z1369⟩,⟨Z2223,(R (R Z5869 u112 112) u124 124),Z2223,Z2223⟩,⟨Z3223,Z7114,Z3223,Z3223⟩⟩,⟨⟨Z716,Z4486,Z716,Z716⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5134 u112 112),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R Z2477 u44 44),(R Z6430 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3436,(R Z7234 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z967,(R (R Z4716 u112 112) u124 124),Z967,Z967⟩,⟨(R Z1815 u100 100),(R Z5309 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6804 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R Z7481 u44 44),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R Z7491 u88 88),(R u1 Z6 1)⟩,⟨Z973,Z4726,Z973,Z973⟩,⟨(R u36 Z1831 36),Z5435,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z4008,Z7732,(R u65 Z237 65)⟩,⟨Z1190,Z4851,Z1190,Z1190⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5683 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6987 u44 44) u70 70),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z503,Z4196,Z503,Z503⟩,⟨Z1382,(R Z4984 u76 76),Z1382,Z1382⟩,⟨Z2236,Z5959,Z2236,Z2236⟩,⟨Z3228,(R Z7132 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R Z723 u70 70),(R Z4498 u112 112),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1516,(R Z5144 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6551 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z7241 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R Z7521 u88 88),(R u65 Z31 65)⟩,⟨Z1064,Z4751,Z1064,Z1064⟩,⟨(R u102 Z1955 102),Z5461,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R (R Z6901 u70 70) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4052 u76 76),Z7768,(R u79 Z344 79)⟩,⟨Z1273,(R Z4887 u124 124),Z1273,Z1273⟩,⟨Z2135,Z5740,Z2135,Z2135⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7040 u82 82),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z557 79),Z4252,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1406 26),(R (R Z5034 u76 76) u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2319,(R (R Z6046 u70 70) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7176 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4540 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5190 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6686 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3542,(R (R Z7278 u44 44) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3862,(R Z7550 u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨(R u22 Z1087 22),Z4776,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1989,(R Z5499 u112 112),Z1989,Z1989⟩,⟨Z2883,(R (R Z6932 u70 70) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z386,(R Z4104 u76 76),Z7814,Z386⟩,⟨(R u26 Z1296 26),(R Z4908 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2165,(R Z5824 u112 112),Z2165,Z2165⟩,⟨(R u127 Z3164 127),Z7069,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4358,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1468,Z5061,Z1468,Z1468⟩,⟨Z2360,(R (R Z6178 u82 82) u88 88),Z2360,Z2360⟩,⟨(R u63 Z3272 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4644 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1654 u88 88),Z5251,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),Z6746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z7401 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3886,Z7628,Z158⟩,⟨Z1150,(R Z4811 u124 124),Z1150,Z1150⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6955 u70 70) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1314 26),(R Z4934 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2184,(R Z5852 u124 124),Z2184,Z2184⟩,⟨Z3211,(R Z7093 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z692,(R Z4456 u112 112),Z692,Z692⟩,⟨Z1499,Z5115,Z1499,Z1499⟩,⟨(R Z2397 u112 112),(R Z6294 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3380,(R Z7220 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u102 Z1756 102),Z5295,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6774 u44 44),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3661,Z7440,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7500 u88 88),(R u65 Z19 65)⟩,⟨Z981,(R Z4733 u76 76),Z981,Z981⟩,⟨(R Z1892 u38 38),Z5440,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6864 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z4026,Z7740,(R Z269 u38 38)⟩,⟨(R u22 Z1194 22),(R Z4855 u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2107,(R Z5702 u112 112),Z2107,Z2107⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6999 u70 70),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4212,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R Z4989 u76 76) u124 124),Z1390,Z1390⟩,⟨Z2241,Z5971,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4506 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1520 22),Z5165,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2527 113),(R Z6582 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7250 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R (R Z7526 u44 44) u88 88),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),Z4757,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1962 102),(R Z5484 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2841 127),(R (R Z6905 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z356,(R Z4070 u76 76),(R Z7777 u44 44),Z356⟩,⟨(R Z1282 u90 90),(R Z4894 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,(R Z5745 u124 124),Z2143,Z2143⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7044 u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z586,Z4326,Z586,Z586⟩,⟨(R u26 Z1410 26),(R (R Z5038 u76 76) u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2342,(R (R Z6083 u44 44) u70 70),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7189 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4548 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5211,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6717 u70 70) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R (R Z7286 u44 44) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R (R Z7559 u44 44) u88 88),(R u65 Z115 65)⟩,⟨(R u22 Z1091 22),(R Z4780 u112 112),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2003,(R (R Z5504 u112 112) u124 124),Z2003,Z2003⟩,⟨Z2888,(R Z6937 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4112 u76 76),Z7832,(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1300 26),(R Z4916 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2170,(R (R Z5833 u112 112) u124 124),Z2170,Z2170⟩,⟨Z3177,Z7080,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4366,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,Z5070,Z1478,Z1478⟩,⟨(R Z2369 u38 38),(R Z6195 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3294 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4656,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6750 u82 82) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3616,(R Z7409 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u76 76),(R Z7680 u44 44),Z173⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨(R u36 Z2037 36),(R Z5634 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2956 113),(R Z6969 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z4954 u76 76),Z1355,Z1355⟩,⟨Z2188,(R Z5860 u124 124),Z2188,Z2188⟩,⟨Z3215,Z7097,Z3215,Z3215⟩⟩,⟨⟨Z696,(R Z4464 u124 124),Z696,Z696⟩,⟨Z1504,Z5121,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z7227 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z949,Z4700,Z949,Z949⟩,⟨(R u36 Z1771 36),Z5300,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),Z6791,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,Z7459,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7505 u88 88),(R u65 Z23 65)⟩,⟨Z1004,(R Z4739 u76 76),Z1004,Z1004⟩,⟨(R u102 Z1900 102),(R Z5450 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R Z6886 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u112 112),Z7753,(R u15 Z320 15)⟩,⟨(R u22 Z1198 22),Z4878,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2112,Z5729,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z7020 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4236,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1395 26),(R Z5006 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z6010 u44 44),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3239 63),(R Z7158 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4522,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1542,Z5175,Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6598,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7258 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R (R Z7534 u44 44) u88 88),(R u1 Z41 1)⟩,⟨(R u22 Z1079 22),(R Z4764 u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5490 u112 112),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z2850 127),(R (R Z6909 u70 70) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,(R Z4078 u76 76),(R Z7787 u44 44),Z369⟩,⟨Z1287,(R Z4898 u112 112),Z1287,Z1287⟩,⟨Z2153,(R Z5749 u112 112),Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4341,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1425,(R Z5046 u76 76),Z1425,Z1425⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨Z3264,(R Z7193 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨Z1627,(R Z5218 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2551 49),(R Z6721 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,(R (R Z7315 u44 44) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,Z7567,(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),Z4800,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2015,(R Z5508 u124 124),Z2015,Z2015⟩,⟨(R u116 Z2902 116),(R Z6945 u70 70),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4120 u76 76),(R Z7845 u44 44),(R u1 Z411 1)⟩,⟨(R u26 Z1304 26),(R Z4920 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2175,(R Z5843 u112 112),Z2175,Z2175⟩,⟨Z3198,(R Z7084 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,Z5091,Z1482,Z1482⟩,⟨Z2381,(R (R Z6214 u44 44) u82 82),Z2381,Z2381⟩,⟨Z3318,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4664,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6756 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7417,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3984,Z7695,(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),Z4837,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2047 36),(R Z5643 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u26 Z2972 26),(R Z6975 u70 70),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4176 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1363,(R Z4960 u76 76),Z1363,Z1363⟩,⟨(R Z2214 u44 44),(R Z5866 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3219,Z7106,Z3219,Z3219⟩⟩,⟨⟨Z709,Z4472,Z709,Z709⟩,⟨(R u22 Z1508 22),(R Z5125 u124 124),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7231 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z964,(R Z4710 u112 112),Z964,Z964⟩,⟨(R Z1812 u100 100),Z5306,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6797 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3686,Z7473,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7515 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4747 u76 76) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1911,Z5457,Z1911,Z1911⟩,⟨(R Z2801 u86 86),(R Z6894 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4042 u124 124),(R Z7759 u44 44),(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),Z4882,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z7036 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4244,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5010 u76 76) u124 124),Z1400,Z1400⟩,⟨Z2304,Z6026,Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R Z7166 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5183 u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6667,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3533,(R (R Z7267 u44 44) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7545 u88 88),(R u1 Z45 1)⟩,⟨(R u22 Z1083 22),Z4769,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5495 u112 112),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨Z2875,(R (R Z6913 u70 70) u82 82),Z2875,Z2875⟩⟩,⟨⟨Z376,(R Z4094 u76 76),Z7802,Z376⟩,⟨(R u26 Z1292 26),Z4902,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2159 u44 44),(R Z5819 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7054 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4350,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2352,(R Z6150 u44 44),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4636 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1644,Z5236,Z1644,Z1644⟩,⟨(R u113 Z2572 113),(R Z6731 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,Z7382,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7596,(R u65 Z130 65)⟩,⟨Z1129,Z4806,Z1129,Z1129⟩,⟨Z2024,Z5603,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R (R Z6949 u70 70) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4132,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),(R Z4929 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2179,(R (R Z5848 u112 112) u124 124),Z2179,Z2179⟩,⟨Z3203,(R Z7088 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z688,Z4444,Z688,Z688⟩,⟨Z1494,(R Z5098 u112 112),Z1494,Z1494⟩,⟨(R u102 Z2391 102),(R Z6231 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3325,(R Z7215 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4678 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5290 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6763 u82 82),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3639,Z7423,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z4000,Z7704,Z194⟩,⟨(R u22 Z1183 22),(R Z4845 u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u102 Z2059 102),(R (R Z5648 u112 112) u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u26 Z2984 26),(R Z6982 u70 70),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4184 u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1370,(R (R Z4964 u76 76) u124 124),Z1370,Z1370⟩,⟨Z2224,(R Z5870 u112 112),Z2224,Z2224⟩,⟨Z3224,Z7117,Z3224,Z3224⟩⟩,⟨⟨(R Z718 u70 70),Z4488,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u26 Z1512 26),Z5135,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2478,(R Z6431 u44 44),Z2478,Z2478⟩,⟨Z3437,(R Z7236 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z969,(R Z4718 u112 112),Z969,Z969⟩,⟨Z1817,(R Z5310 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6805 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R Z7482 u44 44),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7494 u88 88),(R u1 Z12 1)⟩,⟨Z975,Z4728,Z975,Z975⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5436,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u22 Z2762 22),Z6838,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z239 65),Z4018,Z7735,(R u65 Z239 65)⟩,⟨Z1191,Z4852,Z1191,Z1191⟩,⟨Z2083,(R Z5689 u112 112),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6990 u70 70),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4206,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1387,(R Z4986 u76 76),Z1387,Z1387⟩,⟨Z2237,(R Z5962 u82 82),Z2237,Z2237⟩,⟨Z3229,Z7136,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z726 15),(R Z4500 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z5145,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u49 Z2524 49),Z6563,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R (R Z7243 u44 44) u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7522 u88 88),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z4753,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1956 102),(R Z5462 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),(R (R Z6902 u70 70) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4056 u76 76),Z7770,(R u79 Z346 79)⟩,⟨Z1274,Z4888,Z1274,Z1274⟩,⟨Z2136,Z5742,Z2136,Z2136⟩,⟨(R Z3093 u52 52),(R Z7041 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1407 26),(R Z5035 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2328,(R Z6063 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6713 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3559,(R Z7281 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R Z7551 u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1088 22),Z4777,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1998,Z5500,Z1998,Z1998⟩,⟨(R Z2884 u52 52),(R Z6934 u70 70),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z397,(R (R Z4106 u76 76) u112 112),Z7817,Z397⟩,⟨(R u26 Z1297 26),(R Z4910 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2166,(R Z5828 u112 112),Z2166,Z2166⟩,⟨(R u127 Z3165 127),Z7071,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4360,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,Z5062,Z1469,Z1469⟩,⟨Z2361,(R Z6182 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3273 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4646,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1655,(R Z5254 u112 112),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6747,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3613,(R Z7402 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3895,Z7629,(R u36 Z159 36)⟩,⟨Z1153,Z4812,Z1153,Z1153⟩,⟨Z2030,(R Z5628 u112 112),Z2030,Z2030⟩,⟨(R u113 Z2952 113),(R (R Z6957 u70 70) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z4935 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2185,(R Z5853 u112 112),Z2185,Z2185⟩,⟨Z3212,(R Z7094 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z693,Z4458,Z693,Z693⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨Z3392,(R (R Z7222 u44 44) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z940,(R Z4694 u112 112),Z940,Z940⟩,⟨(R Z1762 u100 100),(R Z5296 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6779 u88 88),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3665,Z7442,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R Z7501 u88 88),(R u65 Z20 65)⟩,⟨Z982,(R Z4734 u76 76),Z982,Z982⟩,⟨(R Z1893 u38 38),(R Z5441 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6876 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z300,Z4028,Z7744,Z300⟩,⟨(R u22 Z1195 22),Z4856,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2108,(R Z5704 u112 112),Z2108,Z2108⟩,⟨Z3018,(R (R Z7004 u44 44) u70 70),Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),Z4224,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z4995 u76 76),Z1392,Z1392⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5975 u88 88),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3235 63),Z7151,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4508 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1529,(R Z5168 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R Z6583 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,(R (R Z7252 u44 44) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R Z7529 u88 88),(R u1 Z38 1)⟩,⟨Z1075,Z4760,Z1075,Z1075⟩,⟨(R u102 Z1964 102),Z5485,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2846 127),(R (R Z6906 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,(R Z4072 u76 76),Z7781,Z359⟩,⟨(R Z1283 u90 90),Z4895,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7045 u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z587 u44 44),Z4328,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1412,(R Z5039 u76 76),Z1412,Z1412⟩,⟨Z2343,(R (R Z6084 u44 44) u70 70),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z7190 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4550,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5214,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6718 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3569,(R Z7288 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7560 u44 44) u88 88),(R u65 Z116 65)⟩,⟨(R u22 Z1092 22),Z4781,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2004,(R Z5505 u112 112),Z2004,Z2004⟩,⟨(R u116 Z2891 116),(R Z6939 u70 70),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4114 u76 76) u124 124),(R Z7833 u44 44),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1301 26),(R (R Z4917 u76 76) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2171,(R Z5834 u112 112),Z2171,Z2171⟩,⟨Z3186,Z7081,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),Z4368,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,(R Z5071 u124 124),Z1479,Z1479⟩,⟨(R Z2373 u38 38),(R Z6198 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3299 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4658 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6751 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7410 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z179,Z3978,Z7684,Z179⟩,⟨Z1168,(R Z4834 u112 112),Z1168,Z1168⟩,⟨Z2038,Z5635,Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R Z6971 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4170,Z455,Z455⟩,⟨Z1356,(R Z4955 u76 76),Z1356,Z1356⟩,⟨Z2189,(R Z5863 u112 112),Z2189,Z2189⟩,⟨Z3216,Z7098,Z3216,Z3216⟩⟩,⟨⟨Z697,Z4466,Z697,Z697⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5122,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6383 u44 44) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7228 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z950,(R Z4704 u124 124),Z950,Z950⟩,⟨Z1791,(R Z5301 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,Z7467,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7507 u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u116 Z1005 116),(R Z4740 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u102 Z1901 102),Z5451,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R (R Z6887 u70 70) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4036 u112 112),(R Z7754 u44 44),(R u79 Z328 79)⟩,⟨Z1201,(R Z4879 u112 112),Z1201,Z1201⟩,⟨Z2113,(R Z5730 u124 124),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R (R Z7029 u44 44) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4238 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1396 26),(R Z5007 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z6011 u44 44),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4524,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5176 u124 124),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6611 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R (R Z7260 u44 44) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R Z7537 u88 88),(R u1 Z42 1)⟩,⟨(R u22 Z1080 22),Z4765,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5491,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2852 127),(R (R Z6910 u70 70) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z372,(R Z4080 u76 76),(R Z7789 u44 44),Z372⟩,⟨(R u26 Z1289 26),(R (R Z4899 u112 112) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2154,(R Z5750 u124 124),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z7049 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4343,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5047 u76 76) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7194 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z5219,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6726 u44 44) u70 70),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3577,(R Z7319 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7577,(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),Z4801,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2016,Z5591,Z2016,Z2016⟩,⟨(R Z2909 u88 88),(R (R Z6946 u70 70) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),(R Z4922 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2176,Z5844,Z2176,Z2176⟩,⟨Z3199,(R Z7085 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z669,Z4428,Z669,Z669⟩,⟨Z1490,Z5094,Z1490,Z1490⟩,⟨(R u102 Z2382 102),(R (R Z6215 u44 44) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3321,(R (R Z7211 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4668 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5266 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6757 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,Z7419,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3990,Z7696,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z4838,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2048 36),Z5644,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2977,(R (R Z6977 u44 44) u70 70),Z2977,Z2977⟩⟩,⟨⟨Z472,Z4178,Z472,Z472⟩,⟨Z1364,(R Z4961 u76 76),Z1364,Z1364⟩,⟨Z2217,Z5867,Z2217,Z2217⟩,⟨Z3221,Z7107,Z3221,Z3221⟩⟩,⟨⟨Z710,Z4482,Z710,Z710⟩,⟨(R u22 Z1509 22),Z5126,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2475 u44 44),Z6402,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3433,(R Z7232 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z965,(R Z4712 u112 112),Z965,Z965⟩,⟨(R Z1813 u100 100),(R Z5307 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6799 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,Z7478,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7517 u44 44) u88 88),(R u65 Z28 65)⟩,⟨Z1023,(R Z4748 u76 76),Z1023,Z1023⟩,⟨Z1923,Z5458,Z1923,Z1923⟩,⟨Z2806,(R (R Z6896 u44 44) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),(R Z4044 u124 124),(R Z7761 u44 44),(R u79 Z340 79)⟩,⟨(R u26 Z1241 26),Z4884,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2125,(R Z5736 u124 124),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7037 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4246 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R Z5011 u76 76),Z1401,Z1401⟩,⟨Z2312,(R (R Z6034 u70 70) u82 82),Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z7172,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5184,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z6675 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R (R Z7273 u44 44) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7546 u88 88),(R u65 Z63 65)⟩,⟨(R u22 Z1084 22),Z4771,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1978,Z5496,Z1978,Z1978⟩,⟨(R Z2880 u52 52),(R (R Z6915 u70 70) u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z377,(R Z4096 u76 76),Z7804,Z377⟩,⟨(R u26 Z1293 26),(R Z4903 u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2162 u44 44),Z5820,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3154 127),Z7055,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4352,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5053 u76 76) u112 112),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2354,(R Z6151 u44 44),Z2354,Z2354⟩,⟨(R u63 Z3269 63),(R Z7198 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1645,Z5244,Z1645,Z1645⟩,⟨(R u113 Z2573 113),(R Z6734 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,(R Z7398 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7604,Z139⟩,⟨Z1130,Z4808,Z1130,Z1130⟩,⟨Z2025,(R Z5604 u112 112),Z2025,Z2025⟩,⟨(R u113 Z2940 113),(R (R Z6951 u70 70) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1309 26),(R Z4930 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2180,(R Z5849 u112 112),Z2180,Z2180⟩,⟨Z3208,(R Z7089 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨Z1495,Z5099,Z1495,Z1495⟩,⟨(R u102 Z2392 102),Z6242,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3326,(R Z7216 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4680 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6765 u88 88),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3641,Z7433,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,(R Z7713 u44 44),(R u1 Z201 1)⟩,⟨(R u22 Z1184 22),Z4846,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u102 Z2060 102),(R Z5649 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2997,(R Z6983 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u26 Z478 26),Z4186,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1371,(R Z4965 u76 76),Z1371,Z1371⟩,⟨Z2225,(R (R Z5871 u112 112) u124 124),Z2225,Z2225⟩,⟨Z3225,Z7126,Z3225,Z3225⟩⟩,⟨⟨(R Z719 u70 70),Z4490,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u26 Z1513 26),Z5140,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2479 u44 44),Z6454,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3445,(R Z7237 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z970,(R Z4720 u112 112),Z970,Z970⟩,⟨(R u36 Z1819 36),Z5311,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2744 113),Z6817,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,Z7485,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31667 ok31667)
